//! 多者間線形合意空間 $N = \ker(\bigoplus_{i=1}^s L_i \to V^*)$ の算出（SHIGURE 定理 9.8 / PRD C5）。
//!
//! 各制約パーティ（Law モジュール / 不変条件 / インスタンス）の線形形式空間 $L_i \subseteq V^*$ の直和から
//! $V^*$ への線形写像の核 $N$ を厳密 `Q` 線形代数で算出し、
//! - 共有線形形式の基底（各パーティ寄与線形形式）
//! - $\dim N$
//! - 2 者照合部分空間 $N_2$ の次元および十分性判定 $N_2 = N$
//! - 各合意基底ベクトル $\lambda \in N$ に沿う現在値のずれ $\delta_\lambda = \sum_c \lambda_c b_c$
//!
//! これらを `certificates["linear_syzygy_agreement"]` および `findings` へ記録する。

use crate::shigure_bridge::{CompileCtx, run_shigure_guarded};
use crate::solve::algebraic_finalize::algebra_err_to_eval_err_in_snapshot;
use crate::solve::lower::{LoweredConstraint, LoweredSolveProblem};
use archsig_common::control::Checkpoint;
use archsig_eval::EvalError;
use archsig_ir::{
    BackendKind, DomainFindingCode, Finding, FindingCode, FindingKind, Severity, WireJson,
};
use archsig_shigure::algebra::ExprBindings;
use archsig_shigure::algebra::linear::{AffineSolutionQ, solve_affine_q};
use archsig_shigure::algebra::poly::{AlgebraError, Poly, VarOrder};
use archsig_shigure::algebra::scalar::{Rat, RingCoeff};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use std::collections::{BTreeMap, BTreeSet};

struct PartyRowQ {
    party_idx: usize,
    coeffs: Vec<Rat>,
    rhs: Rat,
}

/// `--diagnose` 時に多者間線形合意空間 $N$（定理 9.8）を算出し、`certs` / `findings` へ追加する。
pub(crate) fn append_linear_syzygy_diagnostics(
    ctx: &CompileCtx<'_>,
    prob: &LoweredSolveProblem,
    backends: &mut Vec<BackendKind>,
    findings: &mut Vec<Finding>,
    certs: &mut BTreeMap<String, WireJson>,
) -> Result<(), EvalError> {
    if !matches!(prob.domain, CoeffDomain::Q | CoeffDomain::Z) {
        return Ok(());
    }
    if prob.search_vars.is_empty() || prob.equalities.len() < 2 {
        return Ok(());
    }
    let groups = partition_linear_parties(&prob.equalities);
    if groups.len() < 2 {
        return Ok(());
    }

    let Ok(var_order) = VarOrder::new(prob.search_vars.clone()) else {
        return Ok(());
    };
    let bindings = ExprBindings::params_only(&var_order);
    let n = var_order.len();
    let var_names = var_order.vars();

    let party_names: Vec<String> = groups.iter().map(|(name, _)| name.clone()).collect();
    let basis_rows_res: Result<Option<Vec<PartyRowQ>>, AlgebraError> =
        run_shigure_guarded(ctx.ir, ctx.control, || {
            let mut basis_rows: Vec<PartyRowQ> = Vec::new();
            for (party_idx, (_, cs)) in groups.iter().enumerate() {
                if let Err(sig) = ctx.control.checkpoint(Checkpoint::FiniteIteration) {
                    return Err(AlgebraError::Cancelled {
                        signal: sig,
                        detail: "linear syzygy agreement cancelled".to_owned(),
                    });
                }
                let mut raw_rows: Vec<(Vec<Rat>, Rat)> = Vec::new();
                for c in cs {
                    let pe = if matches!(prob.domain, CoeffDomain::Z) {
                        lift_z_poly_expr_to_q(&c.poly)
                    } else {
                        c.poly.clone()
                    };
                    let poly = Poly::from_expr_q(&pe, &bindings)?;
                    let Some((coeffs, rhs)) = poly.try_affine_row(n) else {
                        return Ok(None);
                    };
                    if coeffs.iter().any(|v| !v.coeff_is_zero()) {
                        raw_rows.push((coeffs, rhs));
                    }
                }
                let indep = independent_rows_q(&raw_rows, n)?;
                for (coeffs, rhs) in indep {
                    basis_rows.push(PartyRowQ {
                        party_idx,
                        coeffs,
                        rhs,
                    });
                }
            }
            Ok(Some(basis_rows))
        })?;

    let basis_rows = match basis_rows_res {
        Ok(Some(rows)) if rows.len() >= 2 => rows,
        Ok(_) => return Ok(()),
        Err(e) => {
            return Err(algebra_err_to_eval_err_in_snapshot(
                Some(&prob.snapshot_id),
                e,
            ));
        }
    };

    let d = basis_rows.len();
    // M (n × d): 列 c が basis_rows[c].coeffs
    let mut mat_m = vec![vec![Rat::zero(); d]; n];
    for (c, row) in basis_rows.iter().enumerate() {
        for (v, coeff) in row.coeffs.iter().enumerate() {
            mat_m[v][c] = coeff.clone();
        }
    }
    let zeros_n = vec![Rat::zero(); n];

    let ker_n =
        match run_shigure_guarded(ctx.ir, ctx.control, || solve_affine_q(&mat_m, &zeros_n, d))? {
            Ok(AffineSolutionQ::Consistent { kernel_basis, .. }) => kernel_basis,
            Ok(AffineSolutionQ::Inconsistent { .. }) => Vec::new(),
            Err(e) => {
                return Err(algebra_err_to_eval_err_in_snapshot(
                    Some(&prob.snapshot_id),
                    e,
                ));
            }
        };

    let dim_n = ker_n.len();

    // 2 者照合部分空間 N_2 の生成元を全ペア (i < j) から収集し、Q 上の階数を算出する
    let mut pairwise_vecs: Vec<Vec<Rat>> = Vec::new();
    let num_parties = party_names.len();
    for pi in 0..num_parties {
        for pj in (pi + 1)..num_parties {
            if let Err(sig) = ctx.control.checkpoint(Checkpoint::FiniteIteration) {
                return Err(EvalError::interrupted(
                    sig,
                    "linear syzygy pairwise check cancelled",
                ));
            }
            let cols: Vec<usize> = basis_rows
                .iter()
                .enumerate()
                .filter_map(|(idx, r)| (r.party_idx == pi || r.party_idx == pj).then_some(idx))
                .collect();
            if cols.len() < 2 {
                continue;
            }
            let sub_d = cols.len();
            let mut sub_m = vec![vec![Rat::zero(); sub_d]; n];
            for (sc, &orig_c) in cols.iter().enumerate() {
                for v in 0..n {
                    sub_m[v][sc] = basis_rows[orig_c].coeffs[v].clone();
                }
            }
            let sub_ker = match run_shigure_guarded(ctx.ir, ctx.control, || {
                solve_affine_q(&sub_m, &zeros_n, sub_d)
            })? {
                Ok(AffineSolutionQ::Consistent { kernel_basis, .. }) => kernel_basis,
                Ok(AffineSolutionQ::Inconsistent { .. }) => Vec::new(),
                Err(e) => {
                    return Err(algebra_err_to_eval_err_in_snapshot(
                        Some(&prob.snapshot_id),
                        e,
                    ));
                }
            };
            for vec_sub in sub_ker {
                let mut lifted = vec![Rat::zero(); d];
                for (sc, &orig_c) in cols.iter().enumerate() {
                    lifted[orig_c] = vec_sub[sc].clone();
                }
                pairwise_vecs.push(lifted);
            }
        }
    }

    let dim_n2 =
        match run_shigure_guarded(ctx.ir, ctx.control, || rank_of_vectors_q(&pairwise_vecs, d))? {
            Ok(r) => r,
            Err(e) => {
                return Err(algebra_err_to_eval_err_in_snapshot(
                    Some(&prob.snapshot_id),
                    e,
                ));
            }
        };
    let pairwise_sufficient = dim_n2 == dim_n;

    let mut has_nonzero_mismatch = false;
    let mut shared_forms_json = Vec::with_capacity(dim_n);
    for (idx, raw_lambda) in ker_n.iter().enumerate() {
        let lambda = normalize_rat_vec(raw_lambda);
        let mut support_set: BTreeSet<usize> = BTreeSet::new();
        let mut mismatch = Rat::zero();
        let mut party_accum: BTreeMap<usize, (Vec<Rat>, Rat)> = BTreeMap::new();
        for (c, coeff) in lambda.iter().enumerate() {
            if coeff.coeff_is_zero() {
                continue;
            }
            let row = &basis_rows[c];
            support_set.insert(row.party_idx);
            mismatch = mismatch + coeff.clone() * row.rhs.clone();
            let entry = party_accum
                .entry(row.party_idx)
                .or_insert_with(|| (vec![Rat::zero(); n], Rat::zero()));
            for (acc_v, r_v) in entry.0.iter_mut().zip(&row.coeffs) {
                *acc_v = acc_v.clone() + coeff.clone() * r_v.clone();
            }
            entry.1 = entry.1.clone() + coeff.clone() * row.rhs.clone();
        }
        if !mismatch.coeff_is_zero() {
            has_nonzero_mismatch = true;
        }
        let support_parties: Vec<String> = support_set
            .iter()
            .map(|&pi| party_names[pi].clone())
            .collect();
        let is_pairwise = support_parties.len() <= 2;
        let party_forms: Vec<WireJson> = party_accum
            .into_iter()
            .map(|(pi, (form_vec, rhs_contrib))| {
                WireJson::obj([
                    ("party", WireJson::Str(party_names[pi].clone())),
                    (
                        "linear_form",
                        WireJson::Str(format_linear_form_q(&form_vec, var_names)),
                    ),
                    ("rhs_contribution", WireJson::Str(rhs_contrib.to_string())),
                ])
            })
            .collect();
        shared_forms_json.push(WireJson::obj([
            ("index", WireJson::Nat(idx as u64)),
            (
                "support_parties",
                WireJson::Arr(support_parties.into_iter().map(WireJson::Str).collect()),
            ),
            ("is_pairwise", WireJson::Bool(is_pairwise)),
            ("mismatch", WireJson::Str(mismatch.to_string())),
            ("mismatch_zero", WireJson::Bool(mismatch.coeff_is_zero())),
            (
                "coefficients",
                WireJson::Arr(
                    lambda
                        .iter()
                        .map(|v| WireJson::Str(v.to_string()))
                        .collect(),
                ),
            ),
            ("party_forms", WireJson::Arr(party_forms)),
        ]));
    }

    let cert_wire = WireJson::obj([
        ("party_count", WireJson::Nat(num_parties as u64)),
        (
            "parties",
            WireJson::Arr(party_names.iter().cloned().map(WireJson::Str).collect()),
        ),
        ("dim_n", WireJson::Nat(dim_n as u64)),
        ("dim_n2", WireJson::Nat(dim_n2 as u64)),
        ("pairwise_sufficient", WireJson::Bool(pairwise_sufficient)),
        ("has_nonzero_mismatch", WireJson::Bool(has_nonzero_mismatch)),
        ("shared_linear_forms", WireJson::Arr(shared_forms_json)),
    ]);

    if !backends.contains(&BackendKind::Diagnostics) {
        backends.push(BackendKind::Diagnostics);
    }
    certs.insert("linear_syzygy_agreement".to_owned(), cert_wire.clone());

    let title = if dim_n == 0 {
        format!("多者間線形合意空間 N: dim N = 0（{num_parties} 者間に非自明な共有線形形式なし）")
    } else if !pairwise_sufficient {
        format!(
            "多者間線形合意空間 N: dim N = {dim_n}, dim N_2 = {dim_n2}（2 者照合では不十分: N_2 ≠ N、ずれ検出={has_nonzero_mismatch}）"
        )
    } else {
        format!(
            "多者間線形合意空間 N: dim N = {dim_n}, dim N_2 = {dim_n2}（2 者照合で十分: N_2 = N、ずれ検出={has_nonzero_mismatch}）"
        )
    };
    findings.push(Finding {
        id: "f_diag_linear_syzygy".to_owned(),
        kind: if has_nonzero_mismatch {
            FindingKind::Obstruction
        } else {
            FindingKind::Realization
        },
        severity: if has_nonzero_mismatch {
            Severity::Warning
        } else {
            Severity::Info
        },
        code: FindingCode::Domain(DomainFindingCode::SyzygyLiftDiagnosis),
        title,
        detail: archsig_ir::finding_detail::subset_certificate_detail(
            num_parties,
            prob.equalities.len(),
            cert_wire,
        ),
        locations: Vec::new(),
    });
    Ok(())
}

fn partition_linear_parties(
    equalities: &[LoweredConstraint],
) -> Vec<(String, Vec<&LoweredConstraint>)> {
    let mut by_module: BTreeMap<String, Vec<&LoweredConstraint>> = BTreeMap::new();
    let mut by_qname: BTreeMap<String, Vec<&LoweredConstraint>> = BTreeMap::new();
    let mut by_instance: BTreeMap<String, Vec<&LoweredConstraint>> = BTreeMap::new();
    for c in equalities {
        if c.label.starts_with("goal_") || c.label.starts_with("fix_view_") {
            continue;
        }
        if let Some((qname_part, rest)) = c.label.rsplit_once("_t") {
            let inst_idx = rest.split('_').next().unwrap_or(rest);
            let inst_key = format!("{qname_part}_t{inst_idx}");
            by_instance.entry(inst_key).or_default().push(c);
            by_qname.entry(qname_part.to_owned()).or_default().push(c);
            if let Some((mod_name, _)) = qname_part.split_once('.') {
                by_module.entry(mod_name.to_owned()).or_default().push(c);
            }
        }
    }
    if by_module.len() >= 2 {
        by_module.into_iter().collect()
    } else if by_qname.len() >= 2 {
        by_qname.into_iter().collect()
    } else if by_instance.len() >= 2 {
        by_instance.into_iter().collect()
    } else {
        equalities
            .iter()
            .map(|c| (c.label.clone(), vec![c]))
            .collect()
    }
}

/// 同一パーティ内の線形形式行から、`Q` 上で線形独立な代表行のみを取り出す（元行の RHS をそのまま保持）。
fn independent_rows_q(
    rows: &[(Vec<Rat>, Rat)],
    n: usize,
) -> Result<Vec<(Vec<Rat>, Rat)>, AlgebraError> {
    let mut basis_echelon: Vec<(usize, Vec<Rat>)> = Vec::new();
    let mut kept = Vec::new();
    for (coeffs, rhs) in rows {
        let mut work = coeffs.clone();
        for (piv_col, brow) in &basis_echelon {
            let f = work[*piv_col].clone();
            if !f.coeff_is_zero() {
                for j in *piv_col..n {
                    work[j] = work[j].clone() - f.clone() * brow[j].clone();
                }
            }
        }
        if let Some(piv_col) = (0..n).find(|&j| !work[j].coeff_is_zero()) {
            let inv = work[piv_col]
                .inv()
                .ok_or_else(|| AlgebraError::OutOfScope {
                    detail: "zero pivot in syzygy basis extraction".to_owned(),
                })?;
            for item in &mut work[piv_col..n] {
                *item = item.clone() * inv.clone();
            }
            basis_echelon.push((piv_col, work));
            kept.push((coeffs.clone(), rhs.clone()));
        }
    }
    Ok(kept)
}

fn rank_of_vectors_q(vecs: &[Vec<Rat>], dim: usize) -> Result<usize, AlgebraError> {
    let mut basis_echelon: Vec<(usize, Vec<Rat>)> = Vec::new();
    for v in vecs {
        let mut work = v.clone();
        for (piv_col, brow) in &basis_echelon {
            let f = work[*piv_col].clone();
            if !f.coeff_is_zero() {
                for j in *piv_col..dim {
                    work[j] = work[j].clone() - f.clone() * brow[j].clone();
                }
            }
        }
        if let Some(piv_col) = (0..dim).find(|&j| !work[j].coeff_is_zero()) {
            let inv = work[piv_col]
                .inv()
                .ok_or_else(|| AlgebraError::OutOfScope {
                    detail: "zero pivot in syzygy rank check".to_owned(),
                })?;
            for item in &mut work[piv_col..dim] {
                *item = item.clone() * inv.clone();
            }
            basis_echelon.push((piv_col, work));
        }
    }
    Ok(basis_echelon.len())
}

/// 最初の非零成分が `1`（または正の既約分数）になるよう正規化する。
fn normalize_rat_vec(v: &[Rat]) -> Vec<Rat> {
    let Some(first_nz) = v.iter().find(|c| !c.coeff_is_zero()) else {
        return v.to_vec();
    };
    let Some(inv) = first_nz.inv() else {
        return v.to_vec();
    };
    v.iter().map(|c| c.clone() * inv.clone()).collect()
}

fn format_linear_form_q(coeffs: &[Rat], var_names: &[String]) -> String {
    let mut parts = Vec::new();
    for (c, name) in coeffs.iter().zip(var_names) {
        if c.coeff_is_zero() {
            continue;
        }
        let neg = c.num().is_negative();
        let abs_c = if neg { c.neg_ref() } else { c.clone() };
        let is_one = abs_c.num().is_one() && abs_c.den().is_one();
        let term = if is_one {
            name.clone()
        } else {
            format!("{abs_c}*{name}")
        };
        if parts.is_empty() {
            if neg {
                parts.push(format!("-{term}"));
            } else {
                parts.push(term);
            }
        } else if neg {
            parts.push(format!("- {term}"));
        } else {
            parts.push(format!("+ {term}"));
        }
    }
    if parts.is_empty() {
        "0".to_owned()
    } else {
        parts.join(" ")
    }
}

fn lift_z_poly_expr_to_q(expr: &PolyExpr) -> PolyExpr {
    match expr {
        PolyExpr::Const(ScalarLit::Z(n)) => {
            PolyExpr::Const(ScalarLit::rat(n.clone(), BigInt::from(1)).unwrap())
        }
        PolyExpr::Const(other) => PolyExpr::Const(other.clone()),
        PolyExpr::StateVar(s) => PolyExpr::StateVar(s.clone()),
        PolyExpr::ArgVar(s) => PolyExpr::ArgVar(s.clone()),
        PolyExpr::ParamVar(s) => PolyExpr::ParamVar(s.clone()),
        PolyExpr::Unobserved { slot, origin } => PolyExpr::Unobserved {
            slot: slot.clone(),
            origin: origin.clone(),
        },
        PolyExpr::Neg(a) => PolyExpr::Neg(std::sync::Arc::new(lift_z_poly_expr_to_q(a))),
        PolyExpr::Add(a, b) => PolyExpr::sum(lift_z_poly_expr_to_q(a), lift_z_poly_expr_to_q(b)),
        PolyExpr::Sub(a, b) => PolyExpr::diff(lift_z_poly_expr_to_q(a), lift_z_poly_expr_to_q(b)),
        PolyExpr::Mul(a, b) => PolyExpr::prod(lift_z_poly_expr_to_q(a), lift_z_poly_expr_to_q(b)),
        PolyExpr::Pow(a, e) => PolyExpr::pow(lift_z_poly_expr_to_q(a), *e),
    }
}

/// 整数障害の単因子 `divisor` と `rhs_value` から、反例となる最小素数法および最小素数冪法を算出する（PRD C5）。
pub(crate) fn minimal_prime_obstruction_modulus(
    divisor: &BigInt,
    rhs_value: &BigInt,
) -> Option<(BigInt, BigInt)> {
    use num_integer::Integer;
    let d_abs = divisor.abs();
    if d_abs <= BigInt::one() {
        return None;
    }
    let g = d_abs.gcd(&rhs_value.abs());
    let q = &d_abs / &g;
    if q <= BigInt::one() {
        return None;
    }
    let p_min = smallest_prime_factor(&q);
    // p_min^{v_p(rhs) + 1} が d を割り切り rhs を割り切らない最小の p_min 冪
    let mut rhs_rem = rhs_value.abs();
    let mut prime_power = p_min.clone();
    while !rhs_rem.is_zero() && rhs_rem.is_multiple_of(&p_min) {
        rhs_rem /= &p_min;
        prime_power *= &p_min;
    }
    Some((p_min, prime_power))
}

fn smallest_prime_factor(n: &BigInt) -> BigInt {
    use num_integer::Integer;
    let two = BigInt::from(2u32);
    if n.is_multiple_of(&two) {
        return two;
    }
    let mut f = 3u64;
    let limit = 1_000_000u64;
    while f <= limit {
        let fb = BigInt::from(f);
        if &fb * &fb > *n {
            return n.clone();
        }
        if n.is_multiple_of(&fb) {
            return fb;
        }
        f += 2;
    }
    n.clone()
}
