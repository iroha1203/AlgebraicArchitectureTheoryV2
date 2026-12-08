//! `solve --diagnose` の反復矢印連鎖に対する Mittag–Leffler / $\lim^1$ 大域整合診断（第13章 定理13.5・命題13.7）。

use crate::compose::tower_lim1::{shigure_json_to_wire, tower_report_to_finding};
use crate::poly_lower::poly_to_affine_row;
use crate::shigure_bridge::{CompileCtx, run_shigure_guarded};
use crate::solve::lower::LoweredSolveProblem;
use archsig_eval::EvalError;
use archsig_ir::{BackendKind, Finding, Severity, WireJson};
use archsig_shigure::algebra::poly::VarOrder;
use archsig_shigure::algebra::tower_lim1::{
    PeriodicTowerSpec, TowerStepSpec, analyze_periodic_tower_lim1,
};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};

/// `solve --diagnose`（`Refuted` および有限段 `Established` 双方）に反復塔 $\lim^1$ 診断を追記する。
pub(crate) fn append_tower_lim1_diagnostics(
    ctx: &CompileCtx<'_>,
    prob: &LoweredSolveProblem,
    refuted: bool,
    backends: &mut Vec<BackendKind>,
    findings: &mut Vec<Finding>,
    certs: &mut BTreeMap<String, WireJson>,
) -> Result<(), EvalError> {
    let Some(spec) = extract_chain_tower_from_solve(ctx, prob) else {
        return Ok(());
    };
    let limits = ctx.ir.limits.clone();
    let report = match run_shigure_guarded(ctx.ir, ctx.control, || {
        analyze_periodic_tower_lim1(&spec, &limits)
    }) {
        Ok(Ok(r)) => r,
        Ok(Err(_)) => return Ok(()),
        Err(e) => return Err(e),
    };
    if !backends.contains(&BackendKind::Diagnostics) {
        backends.push(BackendKind::Diagnostics);
    }
    certs.insert("tower_lim1".to_owned(), shigure_json_to_wire(&report.to_json()));
    let severity = if refuted {
        Severity::Blocking
    } else {
        Severity::Warning
    };
    if let Some(f) = tower_report_to_finding(&report, severity)
        && !findings.iter().any(|existing| existing.code == f.code)
    {
        findings.push(f);
    }
    Ok(())
}

fn extract_chain_tower_from_solve(
    ctx: &CompileCtx<'_>,
    prob: &LoweredSolveProblem,
) -> Option<PeriodicTowerSpec> {
    let snap = ctx.ir.object_model.snapshots.get(&prob.snapshot_id)?;
    let mut succ: BTreeMap<&str, &str> = BTreeMap::new();
    let mut indeg: BTreeMap<&str, usize> = BTreeMap::new();
    for subj in snap.subjects.values() {
        if subj.is_arrow
            && let Some((Some(from_id), Some(to_id))) = &subj.arrow_endpoints
        {
            if succ.contains_key(from_id.as_str()) {
                return None;
            }
            succ.insert(from_id.as_str(), to_id.as_str());
            *indeg.entry(to_id.as_str()).or_insert(0) += 1;
            indeg.entry(from_id.as_str()).or_insert(0);
        }
    }
    if succ.len() < 2 {
        return None;
    }
    let start = indeg
        .iter()
        .find(|&(s, deg)| *deg == 0 && succ.contains_key(*s))
        .map(|(s, _)| *s)
        .or_else(|| succ.keys().next().copied())?;

    let mut chain = vec![start.to_owned()];
    let mut cur = start;
    let mut visited = BTreeSet::new();
    visited.insert(cur);
    while let Some(&next) = succ.get(cur) {
        chain.push(next.to_owned());
        if !visited.insert(next) {
            break;
        }
        cur = next;
    }
    if chain.len() < 3 {
        return None;
    }

    // 各ステージ主体の探索変数列（型フィールド名順で 1 段あたりの次元 d を一致させる）
    let mut subj_vars: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();
    let mut var_owner: BTreeMap<String, String> = BTreeMap::new();
    for slot in &prob.allow_slots {
        let mut pvars = BTreeSet::new();
        collect_vars_in_poly(&slot.post_poly, &mut pvars);
        if pvars.len() == 1
            && let Some(vn) = pvars.iter().next()
        {
            subj_vars
                .entry(slot.subject_id.clone())
                .or_default()
                .push((slot.field_name.clone(), vn.clone()));
            var_owner.insert(vn.clone(), slot.subject_id.clone());
        }
    }
    for vars in subj_vars.values_mut() {
        vars.sort_by(|a, b| a.0.cmp(&b.0));
        vars.dedup();
    }
    let first_fields: Vec<String> = subj_vars
        .get(&chain[0])?
        .iter()
        .map(|(f, _)| f.clone())
        .collect();
    let d = first_fields.len();
    if d == 0 {
        return None;
    }
    for sid in &chain {
        let fs: Vec<String> = subj_vars.get(sid)?.iter().map(|(f, _)| f.clone()).collect();
        if fs != first_fields {
            return None;
        }
    }

    let var_order = VarOrder::new(prob.search_vars.clone()).ok()?;
    let n_total = var_order.len();
    let var_pos: BTreeMap<&str, usize> = prob
        .search_vars
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_str(), i))
        .collect();

    let mut step_data = Vec::with_capacity(chain.len() - 1);
    let zero_lit = zero_lit_for_domain(&prob.domain)?;
    for w in chain.windows(2) {
        let left_s = &w[0];
        let right_s = &w[1];
        let left_indices: Vec<usize> = subj_vars[left_s]
            .iter()
            .filter_map(|(_, vn)| var_pos.get(vn.as_str()).copied())
            .collect();
        let right_indices: Vec<usize> = subj_vars[right_s]
            .iter()
            .filter_map(|(_, vn)| var_pos.get(vn.as_str()).copied())
            .collect();
        if left_indices.len() != d || right_indices.len() != d {
            return None;
        }
        let allowed: BTreeSet<usize> = left_indices
            .iter()
            .chain(&right_indices)
            .copied()
            .collect();
        let mut pair_eqs = Vec::new();
        for c in &prob.equalities {
            let (row, rhs) = poly_to_affine_row(&c.poly, var_order.vars(), &prob.domain).ok()?;
            let touches_left = left_indices.iter().any(|&i| !is_zero_lit(&row[i]));
            let touches_right = right_indices.iter().any(|&i| !is_zero_lit(&row[i]));
            let outside = (0..n_total).any(|i| !allowed.contains(&i) && !is_zero_lit(&row[i]));
            if touches_left && touches_right && !outside {
                pair_eqs.push((row, rhs));
            }
        }
        if pair_eqs.len() != d {
            return None;
        }
        let step = rows_to_step(&pair_eqs, &left_indices, &right_indices, &prob.domain, &zero_lit)?;
        step_data.push(step);
    }

    // 周期 T = 1 または T = 2 を検出
    for period in [1usize, 2usize] {
        if step_data.len() >= period * 2
            && step_data
                .iter()
                .enumerate()
                .all(|(i, s)| s == &step_data[i % period])
        {
            return Some(PeriodicTowerSpec {
                domain: prob.domain.clone(),
                stage_dim: d,
                period_steps: step_data[..period].to_vec(),
                free_tail_dim: 0,
                degreewise_surjective: true,
            });
        }
    }
    None
}

fn rows_to_step(
    pair_eqs: &[(Vec<ScalarLit>, ScalarLit)],
    left_indices: &[usize],
    right_indices: &[usize],
    domain: &CoeffDomain,
    zero_lit: &ScalarLit,
) -> Option<TowerStepSpec> {
    let d = left_indices.len();
    let mut matrix = vec![vec![zero_lit.clone(); d]; d];
    let mut forcing = vec![zero_lit.clone(); d];
    let mut seen = vec![false; d];
    for (row, rhs) in pair_eqs {
        let left_nz: Vec<usize> = (0..d)
            .filter(|&k| !is_zero_lit(&row[left_indices[k]]))
            .collect();
        let [coord] = left_nz.as_slice() else {
            return None;
        };
        let coeff_l = &row[left_indices[*coord]];
        let sign = if is_one_lit(coeff_l, domain) {
            1i8
        } else if is_neg_one_lit(coeff_l, domain) {
            -1i8
        } else {
            return None;
        };
        if seen[*coord] {
            return None;
        }
        seen[*coord] = true;
        forcing[*coord] = if sign == 1 {
            rhs.clone()
        } else {
            neg_lit_val(rhs, domain)
        };
        for j in 0..d {
            let cj = &row[right_indices[j]];
            matrix[*coord][j] = if sign == 1 {
                neg_lit_val(cj, domain)
            } else {
                cj.clone()
            };
        }
    }
    if !seen.iter().all(|&b| b) {
        return None;
    }
    Some(TowerStepSpec { matrix, forcing })
}

fn zero_lit_for_domain(domain: &CoeffDomain) -> Option<ScalarLit> {
    match domain {
        CoeffDomain::Z => Some(ScalarLit::int(BigInt::from(0))),
        CoeffDomain::Q => ScalarLit::rat(BigInt::from(0), BigInt::from(1)),
        CoeffDomain::Fp(p) => ScalarLit::fp(BigInt::from(0), p.clone()),
    }
}

fn is_zero_lit(s: &ScalarLit) -> bool {
    match s {
        ScalarLit::Z(n) => n == &BigInt::from(0),
        ScalarLit::Q { num, .. } => num == &BigInt::from(0),
        ScalarLit::Fp { value, .. } => value == &num_bigint::BigUint::from(0u32),
    }
}

fn is_one_lit(s: &ScalarLit, domain: &CoeffDomain) -> bool {
    match (s, domain) {
        (ScalarLit::Z(n), CoeffDomain::Z) => n == &BigInt::from(1),
        (ScalarLit::Q { num, den }, CoeffDomain::Q) => {
            num == &BigInt::from(1) && den == &BigInt::from(1)
        }
        (ScalarLit::Fp { value, modulus }, CoeffDomain::Fp(p)) => {
            modulus == p && value == &num_bigint::BigUint::from(1u32)
        }
        _ => false,
    }
}

fn is_neg_one_lit(s: &ScalarLit, domain: &CoeffDomain) -> bool {
    match (s, domain) {
        (ScalarLit::Z(n), CoeffDomain::Z) => n == &BigInt::from(-1),
        (ScalarLit::Q { num, den }, CoeffDomain::Q) => {
            num == &BigInt::from(-1) && den == &BigInt::from(1)
        }
        (ScalarLit::Fp { value, modulus }, CoeffDomain::Fp(p)) => {
            modulus == p && (BigInt::from(value.clone()) + BigInt::from(1)) == BigInt::from(p.clone())
        }
        _ => false,
    }
}

fn neg_lit_val(s: &ScalarLit, domain: &CoeffDomain) -> ScalarLit {
    match (s, domain) {
        (ScalarLit::Z(n), CoeffDomain::Z) => ScalarLit::int(-n),
        (ScalarLit::Q { num, den }, CoeffDomain::Q) => {
            ScalarLit::rat(-num, den.clone()).unwrap_or_else(|| s.clone())
        }
        (ScalarLit::Fp { value, modulus: _ }, CoeffDomain::Fp(p)) => {
            ScalarLit::fp(-BigInt::from(value.clone()), p.clone()).unwrap_or_else(|| s.clone())
        }
        _ => s.clone(),
    }
}

fn collect_vars_in_poly(pe: &PolyExpr, out: &mut BTreeSet<String>) {
    match pe {
        PolyExpr::Const(_) | PolyExpr::Unobserved { .. } => {}
        PolyExpr::ParamVar(v) | PolyExpr::ArgVar(v) | PolyExpr::StateVar(v) => {
            out.insert(v.clone());
        }
        PolyExpr::Neg(a) | PolyExpr::Pow(a, _) => collect_vars_in_poly(a, out),
        PolyExpr::Add(a, b) | PolyExpr::Sub(a, b) | PolyExpr::Mul(a, b) => {
            collect_vars_in_poly(a, out);
            collect_vars_in_poly(b, out);
        }
    }
}
