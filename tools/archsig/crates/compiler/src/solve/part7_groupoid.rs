//! Group E (E2 — 定理 23.2 有限行列版・有限担体版):
//! 1. 実効体（$\mathbb{Q}$ / $\mathbb{F}_p$）上の線形修復族に対する再同定 groupoid
//!    （特解 $h_0$・核基底 $\ker D_S$・ゲージ作用 $C_S^0 \xrightarrow{d^0} C_S^1$・$\ker d^0$・
//!    本質解商・線形不能証明書 $\psi$）を算出し `certificates["reidentification_groupoid"]` を生成する。
//! 2. 有限担体修復（`FiniteRepair`）に対する全解表・比較同型／非可逆射・不能反証データを
//!    `certificates["finite_carrier_reconstruction"]` へ生成する。

use crate::shigure_bridge::{CompileCtx, run_shigure_guarded};
use crate::solve::finite_repair::FiniteRepairSolution;
use crate::solve::lower::LoweredSolveProblem;
use archsig_ir::{IrValue, WireJson, encode_ir_value};
use archsig_shigure::algebra::poly::{Poly, VarOrder};
use archsig_shigure::algebra::syzygy::FieldCoeff;
use archsig_shigure::solver::part7_recon::{
    FiniteCarrierModel, ReidentificationGroupoidCert, compute_reidentification_groupoid_field,
    enumerate_finite_morphisms_and_isos,
};
use std::collections::{BTreeMap, BTreeSet};

/// 有限行列修復系（`eqs` がすべてアフィン）から再同定 groupoid 証明書を生成する。
///
/// ゲージ自由度空間 $C_S^0$ とコバウンダリ $d^0: C_S^0 \to C_S^1$:
/// - 各非固定主体 $u$ に対し、その主体上の未固定探索変数集合 $V(u)$ を抽出する。
/// - 複数主体で全主体が 1 変数のみのときは大域一様並進ゲージ（固定フィールドが無ければ 1 次元）、
///   各主体が複数変数を持つ場合は主体単位の同時並進ゲージ $d^0(b_u) = \sum_{v \in V(u)} e_v$ を構成する。
/// - 独立検算（`cert.verified`）を通過した証明書のみ `Some(cert)` を返す。
pub(crate) fn build_reidentification_groupoid_cert<C: FieldCoeff>(
    ctx: &CompileCtx<'_>,
    prob: &LoweredSolveProblem,
    var_order: &VarOrder,
    eqs: &[Poly<C>],
    zero: &C,
) -> Result<Option<ReidentificationGroupoidCert>, archsig_eval::EvalError> {
    if eqs.is_empty() || !eqs.iter().all(Poly::is_affine) {
        return Ok(None);
    }
    let var_names = var_order.vars();
    let n_vars = var_names.len();
    if n_vars == 0 {
        return Ok(None);
    }

    let mut d_s = Vec::with_capacity(eqs.len());
    let mut rhs = Vec::with_capacity(eqs.len());
    for p in eqs {
        let Some((row, b)) = p.try_affine_row(n_vars) else {
            return Ok(None);
        };
        d_s.push(row);
        rhs.push(b);
    }

    let mut subject_vars: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
    let var_to_idx: BTreeMap<&str, usize> = var_names
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_str(), i))
        .collect();
    for slot in &prob.allow_slots {
        let mut s_vars = BTreeSet::new();
        let mut a_vars = BTreeSet::new();
        let mut p_vars = BTreeSet::new();
        slot.post_poly
            .collect_vars(&mut s_vars, &mut a_vars, &mut p_vars);
        let entry = subject_vars.entry(slot.subject_id.clone()).or_default();
        for vn in s_vars.into_iter().chain(a_vars).chain(p_vars) {
            if let Some(&vi) = var_to_idx.get(vn.as_str()) {
                entry.insert(vi);
            }
        }
    }

    let one = zero.one_like();
    let mut gauge_names: Vec<String> = Vec::new();
    let mut gauge_cols: Vec<Vec<C>> = Vec::new();

    let subj_list: Vec<(String, Vec<usize>)> = subject_vars
        .into_iter()
        .filter(|(_, vs)| !vs.is_empty())
        .map(|(s, vs)| (s, vs.into_iter().collect()))
        .collect();

    if subj_list.len() >= 2 {
        let all_single_var = subj_list.iter().all(|(_, vs)| vs.len() == 1);
        if all_single_var {
            // 各主体が 1 変数のみ: 大域並進ゲージ b_global (d^0 = (1,...,1)^T) を基本ゲージとする
            let mut col = vec![zero.zero_like(); n_vars];
            for (_, vs) in &subj_list {
                for &vi in vs {
                    col[vi] = one.clone();
                }
            }
            gauge_names.push("gauge:global_shift".to_owned());
            gauge_cols.push(col);
        } else {
            // 主体単位の同時並進ゲージ: 各主体 s_k に座標 b_{s_k} を割り当て V(s_k) へ作用
            for (subj_id, vs) in &subj_list {
                let mut col = vec![zero.zero_like(); n_vars];
                for &vi in vs {
                    col[vi] = one.clone();
                }
                gauge_names.push(format!("gauge:{subj_id}"));
                gauge_cols.push(col);
            }
        }
    } else if let Some((subj_id, vs)) = subj_list.first() {
        let mut col = vec![zero.zero_like(); n_vars];
        for &vi in vs {
            col[vi] = one.clone();
        }
        gauge_names.push(format!("gauge:{subj_id}"));
        gauge_cols.push(col);
    }

    let n_gauge = gauge_names.len();
    let mut d0 = vec![vec![zero.zero_like(); n_gauge]; n_vars];
    for (g_idx, col) in gauge_cols.iter().enumerate() {
        for (v_idx, val) in col.iter().enumerate() {
            d0[v_idx][g_idx] = val.clone();
        }
    }

    let cert = match run_shigure_guarded(ctx.ir, ctx.control, || {
        compute_reidentification_groupoid_field(var_names, &d_s, &rhs, &gauge_names, &d0, zero)
    })? {
        Ok(c) => c,
        Err(_) => return Ok(None),
    };

    if !cert.verified {
        return Ok(None);
    }
    Ok(Some(cert))
}

pub(crate) fn insert_reidentification_groupoid_cert<C: FieldCoeff>(
    certs: &mut BTreeMap<String, WireJson>,
    ctx: &CompileCtx<'_>,
    prob: &LoweredSolveProblem,
    var_order: &VarOrder,
    eqs: &[Poly<C>],
    zero: &C,
    expected_solvable: bool,
) -> Result<(), archsig_eval::EvalError> {
    if let Some(cert) = build_reidentification_groupoid_cert(ctx, prob, var_order, eqs, zero)?
        && cert.verified
        && cert.solvable == expected_solvable
    {
        certs.insert("reidentification_groupoid".to_owned(), cert.to_json());
    }
    Ok(())
}

/// 有限担体修復（定理 23.2 有限担体版）の全解表・比較射（非可逆射＋双方向比較同型）証跡を構成する。
pub(crate) fn build_finite_carrier_reconstruction_cert(
    ctx: &CompileCtx<'_>,
    solutions: &[FiniteRepairSolution],
) -> Result<WireJson, archsig_eval::EvalError> {
    let max_enum = ctx.ir.limits.max_enum_points.min(2048);
    let max_models = solutions.len().min(8);
    let mut models: Vec<FiniteCarrierModel> = Vec::with_capacity(max_models);
    let mut all_sorts: BTreeSet<String> = BTreeSet::new();

    for (idx, sol) in solutions.iter().take(max_models).enumerate() {
        let Some(snap) = ctx.ir.object_model.snapshots.get(&sol.snapshot_id) else {
            return Ok(WireJson::obj([
                (
                    "theorem",
                    WireJson::Str("SHIGURE_Thm_23.2_Finite".to_owned()),
                ),
                ("applicable", WireJson::Bool(false)),
                ("reason_code", WireJson::Str("unknown_snapshot".to_owned())),
                (
                    "model_scope",
                    WireJson::Str("repair_assignments".to_owned()),
                ),
                ("verified", WireJson::Bool(false)),
            ]));
        };
        let mut carrier_set: BTreeSet<String> = BTreeSet::new();
        for (subj, _) in sol.assignments.keys() {
            carrier_set.insert(subj.clone());
        }
        let carrier: Vec<String> = carrier_set.into_iter().collect();
        let idx_of: BTreeMap<&str, usize> = carrier
            .iter()
            .enumerate()
            .map(|(i, s)| (s.as_str(), i))
            .collect();
        let mut subj_types: BTreeMap<&str, String> = BTreeMap::new();
        let mut unary_rels: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
        for (si, subj_id) in carrier.iter().enumerate() {
            let Some(subj) = snap.subjects.get(subj_id) else {
                return Ok(WireJson::obj([
                    (
                        "theorem",
                        WireJson::Str("SHIGURE_Thm_23.2_Finite".to_owned()),
                    ),
                    ("applicable", WireJson::Bool(false)),
                    (
                        "reason_code",
                        WireJson::Str("unknown_subject_type".to_owned()),
                    ),
                    (
                        "model_scope",
                        WireJson::Str("repair_assignments".to_owned()),
                    ),
                    ("verified", WireJson::Bool(false)),
                ]));
            };
            all_sorts.insert(subj.type_qname.clone());
            unary_rels
                .entry(format!("sort:{}", subj.type_qname))
                .or_default()
                .insert(si);
            subj_types.insert(subj_id.as_str(), subj.type_qname.clone());
        }
        for ((subj, field), val) in &sol.assignments {
            let si = idx_of[subj.as_str()];
            let tq = &subj_types[subj.as_str()];
            match val {
                IrValue::Bool(b) => {
                    let entry = unary_rels.entry(format!("field:{tq}.{field}")).or_default();
                    if *b {
                        entry.insert(si);
                    }
                }
                IrValue::Ctor { path, args } if args.is_empty() => {
                    unary_rels
                        .entry(format!("field:{tq}.{field}=={path}"))
                        .or_default()
                        .insert(si);
                }
                other => {
                    let enc = encode_ir_value(other).canonical();
                    unary_rels
                        .entry(format!("field:{tq}.{field}=={enc}"))
                        .or_default()
                        .insert(si);
                }
            }
        }
        models.push(FiniteCarrierModel {
            id: format!("sol_{idx}"),
            carrier,
            unary_ops: BTreeMap::new(),
            unary_rels,
            witness_elem: None,
        });
    }
    // Ensure every model shares the complete sort relation signature across compared models.
    for m in &mut models {
        for tq in &all_sorts {
            m.unary_rels.entry(format!("sort:{tq}")).or_default();
        }
    }

    let mut pairwise = Vec::new();
    let mut total_morphisms = 0u64;
    let mut total_isos = 0u64;
    let mut all_verified = true;
    let mut truncated = solutions.len() > max_models;

    for i in 0..models.len() {
        for j in 0..models.len() {
            match run_shigure_guarded(ctx.ir, ctx.control, || {
                enumerate_finite_morphisms_and_isos(&models[i], &models[j], max_enum)
            })? {
                Ok(res) => {
                    total_morphisms =
                        total_morphisms.saturating_add(res.all_morphisms.len() as u64);
                    total_isos =
                        total_isos.saturating_add(res.comparison_isomorphisms.len() as u64);
                    all_verified &= res.verified;
                    pairwise.push(WireJson::obj([
                        ("from", WireJson::Str(models[i].id.clone())),
                        ("to", WireJson::Str(models[j].id.clone())),
                        (
                            "all_morphism_count",
                            WireJson::Nat(res.all_morphisms.len() as u64),
                        ),
                        (
                            "non_invertible_morphism_count",
                            WireJson::Nat(res.non_invertible_morphism_count as u64),
                        ),
                        (
                            "comparison_isomorphism_count",
                            WireJson::Nat(res.comparison_isomorphisms.len() as u64),
                        ),
                        (
                            "rejected_one_way_bijections",
                            WireJson::Nat(res.rejected_one_way_bijections as u64),
                        ),
                        ("truncated", WireJson::Bool(false)),
                        ("verified", WireJson::Bool(res.verified)),
                    ]));
                }
                Err(msg) => {
                    all_verified = false;
                    truncated = true;
                    pairwise.push(WireJson::obj([
                        ("from", WireJson::Str(models[i].id.clone())),
                        ("to", WireJson::Str(models[j].id.clone())),
                        ("truncated", WireJson::Bool(true)),
                        ("verified", WireJson::Bool(false)),
                        ("detail", WireJson::Str(msg)),
                    ]));
                }
            }
        }
    }

    Ok(WireJson::obj([
        (
            "theorem",
            WireJson::Str("SHIGURE_Thm_23.2_Finite".to_owned()),
        ),
        ("applicable", WireJson::Bool(true)),
        (
            "model_scope",
            WireJson::Str("repair_assignments".to_owned()),
        ),
        ("solvable", WireJson::Bool(true)),
        ("total_solutions", WireJson::Nat(solutions.len() as u64)),
        ("models_compared", WireJson::Nat(models.len() as u64)),
        ("total_morphisms", WireJson::Nat(total_morphisms)),
        ("total_comparison_isomorphisms", WireJson::Nat(total_isos)),
        ("truncated", WireJson::Bool(truncated)),
        ("pairwise_comparisons", WireJson::Arr(pairwise)),
        ("verified", WireJson::Bool(all_verified && !truncated)),
    ]))
}
