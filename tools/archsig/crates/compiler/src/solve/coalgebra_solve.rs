//! 第4章 定理 4.3：有限離散＋数値ハイブリッド問題の複製余代数混合ソルバ。

use crate::shigure_bridge::{
    CompileCtx, actions_for_undetermined, finalize_interrupted, map_silence_reason,
    raw_slots_to_keys, run_shigure_guarded,
};
use crate::solve::algebraic_finalize::{
    DomainDispatchCtx, EstablishedArgs, EvalUndetArgs, RefutedDiagArgs, SilenceArgs,
    algebra_err_to_eval_err_in_snapshot, expand_fp_polys, expand_q_polys, expand_z_polys,
    finalize_candidates_established, finalize_eval_undetermined, finalize_refuted_with_diagnosis,
    finalize_silence, handle_alg_error, lift_poly_z_to_q,
};
use crate::solve::coalgebra_lower::DiscreteParamMeta;
use crate::solve::lower::{LoweredConstraint, LoweredSolveProblem};
use crate::solve::restore::{
    bigint_slice_to_param_map, fp_elems_to_param_map, rat_slice_to_param_map,
};
use archsig_eval::{EvalError, SlotKey};
use archsig_ir::{
    BackendKind, EvidenceDoc, IrResult, ResourceLimitInfo, ResponseEnvelope, UndeterminedCode,
    WireJson,
};
use archsig_shigure::algebra::halfspace::{
    HalfspaceConstraint, HalfspaceOutcome, solve_rational_halfspace,
};
use archsig_shigure::algebra::poly::{AlgebraError, Poly, VarOrder};
use archsig_shigure::algebra::scalar::{FpElem, Rat, RingCoeff};
use archsig_shigure::algebra::subst_poly_params;
use archsig_shigure::algebra::system_solve::{
    FpSolveMode, SystemCascadeOptions, SystemCascadeOutcome, solve_fp_system_cascade,
    solve_q_system_cascade, solve_z_system_cascade,
};
use archsig_shigure::algebra::{
    ExprBindings, check_coalgebra_global_emptiness_fp, check_coalgebra_global_emptiness_q,
};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use num_traits::{One, Signed, Zero};
use std::collections::{BTreeMap, BTreeSet};

type IrOut = IrResult<(ResponseEnvelope, EvidenceDoc)>;

fn alg_err_to_branch_stop(snap_id: &str, err: AlgebraError) -> Option<BranchOutcome> {
    match err {
        AlgebraError::Cancelled { signal, detail } => {
            Some(BranchOutcome::Interrupted(signal, detail))
        }
        AlgebraError::ResourceLimitExceeded {
            limit_name,
            limit,
            observed,
            detail,
        } => Some(BranchOutcome::Undetermined {
            code: UndeterminedCode::ResourceLimitExceeded,
            limit_info: Some(ResourceLimitInfo::new(limit_name, limit, observed)),
            detail,
            missing_slots: BTreeSet::new(),
            guarded_operations: Vec::new(),
        }),
        AlgebraError::UnobservedDependency { slots } => Some(BranchOutcome::Undetermined {
            code: UndeterminedCode::UnobservedDependency,
            limit_info: None,
            detail: format!("unobserved slots: {}", slots.join(", ")),
            missing_slots: raw_slots_to_keys(Some(snap_id), &slots),
            guarded_operations: Vec::new(),
        }),
        AlgebraError::DomainMismatch { expected, actual } => Some(BranchOutcome::Undetermined {
            code: UndeterminedCode::UnsupportedCoeffRing,
            limit_info: None,
            detail: format!("coefficient domain mismatch: expected {expected}, got {actual}"),
            missing_slots: BTreeSet::new(),
            guarded_operations: Vec::new(),
        }),
        AlgebraError::InvalidPrimeModulus { modulus } => Some(BranchOutcome::Undetermined {
            code: UndeterminedCode::UnsupportedCoeffRing,
            limit_info: None,
            detail: format!("invalid prime modulus Fp({modulus})"),
            missing_slots: BTreeSet::new(),
            guarded_operations: Vec::new(),
        }),
        AlgebraError::UnknownVariable { name } => Some(BranchOutcome::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            limit_info: None,
            detail: format!("unknown variable `{name}`"),
            missing_slots: BTreeSet::new(),
            guarded_operations: Vec::new(),
        }),
        AlgebraError::ArityMismatch { expected, actual } => Some(BranchOutcome::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            limit_info: None,
            detail: format!("arity mismatch: expected {expected}, got {actual}"),
            missing_slots: BTreeSet::new(),
            guarded_operations: Vec::new(),
        }),
        AlgebraError::OutOfScope { .. } => None,
    }
}

fn eval_err_to_branch_stop(err: EvalError) -> IrResult<BranchOutcome> {
    match err {
        EvalError::Interrupted { signal, detail } => Ok(BranchOutcome::Interrupted(signal, detail)),
        EvalError::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
            guarded_operations,
        } => Ok(BranchOutcome::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
            guarded_operations,
        }),
        other => Err(crate::shigure_bridge::eval_err_to_ir(other)),
    }
}

/// 第4章 定理 4.3：有限離散＋数値ハイブリッド問題を複製余代数で解く。
pub(crate) fn solve_mixed_coalgebra(dctx: &DomainDispatchCtx<'_>) -> IrOut {
    let ctx = dctx.ctx;
    let prob = dctx.prob;

    if let Some(early) = try_coalgebra_global_empty(dctx)? {
        return Ok(early);
    }

    let (combos, truncated) = enumerate_indicator_combos(
        &prob.discrete_params,
        &prob.domain,
        ctx.ir.limits.max_enum_points,
    );
    // ベースラインの離散値を多く維持する分岐（離散変更コスト最小）から優先探索する（#8592）。
    let mut combo_order: Vec<(usize, archsig_ir::IrRat, usize)> = (0..combos.len())
        .map(|combo_idx| {
            let mut disc_cost = archsig_ir::IrRat::from_int(num_bigint::BigInt::from(0));
            let mut disc_changed = 0usize;
            for slot in &prob.allow_slots {
                if let Some(dpost) = &slot.discrete_post
                    && let Some(val) = dpost.branch_values.get(combo_idx)
                {
                    let unchanged = slot.baseline.as_ref().is_some_and(|b| {
                        let norm_b = archsig_eval::normalize_value_for_type(b, &slot.field_ty);
                        archsig_eval::values_equal(&norm_b, val)
                    });
                    if !unchanged {
                        disc_changed += 1;
                        if let Some(sum) = disc_cost.checked_add(&slot.cost) {
                            disc_cost = sum;
                        }
                    }
                }
            }
            (combo_idx, disc_cost, disc_changed)
        })
        .collect();
    combo_order.sort_by(|a, b| {
        a.1.cmp_math(&b.1)
            .then_with(|| a.2.cmp(&b.2))
            .then_with(|| a.0.cmp(&b.0))
    });
    let numeric_vars = collect_numeric_vars(prob);
    let num_order = VarOrder::new(numeric_vars.clone())
        .map_err(|e| archsig_ir::IrError::invalid("var_order", e.to_string()))?;
    let num_bindings = ExprBindings::params_only(&num_order);
    let num_var_costs = extract_numeric_var_costs(prob, &num_order);
    let baseline_hint_z_all =
        crate::solve::algebraic_advanced::extract_baseline_hint_z(prob, &num_order);
    let baseline_hint_q_all =
        crate::solve::algebraic_advanced::extract_baseline_hint_q(prob, &num_order);

    let score_numeric_param_set =
        |pset: &BTreeMap<String, ScalarLit>| -> (archsig_ir::IrRat, usize) {
            let mut ncost = archsig_ir::IrRat::from_int(num_bigint::BigInt::from(0));
            let mut nchanged = 0usize;
            for (vi, vname) in num_order.vars().iter().enumerate() {
                let Some(val) = pset.get(vname) else {
                    continue;
                };
                let unchanged = match val {
                    ScalarLit::Z(z) => baseline_hint_z_all
                        .as_ref()
                        .and_then(|h| h.get(vi))
                        .is_some_and(|b| b == z),
                    ScalarLit::Q { num, den } => baseline_hint_q_all
                        .as_ref()
                        .and_then(|h| h.get(vi))
                        .is_some_and(|b| b.num() == num && b.den() == den),
                    _ => false,
                };
                if !unchanged {
                    nchanged += 1;
                    if let Some(c) = num_var_costs.get(vi)
                        && let Some(sum) = ncost.checked_add(c)
                    {
                        ncost = sum;
                    }
                }
            }
            (ncost, nchanged)
        };

    let mut collected_scored: Vec<(archsig_ir::IrRat, usize, BTreeMap<String, ScalarLit>)> =
        Vec::new();
    let mut first_undet = None;
    let mut has_freedom = false;

    for &(combo_idx, ref disc_cost, disc_changed) in &combo_order {
        let (ind_lits, subst_map) = &combos[combo_idx];
        // 分枝限定打ち切り: すでに `max_cands` 件以上の解があり、かつ上位 `max_cands` 件の最悪合計コストを
        // 離散変更コスト単体で上回った場合のみ探索を終了する（R3 Minor-4）。
        if collected_scored.len() >= dctx.max_cands {
            let kth_cost = &collected_scored[dctx.max_cands - 1].0;
            if disc_cost.cmp_math(kth_cost).is_gt() {
                has_freedom = true;
                break;
            }
        }
        let sub_prob = substitute_branch_problem(prob, &numeric_vars, subst_map);
        match solve_numeric_branch(dctx, &sub_prob, &num_order, &num_bindings, &num_var_costs) {
            Ok(BranchOutcome::Solutions {
                param_sets,
                branch_freedom,
            }) => {
                if branch_freedom {
                    has_freedom = true;
                }
                for mut pset in param_sets {
                    let (num_cost, num_changed) = score_numeric_param_set(&pset);
                    let total_cost = disc_cost
                        .checked_add(&num_cost)
                        .unwrap_or_else(|| disc_cost.clone());
                    let total_changed = disc_changed + num_changed;
                    for (ik, iv) in ind_lits {
                        pset.insert(ik.clone(), iv.clone());
                    }
                    collected_scored.push((total_cost, total_changed, pset));
                }
                collected_scored.sort_by(|a, b| a.0.cmp_math(&b.0).then_with(|| a.1.cmp(&b.1)));
                if collected_scored.len() > dctx.max_cands {
                    has_freedom = true;
                    collected_scored.truncate(dctx.max_cands);
                }
            }
            Ok(BranchOutcome::Refuted) => {}
            Ok(BranchOutcome::Undetermined {
                code,
                limit_info,
                detail,
                missing_slots,
                guarded_operations,
            }) => {
                if first_undet.is_none() {
                    first_undet =
                        Some((code, limit_info, detail, missing_slots, guarded_operations));
                }
            }
            Ok(BranchOutcome::Interrupted(signal, detail)) => {
                return finalize_interrupted(
                    ctx,
                    "solve",
                    dctx.canon,
                    signal,
                    detail,
                    vec![BackendKind::ShigureSolve],
                    dctx.inputs_doc.clone(),
                );
            }
            Err(e) => return Err(e),
        }
    }
    let collected_params: Vec<BTreeMap<String, ScalarLit>> =
        collected_scored.into_iter().map(|(_, _, p)| p).collect();

    if !collected_params.is_empty() {
        let mut certs = BTreeMap::new();
        certs.insert(
            "coalgebra_encoding".to_owned(),
            WireJson::obj([
                ("math_clause", WireJson::Str("aat:part2:4.3".to_owned())),
                (
                    "discrete_params",
                    WireJson::Nat(prob.discrete_params.len() as u64),
                ),
                ("branches_checked", WireJson::Nat(combos.len() as u64)),
                ("verified", WireJson::Bool(true)),
            ]),
        );
        return finalize_candidates_established(
            dctx,
            EstablishedArgs {
                backends: vec![BackendKind::ShigureSolve, BackendKind::Preservation],
                has_freedom: has_freedom || collected_params.len() > 1 || truncated,
                param_sets: collected_params,
                certs,
                findings: Vec::new(),
                summary: format!(
                    "{}: copying coalgebra orthogonal idempotent solver found candidate(s)",
                    prob.change_qname
                ),
            },
        );
    }

    if let Some((code, limit_info, detail, missing_slots, guarded_operations)) = first_undet {
        return finalize_eval_undetermined(
            dctx,
            vec![BackendKind::ShigureSolve],
            EvalUndetArgs {
                code,
                limit_info,
                detail,
                missing_slots: &missing_slots,
                guarded_operations,
            },
        );
    }

    if truncated {
        let limit = ctx.ir.limits.max_enum_points as u64;
        let info = ResourceLimitInfo::new("max_enum_points", limit, limit.saturating_add(1));
        let detail =
            format!("discrete coalgebra branch enumeration truncated at max_enum_points={limit}",);
        let acts = actions_for_undetermined(
            UndeterminedCode::ResourceLimitExceeded,
            Some(&info),
            &detail,
        );
        return finalize_silence(SilenceArgs {
            ctx,
            change_qname: &prob.change_qname,
            canon: dctx.canon,
            cache_key: dctx.cache_key,
            backends: vec![BackendKind::ShigureSolve],
            code: UndeterminedCode::ResourceLimitExceeded,
            limit_info: Some(info),
            detail,
            acts,
            inputs_doc: dctx.inputs_doc.clone(),
        });
    }

    let mut certs = BTreeMap::new();
    let wit = WireJson::obj([
        (
            "kind",
            WireJson::Str("coalgebra_all_branches_empty".to_owned()),
        ),
        ("math_clause", WireJson::Str("aat:part2:4.3".to_owned())),
        ("branches_checked", WireJson::Nat(combos.len() as u64)),
        ("verified", WireJson::Bool(true)),
    ]);
    certs.insert("empty_witness".to_owned(), wit.clone());
    certs.insert("coalgebra_empty_witness".to_owned(), wit);
    finalize_refuted_with_diagnosis(
        dctx,
        RefutedDiagArgs {
            backends: vec![BackendKind::ShigureSolve, BackendKind::Preservation],
            eqs_q: &[],
            z_affine: None,
            has_open_conditions: !prob.invertibles.is_empty(),
            has_ineq: !prob.inequalities_le_zero.is_empty(),
            certs,
            findings: Vec::new(),
            summary: format!(
                "{}: all discrete coalgebra branches are unsatisfiable",
                prob.change_qname
            ),
        },
    )
}

fn handle_global_empty_eval_err(
    dctx: &DomainDispatchCtx<'_>,
    err: EvalError,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let ctx = dctx.ctx;
    match err {
        EvalError::Interrupted { signal, detail } => finalize_interrupted(
            ctx,
            "solve",
            dctx.canon,
            signal,
            detail,
            vec![BackendKind::ShigureSolve],
            dctx.inputs_doc.clone(),
        ),
        EvalError::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
            guarded_operations,
        } => finalize_eval_undetermined(
            dctx,
            vec![BackendKind::ShigureSolve],
            EvalUndetArgs {
                code,
                limit_info,
                detail,
                missing_slots: &missing_slots,
                guarded_operations,
            },
        ),
        other => Err(crate::shigure_bridge::eval_err_to_ir(other)),
    }
}

fn handle_expand_eval_err(
    dctx: &DomainDispatchCtx<'_>,
    err: EvalError,
) -> IrResult<Option<(ResponseEnvelope, EvidenceDoc)>> {
    match err {
        err @ (EvalError::Interrupted { .. } | EvalError::Undetermined { .. }) => {
            Ok(Some(handle_global_empty_eval_err(dctx, err)?))
        }
        _ => Ok(None),
    }
}

fn try_coalgebra_global_empty(
    dctx: &DomainDispatchCtx<'_>,
) -> IrResult<Option<(ResponseEnvelope, EvidenceDoc)>> {
    let ctx = dctx.ctx;
    let prob = dctx.prob;
    let indicator_groups: Vec<Vec<usize>> = prob
        .discrete_params
        .iter()
        .map(|dp| {
            dp.indicator_vars
                .iter()
                .filter_map(|iv| dctx.var_order.vars().iter().position(|v| v == iv))
                .collect()
        })
        .collect();
    let limits = ctx.ir.limits.clone();

    match &prob.domain {
        CoeffDomain::Z | CoeffDomain::Q => {
            let (eqs_q, invs_q) = if matches!(prob.domain, CoeffDomain::Z) {
                match expand_z_polys(ctx, prob, dctx.bindings) {
                    Ok((ez, iz)) => (
                        ez.iter().map(lift_poly_z_to_q).collect::<Vec<_>>(),
                        iz.iter().map(lift_poly_z_to_q).collect::<Vec<_>>(),
                    ),
                    Err(e) => return handle_expand_eval_err(dctx, e),
                }
            } else {
                match expand_q_polys(ctx, prob, dctx.bindings) {
                    Ok((eq, _, iq)) => (eq, iq),
                    Err(e) => return handle_expand_eval_err(dctx, e),
                }
            };
            match run_shigure_guarded(ctx.ir, ctx.control, || {
                check_coalgebra_global_emptiness_q(
                    &eqs_q,
                    &invs_q,
                    &indicator_groups,
                    dctx.var_order,
                    &limits,
                )
            }) {
                Ok(Ok(res)) if res.is_empty => {
                    let wit = WireJson::obj([
                        (
                            "kind",
                            WireJson::Str("coalgebra_global_emptiness".to_owned()),
                        ),
                        ("math_clause", WireJson::Str("aat:part2:4.3".to_owned())),
                        (
                            "witness",
                            res.empty_witness
                                .as_ref()
                                .map_or(WireJson::Null, |w| w.to_json()),
                        ),
                        ("verified", WireJson::Bool(true)),
                    ]);
                    let mut certs = BTreeMap::new();
                    certs.insert("empty_witness".to_owned(), wit.clone());
                    certs.insert("coalgebra_empty_witness".to_owned(), wit);
                    return Ok(Some(finalize_refuted_with_diagnosis(
                        dctx,
                        RefutedDiagArgs {
                            backends: vec![BackendKind::ShigureSolve, BackendKind::Preservation],
                            eqs_q: &[],
                            z_affine: None,
                            has_open_conditions: !invs_q.is_empty(),
                            has_ineq: !prob.inequalities_le_zero.is_empty(),
                            certs,
                            findings: Vec::new(),
                            summary: format!(
                                "{}: copying coalgebra ideal contains 1 across all branches",
                                prob.change_qname
                            ),
                        },
                    )?));
                }
                Ok(Ok(_)) | Ok(Err(AlgebraError::OutOfScope { .. })) => {}
                Ok(Err(err)) => {
                    return Ok(Some(handle_alg_error(
                        dctx,
                        BackendKind::ShigureSolve,
                        err,
                    )?));
                }
                Err(err) => {
                    return Ok(Some(handle_global_empty_eval_err(dctx, err)?));
                }
            }
        }
        CoeffDomain::Fp(m) => {
            let (eqs_fp, invs_fp) = match expand_fp_polys(ctx, prob, dctx.bindings, m) {
                Ok(p) => p,
                Err(e) => return handle_expand_eval_err(dctx, e),
            };
            match run_shigure_guarded(ctx.ir, ctx.control, || {
                let zero_fp = FpElem::try_zero(m.clone())?;
                check_coalgebra_global_emptiness_fp(
                    &eqs_fp,
                    &invs_fp,
                    &indicator_groups,
                    dctx.var_order,
                    &zero_fp,
                    &limits,
                )
            }) {
                Ok(Ok(res)) if res.is_empty => {
                    let wit = WireJson::obj([
                        (
                            "kind",
                            WireJson::Str("coalgebra_global_emptiness".to_owned()),
                        ),
                        ("math_clause", WireJson::Str("aat:part2:4.3".to_owned())),
                        ("modulus", WireJson::Str(m.to_string())),
                        (
                            "witness",
                            res.empty_witness
                                .as_ref()
                                .map_or(WireJson::Null, |w| w.to_json()),
                        ),
                        ("verified", WireJson::Bool(true)),
                    ]);
                    let mut certs = BTreeMap::new();
                    certs.insert("empty_witness".to_owned(), wit.clone());
                    certs.insert("coalgebra_empty_witness".to_owned(), wit);
                    return Ok(Some(finalize_refuted_with_diagnosis(
                        dctx,
                        RefutedDiagArgs {
                            backends: vec![BackendKind::ShigureSolve],
                            eqs_q: &[],
                            z_affine: None,
                            has_open_conditions: !invs_fp.is_empty(),
                            has_ineq: false,
                            certs,
                            findings: Vec::new(),
                            summary: format!(
                                "{}: Fp({m}) copying coalgebra ideal contains 1 across all branches",
                                prob.change_qname
                            ),
                        },
                    )?));
                }
                Ok(Ok(_)) | Ok(Err(AlgebraError::OutOfScope { .. })) => {}
                Ok(Err(err)) => {
                    return Ok(Some(handle_alg_error(
                        dctx,
                        BackendKind::ShigureSolve,
                        err,
                    )?));
                }
                Err(err) => {
                    return Ok(Some(handle_global_empty_eval_err(dctx, err)?));
                }
            }
        }
    }
    Ok(None)
}

enum BranchOutcome {
    Solutions {
        param_sets: Vec<BTreeMap<String, ScalarLit>>,
        branch_freedom: bool,
    },
    Refuted,
    Undetermined {
        code: UndeterminedCode,
        limit_info: Option<ResourceLimitInfo>,
        detail: String,
        missing_slots: BTreeSet<SlotKey>,
        guarded_operations: Vec<String>,
    },
    Interrupted(archsig_common::control::Signal, String),
}

fn collect_numeric_vars(prob: &LoweredSolveProblem) -> Vec<String> {
    let ind_set: BTreeSet<&str> = prob
        .discrete_params
        .iter()
        .flat_map(|dp| dp.indicator_vars.iter().map(String::as_str))
        .collect();
    prob.search_vars
        .iter()
        .filter(|v| !ind_set.contains(v.as_str()))
        .cloned()
        .collect()
}

type IndicatorCombos = Vec<(BTreeMap<String, ScalarLit>, BTreeMap<String, PolyExpr>)>;

fn enumerate_indicator_combos(
    discrete_params: &[DiscreteParamMeta],
    domain: &CoeffDomain,
    max_pts: usize,
) -> (IndicatorCombos, bool) {
    let zero_lit = ScalarLit::zero_for(domain).unwrap_or_else(|_| ScalarLit::int(0));
    let one_lit = ScalarLit::one_for(domain).unwrap_or_else(|_| ScalarLit::int(1));
    let mut combos = vec![(BTreeMap::new(), BTreeMap::new())];
    let mut truncated = false;
    for dp in discrete_params {
        if dp.indicator_vars.is_empty() {
            return (Vec::new(), false);
        }
        let mut next = Vec::new();
        'outer: for (lits, exprs) in &combos {
            for active_idx in 0..dp.indicator_vars.len() {
                if next.len() >= max_pts {
                    truncated = true;
                    break 'outer;
                }
                let mut nl = lits.clone();
                let mut ne = exprs.clone();
                for (j, iv) in dp.indicator_vars.iter().enumerate() {
                    let lit = if j == active_idx {
                        one_lit.clone()
                    } else {
                        zero_lit.clone()
                    };
                    nl.insert(iv.clone(), lit.clone());
                    ne.insert(iv.clone(), PolyExpr::Const(lit));
                }
                next.push((nl, ne));
            }
        }
        combos = next;
    }
    (combos, truncated)
}

fn substitute_branch_problem(
    prob: &LoweredSolveProblem,
    numeric_vars: &[String],
    subst: &BTreeMap<String, PolyExpr>,
) -> LoweredSolveProblem {
    let sub_list = |list: &[LoweredConstraint]| -> Vec<LoweredConstraint> {
        list.iter()
            .filter(|c| !c.label.starts_with("coalgebra_idem_"))
            .map(|c| LoweredConstraint {
                label: c.label.clone(),
                poly: subst_poly_params(&c.poly, subst),
                strict: c.strict,
                locations: c.locations.clone(),
            })
            .collect()
    };
    LoweredSolveProblem {
        change_qname: prob.change_qname.clone(),
        change_module: prob.change_module.clone(),
        snapshot_id: prob.snapshot_id.clone(),
        domain: prob.domain.clone(),
        search_vars: numeric_vars.to_vec(),
        discrete_params: Vec::new(),
        explicit_bindings: prob.explicit_bindings.clone(),
        active_targets: prob.active_targets.clone(),
        allow_slots: Vec::new(),
        equalities: sub_list(&prob.equalities),
        inequalities_le_zero: sub_list(&prob.inequalities_le_zero),
        invertibles: sub_list(&prob.invertibles),
    }
}

fn eval_zero_var_branch(
    ctx: &CompileCtx<'_>,
    sub_prob: &LoweredSolveProblem,
    bindings: &ExprBindings,
) -> IrResult<BranchOutcome> {
    match &sub_prob.domain {
        CoeffDomain::Z => {
            let (eqs, invs) = match expand_z_polys(ctx, sub_prob, bindings) {
                Ok(p) => p,
                Err(e) => return eval_err_to_branch_stop(e),
            };
            let ineqs_z = match run_shigure_guarded(ctx.ir, ctx.control, || {
                sub_prob
                    .inequalities_le_zero
                    .iter()
                    .map(|c| Poly::from_expr_z(&c.poly, bindings).map(|p| (p, c.strict)))
                    .collect::<Result<Vec<_>, _>>()
            }) {
                Ok(Ok(v)) => v,
                Ok(Err(e)) => {
                    return eval_err_to_branch_stop(algebra_err_to_eval_err_in_snapshot(
                        Some(&sub_prob.snapshot_id),
                        e,
                    ));
                }
                Err(e) => return eval_err_to_branch_stop(e),
            };
            let zero_z = num_bigint::BigInt::from(0);
            let ok = eqs.iter().all(|e| e.constant_value().is_zero())
                && ineqs_z.iter().all(|(p, strict)| {
                    let v = p.constant_value();
                    if *strict { v < zero_z } else { v <= zero_z }
                })
                && invs.iter().all(|g| g.constant_value().abs().is_one());
            Ok(if ok {
                BranchOutcome::Solutions {
                    param_sets: vec![BTreeMap::new()],
                    branch_freedom: false,
                }
            } else {
                BranchOutcome::Refuted
            })
        }
        CoeffDomain::Q => match expand_q_polys(ctx, sub_prob, bindings) {
            Ok((eqs, ineqs, invs)) => {
                let zero_r = Rat::zero();
                let ok = eqs.iter().all(|e| e.constant_value().coeff_is_zero())
                    && ineqs
                        .iter()
                        .zip(&sub_prob.inequalities_le_zero)
                        .all(|(q, c)| {
                            let v = q.constant_value();
                            if c.strict { v < zero_r } else { v <= zero_r }
                        })
                    && invs.iter().all(|g| !g.constant_value().coeff_is_zero());
                Ok(if ok {
                    BranchOutcome::Solutions {
                        param_sets: vec![BTreeMap::new()],
                        branch_freedom: false,
                    }
                } else {
                    BranchOutcome::Refuted
                })
            }
            Err(e) => eval_err_to_branch_stop(e),
        },
        CoeffDomain::Fp(m) => match expand_fp_polys(ctx, sub_prob, bindings, m) {
            Ok((eqs, invs)) => {
                let ok = eqs.iter().all(|e| e.constant_value().coeff_is_zero())
                    && invs.iter().all(|g| !g.constant_value().coeff_is_zero());
                Ok(if ok {
                    BranchOutcome::Solutions {
                        param_sets: vec![BTreeMap::new()],
                        branch_freedom: false,
                    }
                } else {
                    BranchOutcome::Refuted
                })
            }
            Err(e) => eval_err_to_branch_stop(e),
        },
    }
}

fn cascade_outcome_to_branch_outcome(
    snap_id: &str,
    var_order: &VarOrder,
    outcome: SystemCascadeOutcome,
) -> BranchOutcome {
    match outcome {
        SystemCascadeOutcome::SolutionsZ {
            points,
            has_freedom,
            ..
        } => BranchOutcome::Solutions {
            param_sets: points
                .iter()
                .map(|p| bigint_slice_to_param_map(var_order.vars(), p))
                .collect(),
            branch_freedom: has_freedom,
        },
        SystemCascadeOutcome::SolutionsQ {
            points,
            has_freedom,
            ..
        } => BranchOutcome::Solutions {
            param_sets: points
                .iter()
                .map(|p| rat_slice_to_param_map(var_order.vars(), p))
                .collect(),
            branch_freedom: has_freedom,
        },
        SystemCascadeOutcome::SolutionsFp {
            solutions,
            has_freedom,
            ..
        } => BranchOutcome::Solutions {
            param_sets: solutions
                .iter()
                .map(|vals| fp_elems_to_param_map(var_order.vars(), vals))
                .collect(),
            branch_freedom: has_freedom,
        },
        SystemCascadeOutcome::Inconsistent(_) => BranchOutcome::Refuted,
        SystemCascadeOutcome::Undetermined(reason) => {
            let (code, detail, _) = map_silence_reason(&reason);
            let missing_slots = match &reason {
                archsig_shigure::ir::result::SilenceReason::UnobservedDependency { slots } => {
                    raw_slots_to_keys(Some(snap_id), slots)
                }
                _ => BTreeSet::new(),
            };
            let guarded_operations = match &reason {
                archsig_shigure::ir::result::SilenceReason::GuardedOperationRequiresModelCheck {
                    guarded_operations,
                    ..
                } => guarded_operations.clone(),
                _ => Vec::new(),
            };
            BranchOutcome::Undetermined {
                code,
                limit_info: crate::shigure_silence::silence_reason_limit_info(&reason),
                detail,
                missing_slots,
                guarded_operations,
            }
        }
    }
}

fn extract_numeric_var_costs(
    prob: &LoweredSolveProblem,
    var_order: &VarOrder,
) -> Vec<archsig_ir::IrRat> {
    let mut costs = vec![archsig_ir::IrRat::from_int(num_bigint::BigInt::from(0)); var_order.len()];
    for slot in &prob.allow_slots {
        let mut refs = BTreeSet::new();
        collect_poly_param_vars(&slot.post_poly, &mut refs);
        for (vi, vname) in var_order.vars().iter().enumerate() {
            if refs.contains(vname)
                && let Some(sum) = costs[vi].checked_add(&slot.cost)
            {
                costs[vi] = sum;
            }
        }
    }
    costs
}

fn collect_poly_param_vars(expr: &PolyExpr, out: &mut BTreeSet<String>) {
    match expr {
        PolyExpr::ParamVar(v) | PolyExpr::StateVar(v) | PolyExpr::ArgVar(v) => {
            out.insert(v.clone());
        }
        PolyExpr::Neg(a) | PolyExpr::Pow(a, _) => collect_poly_param_vars(a, out),
        PolyExpr::Add(a, b) | PolyExpr::Sub(a, b) | PolyExpr::Mul(a, b) => {
            collect_poly_param_vars(a, out);
            collect_poly_param_vars(b, out);
        }
        PolyExpr::Const(_) | PolyExpr::Unobserved { .. } => {}
    }
}

fn solve_numeric_branch(
    dctx: &DomainDispatchCtx<'_>,
    sub_prob: &LoweredSolveProblem,
    var_order: &VarOrder,
    bindings: &ExprBindings,
    var_costs: &[archsig_ir::IrRat],
) -> IrResult<BranchOutcome> {
    let ctx = dctx.ctx;
    let limits = ctx.ir.limits.clone();
    let num_vars = var_order.len();
    if num_vars == 0 {
        return eval_zero_var_branch(ctx, sub_prob, bindings);
    }
    let baseline_hint_z =
        crate::solve::algebraic_advanced::extract_baseline_hint_z(dctx.prob, var_order);
    let baseline_hint_q =
        crate::solve::algebraic_advanced::extract_baseline_hint_q(dctx.prob, var_order);
    let opts = SystemCascadeOptions {
        max_candidates: dctx.max_cands,
        max_enum_points: limits.max_enum_points,
        max_fp_points: limits.max_fp_points,
        fp_mode: FpSolveMode::Algebraic,
        allow_q_affine_with_invs: true,
        baseline_hint_z: baseline_hint_z.as_deref(),
        baseline_hint_q: baseline_hint_q.as_deref(),
        ..SystemCascadeOptions::default()
    };
    match &sub_prob.domain {
        CoeffDomain::Z => solve_numeric_branch_z(
            ctx, sub_prob, var_order, bindings, &opts, &limits, var_costs,
        ),
        CoeffDomain::Q => {
            solve_numeric_branch_q(dctx, sub_prob, var_order, bindings, &opts, &limits)
        }
        CoeffDomain::Fp(m) => {
            let (eqs_fp, invs_fp) = match expand_fp_polys(ctx, sub_prob, bindings, m) {
                Ok(p) => p,
                Err(e) => return eval_err_to_branch_stop(e),
            };
            match run_shigure_guarded(ctx.ir, ctx.control, || {
                solve_fp_system_cascade(&eqs_fp, &invs_fp, var_order, m, &opts, &limits)
            }) {
                Ok(Ok(o)) => Ok(cascade_outcome_to_branch_outcome(
                    &sub_prob.snapshot_id,
                    var_order,
                    o,
                )),
                Ok(Err(e)) => Ok(
                    alg_err_to_branch_stop(&sub_prob.snapshot_id, e).unwrap_or_else(|| {
                        BranchOutcome::Undetermined {
                            code: UndeterminedCode::ApplicabilityConditionNotMet,
                            limit_info: None,
                            detail: "unexpected algebraic error in Fp branch".to_owned(),
                            missing_slots: BTreeSet::new(),
                            guarded_operations: Vec::new(),
                        }
                    }),
                ),
                Err(EvalError::Interrupted { signal, detail }) => {
                    Ok(BranchOutcome::Interrupted(signal, detail))
                }
                Err(e) => Err(crate::shigure_bridge::eval_err_to_ir(e)),
            }
        }
    }
}

fn solve_numeric_branch_z(
    ctx: &CompileCtx<'_>,
    sub_prob: &LoweredSolveProblem,
    var_order: &VarOrder,
    bindings: &ExprBindings,
    opts: &SystemCascadeOptions<'_>,
    limits: &archsig_shigure::limits::ShigureLimits,
    var_costs: &[archsig_ir::IrRat],
) -> IrResult<BranchOutcome> {
    let (eqs_z, invs_z) = match expand_z_polys(ctx, sub_prob, bindings) {
        Ok(p) => p,
        Err(e) => return eval_err_to_branch_stop(e),
    };
    if !sub_prob.inequalities_le_zero.is_empty() {
        if !invs_z.is_empty() {
            return Ok(BranchOutcome::Undetermined {
                code: UndeterminedCode::IntegerInequalityOutOfScope,
                limit_info: None,
                detail: "integer inequalities with invertibles are outside bounded integer branch"
                    .to_owned(),
                missing_slots: BTreeSet::new(),
                guarded_operations: Vec::new(),
            });
        }
        let ineqs_z: Vec<(Poly<num_bigint::BigInt>, bool, String)> =
            match run_shigure_guarded(ctx.ir, ctx.control, || {
                sub_prob
                    .inequalities_le_zero
                    .iter()
                    .map(|c| {
                        Poly::from_expr_z(&c.poly, bindings).map(|p| (p, c.strict, c.label.clone()))
                    })
                    .collect::<Result<Vec<_>, _>>()
            }) {
                Ok(Ok(v)) => v,
                Ok(Err(e)) => {
                    return eval_err_to_branch_stop(algebra_err_to_eval_err_in_snapshot(
                        Some(&sub_prob.snapshot_id),
                        e,
                    ));
                }
                Err(e) => return eval_err_to_branch_stop(e),
            };
        let outcome = match run_shigure_guarded(ctx.ir, ctx.control, || {
            crate::solve::bounded_int::solve_bounded_int_system(
                &eqs_z,
                &ineqs_z,
                var_order,
                limits,
                ctx.control,
            )
        }) {
            Ok(Ok(o)) => o,
            Ok(Err(e)) => {
                return eval_err_to_branch_stop(algebra_err_to_eval_err_in_snapshot(
                    Some(&sub_prob.snapshot_id),
                    e,
                ));
            }
            Err(e) => return eval_err_to_branch_stop(e),
        };
        return Ok(match outcome {
            crate::solve::bounded_int::BoundedIntSolveOutcome::Solutions {
                mut solutions, ..
            } => {
                // `solve_bounded_int_system` の `Solutions` は全整数解を網羅済みのため、
                // 冗長な再求解は行わずベースライン値との変更スロット数・L1 距離最小順で整列する（#8592）。
                if let Some(hint) = opts.baseline_hint_z {
                    let delta_key = |pt: &[num_bigint::BigInt]| -> (
                        archsig_ir::IrRat,
                        usize,
                        num_bigint::BigInt,
                    ) {
                        let mut cost_sum =
                            archsig_ir::IrRat::from_int(num_bigint::BigInt::from(0));
                        let mut changed = 0usize;
                        let mut l1 = num_bigint::BigInt::from(0);
                        for (vi, (v, b)) in pt.iter().zip(hint.iter()).enumerate() {
                            let d = (v - b).abs();
                            if !d.is_zero() {
                                changed += 1;
                                l1 += d;
                                if let Some(c) = var_costs.get(vi)
                                    && let Some(sum) = cost_sum.checked_add(c)
                                {
                                    cost_sum = sum;
                                }
                            }
                        }
                        (cost_sum, changed, l1)
                    };
                    solutions.sort_by(|a, b| {
                        let ka = delta_key(a);
                        let kb = delta_key(b);
                        ka.0.cmp_math(&kb.0)
                            .then_with(|| ka.1.cmp(&kb.1))
                            .then_with(|| ka.2.cmp(&kb.2))
                            .then_with(|| a.cmp(b))
                    });
                }
                let branch_freedom = solutions.len() > 1;
                let param_sets = solutions
                    .iter()
                    .take(opts.max_candidates)
                    .map(|pt| bigint_slice_to_param_map(var_order.vars(), pt))
                    .collect();
                BranchOutcome::Solutions {
                    param_sets,
                    branch_freedom,
                }
            }
            crate::solve::bounded_int::BoundedIntSolveOutcome::Infeasible { .. } => {
                BranchOutcome::Refuted
            }
            crate::solve::bounded_int::BoundedIntSolveOutcome::OutOfScope { detail } => {
                BranchOutcome::Undetermined {
                    code: UndeterminedCode::IntegerInequalityOutOfScope,
                    limit_info: None,
                    detail,
                    missing_slots: BTreeSet::new(),
                    guarded_operations: Vec::new(),
                }
            }
            crate::solve::bounded_int::BoundedIntSolveOutcome::LimitExceeded {
                limit_info,
                detail,
            } => BranchOutcome::Undetermined {
                code: UndeterminedCode::ResourceLimitExceeded,
                limit_info: Some(limit_info),
                detail,
                missing_slots: BTreeSet::new(),
                guarded_operations: Vec::new(),
            },
            crate::solve::bounded_int::BoundedIntSolveOutcome::Interrupted { signal, detail } => {
                BranchOutcome::Interrupted(signal, detail)
            }
        });
    }
    match run_shigure_guarded(ctx.ir, ctx.control, || {
        solve_z_system_cascade(&eqs_z, &invs_z, var_order, opts, limits)
    }) {
        Ok(Ok(o)) => Ok(cascade_outcome_to_branch_outcome(
            &sub_prob.snapshot_id,
            var_order,
            o,
        )),
        Ok(Err(e)) => eval_err_to_branch_stop(algebra_err_to_eval_err_in_snapshot(
            Some(&sub_prob.snapshot_id),
            e,
        )),
        Err(e) => eval_err_to_branch_stop(e),
    }
}

fn solve_numeric_branch_q(
    dctx: &DomainDispatchCtx<'_>,
    sub_prob: &LoweredSolveProblem,
    var_order: &VarOrder,
    bindings: &ExprBindings,
    opts: &SystemCascadeOptions<'_>,
    limits: &archsig_shigure::limits::ShigureLimits,
) -> IrResult<BranchOutcome> {
    let ctx = dctx.ctx;
    let num_vars = var_order.len();
    let (eqs_q, ineqs_q, invs_q) = match expand_q_polys(ctx, sub_prob, bindings) {
        Ok(p) => p,
        Err(e) => return eval_err_to_branch_stop(e),
    };
    if !ineqs_q.is_empty() {
        if !invs_q.is_empty()
            || !eqs_q.iter().all(Poly::is_affine)
            || !ineqs_q.iter().all(Poly::is_affine)
        {
            return Ok(BranchOutcome::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: "nonlinear or open inequalities outside rational halfspace branch"
                    .to_owned(),
                missing_slots: BTreeSet::new(),
                guarded_operations: Vec::new(),
            });
        }
        let mut eq_rows = Vec::with_capacity(eqs_q.len());
        for (i, p) in eqs_q.iter().enumerate() {
            let Some((coeffs, rhs)) = p.try_affine_row(num_vars) else {
                return Ok(BranchOutcome::Undetermined {
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    limit_info: None,
                    detail: "non-affine equality rejected by rational halfspace branch".to_owned(),
                    missing_slots: BTreeSet::new(),
                    guarded_operations: Vec::new(),
                });
            };
            eq_rows.push(HalfspaceConstraint {
                label: format!("b_eq_{i}"),
                coeffs,
                rhs,
                strict: false,
            });
        }
        let mut ineq_rows = Vec::with_capacity(ineqs_q.len());
        for (i, p) in ineqs_q.iter().enumerate() {
            let Some((coeffs, rhs)) = p.try_affine_row(num_vars) else {
                return Ok(BranchOutcome::Undetermined {
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    limit_info: None,
                    detail: "non-affine inequality rejected by rational halfspace branch"
                        .to_owned(),
                    missing_slots: BTreeSet::new(),
                    guarded_operations: Vec::new(),
                });
            };
            let strict = sub_prob
                .inequalities_le_zero
                .get(i)
                .is_some_and(|c| c.strict);
            ineq_rows.push(HalfspaceConstraint {
                label: format!("b_ineq_{i}"),
                coeffs,
                rhs,
                strict,
            });
        }
        return Ok(
            match solve_rational_halfspace(
                num_vars,
                &eq_rows,
                &ineq_rows,
                dctx.max_cands,
                &ctx.ir.limits,
                ctx.control,
            ) {
                Ok(HalfspaceOutcome::Feasible {
                    points,
                    has_freedom,
                    ..
                }) => BranchOutcome::Solutions {
                    param_sets: points
                        .iter()
                        .map(|p| rat_slice_to_param_map(var_order.vars(), p))
                        .collect(),
                    branch_freedom: has_freedom,
                },
                Ok(HalfspaceOutcome::Infeasible { .. }) => BranchOutcome::Refuted,
                Err(AlgebraError::Cancelled { signal, detail }) => {
                    BranchOutcome::Interrupted(signal, detail)
                }
                Err(err) => {
                    let (code, limit_info, detail) = match err {
                        AlgebraError::ResourceLimitExceeded {
                            limit_name,
                            limit,
                            observed,
                            detail,
                        } => (
                            UndeterminedCode::ResourceLimitExceeded,
                            Some(ResourceLimitInfo::new(limit_name, limit, observed)),
                            detail,
                        ),
                        other => (
                            UndeterminedCode::ApplicabilityConditionNotMet,
                            None,
                            other.to_string(),
                        ),
                    };
                    BranchOutcome::Undetermined {
                        code,
                        limit_info,
                        detail,
                        missing_slots: BTreeSet::new(),
                        guarded_operations: Vec::new(),
                    }
                }
            },
        );
    }
    match run_shigure_guarded(ctx.ir, ctx.control, || {
        solve_q_system_cascade(&eqs_q, &invs_q, var_order, opts, limits)
    }) {
        Ok(Ok(o)) => Ok(cascade_outcome_to_branch_outcome(
            &sub_prob.snapshot_id,
            var_order,
            o,
        )),
        Ok(Err(e)) => eval_err_to_branch_stop(algebra_err_to_eval_err_in_snapshot(
            Some(&sub_prob.snapshot_id),
            e,
        )),
        Err(e) => eval_err_to_branch_stop(e),
    }
}
