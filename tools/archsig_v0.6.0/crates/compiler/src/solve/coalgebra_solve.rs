//! 第4章 定理 4.3：有限離散＋数値ハイブリッド問題の複製余代数混合ソルバ。

use crate::shigure_bridge::{
    CompileCtx, actions_for_undetermined, finalize_interrupted, map_silence_reason,
    run_shigure_guarded,
};
use crate::solve::algebraic_finalize::{
    DomainDispatchCtx, EstablishedArgs, RefutedDiagArgs, SilenceArgs, algebra_err_to_eval_err,
    expand_fp_polys, expand_q_polys, expand_z_polys, finalize_candidates_established,
    finalize_refuted_with_diagnosis, finalize_silence, handle_alg_error, lift_poly_z_to_q,
};
use crate::solve::coalgebra_lower::{DiscreteParamMeta, zero_lit_for};
use crate::solve::halfspace::{HalfspaceConstraint, HalfspaceOutcome, solve_rational_halfspace};
use crate::solve::lower::{LoweredConstraint, LoweredSolveProblem};
use crate::solve::restore::{
    bigint_slice_to_param_map, fp_elems_to_param_map, rat_slice_to_param_map,
    sample_affine_points_q,
};
use archsig_eval::EvalError;
use archsig_ir::{
    BackendKind, EvidenceDoc, IrResult, ResourceLimitInfo, ResponseEnvelope, UndeterminedCode,
    WireJson,
};
use archsig_shigure::algebra::fp_solve::{FpAlgebraicOutcome, solve_fp_algebraic};
use archsig_shigure::algebra::hensel::{
    try_hensel_newton_root_q, try_hensel_newton_root_z, try_prime_power_refutation_z,
};
use archsig_shigure::algebra::linear::{
    AffineSolutionQ, AffineSolutionZ, SystemPointOutcome, solve_affine_q, solve_affine_z,
    solve_polynomial_system_q,
};
use archsig_shigure::algebra::poly::{AlgebraError, Poly, VarOrder, try_affine_rows};
use archsig_shigure::algebra::scalar::{FpElem, Rat, RingCoeff};
use archsig_shigure::algebra::{
    ExprBindings, check_coalgebra_global_emptiness_fp, check_coalgebra_global_emptiness_q,
    rabinowitsch_solve,
};
use archsig_shigure::ir::change::PointDomain;
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Signed, Zero};
use std::collections::{BTreeMap, BTreeSet};

type IrOut = IrResult<(ResponseEnvelope, EvidenceDoc)>;

fn alg_err_to_branch_stop(err: AlgebraError) -> Option<BranchOutcome> {
    match err {
        AlgebraError::Cancelled { signal, detail } => Some(BranchOutcome::Interrupted(signal, detail)),
        AlgebraError::ResourceLimitExceeded {
            limit_name,
            limit,
            observed,
            detail,
        } => Some(BranchOutcome::Undetermined {
            code: UndeterminedCode::ResourceLimitExceeded,
            limit_info: Some(ResourceLimitInfo::new(limit_name, limit, observed)),
            detail,
        }),
        AlgebraError::UnobservedDependency { slots } => Some(BranchOutcome::Undetermined {
            code: UndeterminedCode::UnobservedDependency,
            limit_info: None,
            detail: format!("unobserved slots: {}", slots.join(", ")),
        }),
        AlgebraError::DomainMismatch { expected, actual } => Some(BranchOutcome::Undetermined {
            code: UndeterminedCode::UnsupportedCoeffRing,
            limit_info: None,
            detail: format!("coefficient domain mismatch: expected {expected}, got {actual}"),
        }),
        AlgebraError::InvalidPrimeModulus { modulus } => Some(BranchOutcome::Undetermined {
            code: UndeterminedCode::UnsupportedCoeffRing,
            limit_info: None,
            detail: format!("invalid prime modulus Fp({modulus})"),
        }),
        AlgebraError::UnknownVariable { name } => Some(BranchOutcome::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            limit_info: None,
            detail: format!("unknown variable `{name}`"),
        }),
        AlgebraError::ArityMismatch { expected, actual } => Some(BranchOutcome::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            limit_info: None,
            detail: format!("arity mismatch: expected {expected}, got {actual}"),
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
            ..
        } => Ok(BranchOutcome::Undetermined {
            code,
            limit_info,
            detail,
        }),
        other => Err(crate::shigure_bridge::eval_err_to_ir(other)),
    }
}

/// 第4章 定理 4.3：有限離散＋数値ハイブリッド問題を複製余代数で解く。
pub(crate) fn solve_mixed_coalgebra(dctx: &DomainDispatchCtx<'_>) -> IrOut {
    let ctx = dctx.ctx;
    let prob = dctx.prob;

    if matches!(prob.domain, CoeffDomain::Z) && !prob.inequalities_le_zero.is_empty() {
        return finalize_silence(SilenceArgs {
            ctx,
            change_qname: &prob.change_qname,
            canon: dctx.canon,
            cache_key: dctx.cache_key,
            backends: vec![BackendKind::Snf],
            code: UndeterminedCode::IntegerInequalityOutOfScope,
            limit_info: None,
            detail: "integer inequality repair is out of Z SNF scope".to_owned(),
            acts: Vec::new(),
            inputs_doc: dctx.inputs_doc.clone(),
        });
    }

    if let Some(early) = try_coalgebra_global_empty(dctx)? {
        return Ok(early);
    }

    let (combos, truncated) = enumerate_indicator_combos(
        &prob.discrete_params,
        &prob.domain,
        ctx.ir.limits.max_enum_points,
    );
    let numeric_vars = collect_numeric_vars(prob);
    let num_order = VarOrder::new(numeric_vars.clone())
        .map_err(|e| archsig_ir::IrError::invalid("var_order", e.to_string()))?;
    let num_bindings = ExprBindings::params_only(&num_order);

    let mut collected_params: Vec<BTreeMap<String, ScalarLit>> = Vec::new();
    let mut first_undet: Option<(UndeterminedCode, Option<ResourceLimitInfo>, String)> = None;
    let mut has_freedom = false;

    for (ind_lits, subst_map) in &combos {
        if collected_params.len() >= dctx.max_cands {
            has_freedom = true;
            break;
        }
        let sub_prob = substitute_branch_problem(prob, &numeric_vars, subst_map);
        match solve_numeric_branch(dctx, &sub_prob, &num_order, &num_bindings) {
            Ok(BranchOutcome::Solutions {
                param_sets,
                branch_freedom,
            }) => {
                if branch_freedom {
                    has_freedom = true;
                }
                for mut pset in param_sets {
                    if collected_params.len() >= dctx.max_cands {
                        has_freedom = true;
                        break;
                    }
                    for (ik, iv) in ind_lits {
                        pset.insert(ik.clone(), iv.clone());
                    }
                    collected_params.push(pset);
                }
            }
            Ok(BranchOutcome::Refuted) => {}
            Ok(BranchOutcome::Undetermined {
                code,
                limit_info,
                detail,
            }) => {
                if first_undet.is_none() {
                    first_undet = Some((code, limit_info, detail));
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

    if let Some((code, limit_info, detail)) = first_undet {
        let acts = actions_for_undetermined(code, limit_info.as_ref(), &detail);
        return finalize_silence(SilenceArgs {
            ctx,
            change_qname: &prob.change_qname,
            canon: dctx.canon,
            cache_key: dctx.cache_key,
            backends: vec![BackendKind::ShigureSolve],
            code,
            limit_info,
            detail,
            acts,
            inputs_doc: dctx.inputs_doc.clone(),
        });
    }

    if truncated {
        let limit = ctx.ir.limits.max_enum_points as u64;
        let info = ResourceLimitInfo::new("max_enum_points", limit, limit.saturating_add(1));
        let detail = format!(
            "discrete coalgebra branch enumeration truncated at max_enum_points={limit}",
        );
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

fn handle_expand_eval_err(
    dctx: &DomainDispatchCtx<'_>,
    err: EvalError,
) -> IrResult<Option<(ResponseEnvelope, EvidenceDoc)>> {
    let ctx = dctx.ctx;
    match err {
        EvalError::Interrupted { signal, detail } => Ok(Some(finalize_interrupted(
            ctx,
            "solve",
            dctx.canon,
            signal,
            detail,
            vec![BackendKind::ShigureSolve],
            dctx.inputs_doc.clone(),
        )?)),
        EvalError::Undetermined {
            code,
            limit_info,
            detail,
            ..
        } => {
            let acts = actions_for_undetermined(code, limit_info.as_ref(), &detail);
            Ok(Some(finalize_silence(SilenceArgs {
                ctx,
                change_qname: &dctx.prob.change_qname,
                canon: dctx.canon,
                cache_key: dctx.cache_key,
                backends: vec![BackendKind::ShigureSolve],
                code,
                limit_info,
                detail,
                acts,
                inputs_doc: dctx.inputs_doc.clone(),
            })?))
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
                Err(EvalError::Interrupted { signal, detail }) => {
                    return Ok(Some(finalize_interrupted(
                        ctx,
                        "solve",
                        dctx.canon,
                        signal,
                        detail,
                        vec![BackendKind::ShigureSolve],
                        dctx.inputs_doc.clone(),
                    )?));
                }
                _ => {}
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
                Ok(Err(AlgebraError::Cancelled { signal, detail }))
                | Err(EvalError::Interrupted { signal, detail }) => {
                    return Ok(Some(finalize_interrupted(
                        ctx,
                        "solve",
                        dctx.canon,
                        signal,
                        detail,
                        vec![BackendKind::ShigureSolve],
                        dctx.inputs_doc.clone(),
                    )?));
                }
                Ok(Err(err @ AlgebraError::ResourceLimitExceeded { .. })) => {
                    return Ok(Some(handle_alg_error(
                        dctx,
                        BackendKind::ShigureSolve,
                        err,
                    )?));
                }
                _ => {}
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
    let zero_lit = zero_lit_for(domain);
    let one_lit = match domain {
        CoeffDomain::Z => ScalarLit::Z(BigInt::one()),
        CoeffDomain::Q => ScalarLit::Q {
            num: BigInt::one(),
            den: BigInt::from(1),
        },
        CoeffDomain::Fp(m) => ScalarLit::Fp {
            value: BigUint::from(1u32),
            modulus: m.clone(),
        },
    };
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

fn substitute_poly_expr_vars(poly: &PolyExpr, subst: &BTreeMap<String, PolyExpr>) -> PolyExpr {
    match poly {
        PolyExpr::ParamVar(v) => subst.get(v).cloned().unwrap_or_else(|| poly.clone()),
        PolyExpr::Neg(a) => PolyExpr::Neg(Box::new(substitute_poly_expr_vars(a, subst))),
        PolyExpr::Add(a, b) => PolyExpr::Add(
            Box::new(substitute_poly_expr_vars(a, subst)),
            Box::new(substitute_poly_expr_vars(b, subst)),
        ),
        PolyExpr::Sub(a, b) => PolyExpr::Sub(
            Box::new(substitute_poly_expr_vars(a, subst)),
            Box::new(substitute_poly_expr_vars(b, subst)),
        ),
        PolyExpr::Mul(a, b) => PolyExpr::Mul(
            Box::new(substitute_poly_expr_vars(a, subst)),
            Box::new(substitute_poly_expr_vars(b, subst)),
        ),
        PolyExpr::Pow(a, e) => PolyExpr::Pow(Box::new(substitute_poly_expr_vars(a, subst)), *e),
        _ => poly.clone(),
    }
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
                poly: substitute_poly_expr_vars(&c.poly, subst),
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
        entity_bindings: prob.entity_bindings.clone(),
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
        CoeffDomain::Z => match expand_z_polys(ctx, sub_prob, bindings) {
            Ok((eqs, invs)) => {
                let ok = eqs.iter().all(|e| e.constant_value().is_zero())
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
            Err(EvalError::Interrupted { signal, detail }) => {
                Ok(BranchOutcome::Interrupted(signal, detail))
            }
            Err(EvalError::Undetermined {
                code,
                limit_info,
                detail,
                ..
            }) => Ok(BranchOutcome::Undetermined {
                code,
                limit_info,
                detail,
            }),
            Err(e) => Err(crate::shigure_bridge::eval_err_to_ir(e)),
        },
        CoeffDomain::Q => match expand_q_polys(ctx, sub_prob, bindings) {
            Ok((eqs, ineqs, invs)) => {
                let zero_r = Rat::zero();
                let ok = eqs.iter().all(|e| e.constant_value().coeff_is_zero())
                    && ineqs.iter().all(|q| q.constant_value() <= zero_r)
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
            Err(EvalError::Interrupted { signal, detail }) => {
                Ok(BranchOutcome::Interrupted(signal, detail))
            }
            Err(EvalError::Undetermined {
                code,
                limit_info,
                detail,
                ..
            }) => Ok(BranchOutcome::Undetermined {
                code,
                limit_info,
                detail,
            }),
            Err(e) => Err(crate::shigure_bridge::eval_err_to_ir(e)),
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
            Err(EvalError::Interrupted { signal, detail }) => {
                Ok(BranchOutcome::Interrupted(signal, detail))
            }
            Err(EvalError::Undetermined {
                code,
                limit_info,
                detail,
                ..
            }) => Ok(BranchOutcome::Undetermined {
                code,
                limit_info,
                detail,
            }),
            Err(e) => Err(crate::shigure_bridge::eval_err_to_ir(e)),
        },
    }
}

fn solve_numeric_branch(
    dctx: &DomainDispatchCtx<'_>,
    sub_prob: &LoweredSolveProblem,
    var_order: &VarOrder,
    bindings: &ExprBindings,
) -> IrResult<BranchOutcome> {
    let ctx = dctx.ctx;
    let limits = ctx.ir.limits.clone();
    let num_vars = var_order.len();
    if num_vars == 0 {
        return eval_zero_var_branch(ctx, sub_prob, bindings);
    }
    match &sub_prob.domain {
        CoeffDomain::Z => solve_numeric_branch_z(ctx, sub_prob, var_order, bindings, &limits),
        CoeffDomain::Q => solve_numeric_branch_q(dctx, sub_prob, var_order, bindings, &limits),
        CoeffDomain::Fp(m) => {
            let (eqs_fp, invs_fp) = match expand_fp_polys(ctx, sub_prob, bindings, m) {
                Ok(p) => p,
                Err(EvalError::Interrupted { signal, detail }) => {
                    return Ok(BranchOutcome::Interrupted(signal, detail));
                }
                Err(EvalError::Undetermined {
                    code,
                    limit_info,
                    detail,
                    ..
                }) => {
                    return Ok(BranchOutcome::Undetermined {
                        code,
                        limit_info,
                        detail,
                    });
                }
                Err(e) => return Err(crate::shigure_bridge::eval_err_to_ir(e)),
            };
            match run_shigure_guarded(ctx.ir, ctx.control, || {
                solve_fp_algebraic(&eqs_fp, &invs_fp, var_order, m, dctx.max_cands, &limits)
            }) {
                Ok(Ok(FpAlgebraicOutcome::Empty { .. })) => Ok(BranchOutcome::Refuted),
                Ok(Ok(FpAlgebraicOutcome::Solutions(sols))) => Ok(BranchOutcome::Solutions {
                    param_sets: sols
                        .iter()
                        .take(dctx.max_cands)
                        .map(|vals| fp_elems_to_param_map(var_order.vars(), vals))
                        .collect(),
                    branch_freedom: sols.len() > 1,
                }),
                Ok(Err(reason)) => {
                    let (code, detail, _) = map_silence_reason(&reason);
                    Ok(BranchOutcome::Undetermined {
                        code,
                        limit_info: crate::shigure_silence::silence_reason_limit_info(&reason),
                        detail,
                    })
                }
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
    limits: &archsig_shigure::limits::ShigureLimits,
) -> IrResult<BranchOutcome> {
    let num_vars = var_order.len();
    if !sub_prob.inequalities_le_zero.is_empty() {
        return Ok(BranchOutcome::Undetermined {
            code: UndeterminedCode::IntegerInequalityOutOfScope,
            limit_info: None,
            detail: "integer inequality repair is out of Z SNF scope".to_owned(),
        });
    }
    let (eqs_z, invs_z) = match expand_z_polys(ctx, sub_prob, bindings) {
        Ok(p) => p,
        Err(EvalError::Interrupted { signal, detail }) => {
            return Ok(BranchOutcome::Interrupted(signal, detail));
        }
        Err(EvalError::Undetermined {
            code,
            limit_info,
            detail,
            ..
        }) => {
            return Ok(BranchOutcome::Undetermined {
                code,
                limit_info,
                detail,
            });
        }
        Err(e) => return Err(crate::shigure_bridge::eval_err_to_ir(e)),
    };
    if eqs_z.iter().all(Poly::is_affine)
        && let Some((mat, rhs)) = try_affine_rows(&eqs_z, num_vars)
    {
        match run_shigure_guarded(ctx.ir, ctx.control, || solve_affine_z(&mat, &rhs, num_vars)) {
            Ok(Ok(AffineSolutionZ::Inconsistent { .. })) => return Ok(BranchOutcome::Refuted),
            Ok(Ok(AffineSolutionZ::Consistent {
                particular,
                kernel_basis,
                verified: true,
                ..
            })) if kernel_basis.is_empty() || invs_z.is_empty() => {
                let ok_inv = invs_z
                    .iter()
                    .all(|g| g.eval_at(&particular).is_ok_and(|v| v.abs().is_one()));
                if ok_inv {
                    return Ok(BranchOutcome::Solutions {
                        param_sets: vec![bigint_slice_to_param_map(var_order.vars(), &particular)],
                        branch_freedom: !kernel_basis.is_empty(),
                    });
                }
                if kernel_basis.is_empty() {
                    return Ok(BranchOutcome::Refuted);
                }
            }
            Ok(Ok(_)) => {}
            Ok(Err(e)) => {
                return Ok(match algebra_err_to_eval_err(e) {
                    EvalError::Interrupted { signal, detail } => {
                        BranchOutcome::Interrupted(signal, detail)
                    }
                    EvalError::Undetermined {
                        code,
                        limit_info,
                        detail,
                        ..
                    } => BranchOutcome::Undetermined {
                        code,
                        limit_info,
                        detail,
                    },
                    other => BranchOutcome::Undetermined {
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        limit_info: None,
                        detail: other.to_string(),
                    },
                });
            }
            Err(EvalError::Interrupted { signal, detail }) => {
                return Ok(BranchOutcome::Interrupted(signal, detail));
            }
            Err(e) => return Err(crate::shigure_bridge::eval_err_to_ir(e)),
        }
    }
    let eqs_q: Vec<_> = eqs_z.iter().map(lift_poly_z_to_q).collect();
    let invs_q: Vec<_> = invs_z.iter().map(lift_poly_z_to_q).collect();
    match run_shigure_guarded(ctx.ir, ctx.control, || {
        rabinowitsch_solve(&eqs_q, &invs_q, var_order)
    }) {
        Ok(Ok(rab)) if rab.is_empty_over_closure => return Ok(BranchOutcome::Refuted),
        Ok(Ok(_)) => {}
        Ok(Err(e)) => {
            if let Some(stop) = alg_err_to_branch_stop(e) {
                return Ok(stop);
            }
        }
        Err(e) => return eval_err_to_branch_stop(e),
    }
    match run_shigure_guarded(ctx.ir, ctx.control, || {
        try_prime_power_refutation_z(&eqs_z, &invs_z, num_vars, limits)
    }) {
        Ok(Ok(Some(obs))) if obs.verified => return Ok(BranchOutcome::Refuted),
        Ok(Ok(_)) => {}
        Ok(Err(e)) => {
            if let Some(stop) = alg_err_to_branch_stop(e) {
                return Ok(stop);
            }
        }
        Err(e) => return eval_err_to_branch_stop(e),
    }
    match run_shigure_guarded(ctx.ir, ctx.control, || {
        try_hensel_newton_root_z(&eqs_z, &invs_z, num_vars, None, limits)
    }) {
        Ok(Ok(Some(w))) if w.verified => {
            return Ok(BranchOutcome::Solutions {
                param_sets: vec![bigint_slice_to_param_map(var_order.vars(), &w.point)],
                branch_freedom: false,
            });
        }
        Ok(Ok(_)) => {}
        Ok(Err(e)) => {
            if let Some(stop) = alg_err_to_branch_stop(e) {
                return Ok(stop);
            }
        }
        Err(e) => return eval_err_to_branch_stop(e),
    }
    Ok(BranchOutcome::Undetermined {
        code: UndeterminedCode::NonlinearPointExistenceOutOfScope,
        limit_info: None,
        detail: "nonlinear integer branch outside Z decidable scope".to_owned(),
    })
}

fn solve_numeric_branch_q(
    dctx: &DomainDispatchCtx<'_>,
    sub_prob: &LoweredSolveProblem,
    var_order: &VarOrder,
    bindings: &ExprBindings,
    limits: &archsig_shigure::limits::ShigureLimits,
) -> IrResult<BranchOutcome> {
    let ctx = dctx.ctx;
    let num_vars = var_order.len();
    let (eqs_q, ineqs_q, invs_q) = match expand_q_polys(ctx, sub_prob, bindings) {
        Ok(p) => p,
        Err(EvalError::Interrupted { signal, detail }) => {
            return Ok(BranchOutcome::Interrupted(signal, detail));
        }
        Err(EvalError::Undetermined {
            code,
            limit_info,
            detail,
            ..
        }) => {
            return Ok(BranchOutcome::Undetermined {
                code,
                limit_info,
                detail,
            });
        }
        Err(e) => return Err(crate::shigure_bridge::eval_err_to_ir(e)),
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
            });
        }
        let mut eq_rows = Vec::with_capacity(eqs_q.len());
        for (i, p) in eqs_q.iter().enumerate() {
            let Some((coeffs, rhs)) = p.try_affine_row(num_vars) else {
                return Ok(BranchOutcome::Undetermined {
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    limit_info: None,
                    detail: "non-affine equality rejected by rational halfspace branch".to_owned(),
                });
            };
            eq_rows.push(HalfspaceConstraint {
                label: format!("b_eq_{i}"),
                coeffs,
                rhs,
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
                });
            };
            ineq_rows.push(HalfspaceConstraint {
                label: format!("b_ineq_{i}"),
                coeffs,
                rhs,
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
                HalfspaceOutcome::Feasible {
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
                HalfspaceOutcome::Infeasible { .. } => BranchOutcome::Refuted,
                HalfspaceOutcome::Undetermined {
                    code,
                    limit_info,
                    detail,
                } => BranchOutcome::Undetermined {
                    code,
                    limit_info,
                    detail,
                },
                HalfspaceOutcome::Interrupted { signal, detail } => {
                    BranchOutcome::Interrupted(signal, detail)
                }
            },
        );
    }
    if invs_q.is_empty() && eqs_q.iter().all(Poly::is_affine) {
        match run_shigure_guarded(ctx.ir, ctx.control, || {
            solve_polynomial_system_q(&eqs_q, &[], var_order, &PointDomain::RationalPoints)
        }) {
            Ok(SystemPointOutcome::AffineQ(AffineSolutionQ::Consistent {
                particular,
                kernel_basis,
                ..
            })) => {
                let pts = sample_affine_points_q(&particular, &kernel_basis, &[], dctx.max_cands);
                return Ok(BranchOutcome::Solutions {
                    param_sets: pts
                        .iter()
                        .map(|p| rat_slice_to_param_map(var_order.vars(), p))
                        .collect(),
                    branch_freedom: !kernel_basis.is_empty(),
                });
            }
            Ok(SystemPointOutcome::AffineQ(AffineSolutionQ::Inconsistent { .. })) => {
                return Ok(BranchOutcome::Refuted);
            }
            Ok(SystemPointOutcome::Undetermined(reason)) => {
                let (code, detail, _) = map_silence_reason(&reason);
                return Ok(BranchOutcome::Undetermined {
                    code,
                    limit_info: crate::shigure_silence::silence_reason_limit_info(&reason),
                    detail,
                });
            }
            Ok(_) => {}
            Err(e) => return eval_err_to_branch_stop(e),
        }
    }
    match run_shigure_guarded(ctx.ir, ctx.control, || {
        rabinowitsch_solve(&eqs_q, &invs_q, var_order)
    }) {
        Ok(Ok(rab)) => {
            if rab.is_empty_over_closure {
                return Ok(BranchOutcome::Refuted);
            }
            if let Some((mat, rhs)) = try_affine_rows(&rab.parameter_equations, num_vars) {
                match run_shigure_guarded(ctx.ir, ctx.control, || {
                    solve_affine_q(&mat, &rhs, num_vars)
                }) {
                    Ok(Ok(AffineSolutionQ::Consistent {
                        particular,
                        kernel_basis,
                        ..
                    })) => {
                        let pts = sample_affine_points_q(
                            &particular,
                            &kernel_basis,
                            &invs_q,
                            dctx.max_cands,
                        );
                        if !pts.is_empty() {
                            return Ok(BranchOutcome::Solutions {
                                param_sets: pts
                                    .iter()
                                    .map(|p| rat_slice_to_param_map(var_order.vars(), p))
                                    .collect(),
                                branch_freedom: !kernel_basis.is_empty(),
                            });
                        }
                    }
                    Ok(Ok(_)) => {}
                    Ok(Err(e)) => {
                        if let Some(stop) = alg_err_to_branch_stop(e) {
                            return Ok(stop);
                        }
                    }
                    Err(e) => return eval_err_to_branch_stop(e),
                }
            }
        }
        Ok(Err(e)) => {
            if let Some(stop) = alg_err_to_branch_stop(e) {
                return Ok(stop);
            }
        }
        Err(e) => return eval_err_to_branch_stop(e),
    }
    match run_shigure_guarded(ctx.ir, ctx.control, || {
        try_hensel_newton_root_q(&eqs_q, &invs_q, num_vars, None, limits)
    }) {
        Ok(Ok(Some(w))) if w.verified => {
            return Ok(BranchOutcome::Solutions {
                param_sets: vec![rat_slice_to_param_map(var_order.vars(), &w.point)],
                branch_freedom: false,
            });
        }
        Ok(Ok(_)) => {}
        Ok(Err(e)) => {
            if let Some(stop) = alg_err_to_branch_stop(e) {
                return Ok(stop);
            }
        }
        Err(e) => return eval_err_to_branch_stop(e),
    }
    Ok(BranchOutcome::Undetermined {
        code: UndeterminedCode::NonlinearPointExistenceOutOfScope,
        limit_info: None,
        detail: "nonlinear rational branch outside decidable scope".to_owned(),
    })
}
