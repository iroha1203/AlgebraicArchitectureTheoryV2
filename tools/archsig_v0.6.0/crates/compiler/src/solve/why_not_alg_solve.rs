//! `solve --why-not` 用の係数域別（Z / Q / Fp）連立等式・可逆元ソルバヘルパ。

use crate::poly_lower::{expr_to_poly, scalar_from_typed_ir_value};
use crate::shigure_bridge::{CompileCtx, map_silence_reason, run_shigure_guarded};
use crate::solve::lower::{
    EntityTupleError, LoweredConstraint, LoweredSolveProblem, SolveLowerOutcome,
    resolve_entity_tuples,
};
use crate::solve::lower_expr::{
    FormulaLowerAcc, TupleEnvArgs, build_tuple_poly_env, collect_poly_missing,
    entity_or_arrow_qname, lower_constraint_formula, poly_err_to_solve_outcome,
};
use crate::solve::restore::{
    bigint_slice_to_param_map, fp_elems_to_param_map, rat_slice_to_param_map,
    sample_affine_points_q,
};
use crate::solve::why_not_alg::{AlgReachability, WhyNotAlgArgs};
use archsig_eval::{EvalError, values_equal};
use archsig_ir::{FieldState, IrValue, ResourceLimitInfo, UndeterminedCode};
use archsig_shigure::algebra::linear::{
    AffineSolutionQ, AffineSolutionZ, SystemPointOutcome, solve_affine_q, solve_affine_z,
    solve_fp_enumeration, solve_polynomial_system_q,
};
use archsig_shigure::algebra::poly::{AlgebraError, Poly, VarOrder, try_affine_rows};
use archsig_shigure::algebra::{ExprBindings, rabinowitsch_solve};
use archsig_shigure::ir::change::PointDomain;
use archsig_shigure::ir::result::SilenceReason;
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use std::collections::{BTreeMap, BTreeSet};

pub(super) enum RawSystemResult {
    Consistent {
        sample: BTreeMap<String, ScalarLit>,
        is_unique: bool,
        fp_solutions: Option<Vec<BTreeMap<String, ScalarLit>>>,
    },
    Inconsistent,
    Undetermined {
        code: UndeterminedCode,
        limit_info: Option<ResourceLimitInfo>,
        detail: String,
    },
    Interrupted {
        signal: archsig_common::control::Signal,
        detail: String,
    },
}

pub(super) fn solve_eq_system(
    ctx: &CompileCtx<'_>,
    prob: &LoweredSolveProblem,
    eq_exprs: &[PolyExpr],
    inv_exprs: &[PolyExpr],
    var_order: &VarOrder,
    bindings: &ExprBindings,
) -> RawSystemResult {
    match &prob.domain {
        CoeffDomain::Z => solve_z_raw(ctx, prob, eq_exprs, inv_exprs, var_order, bindings),
        CoeffDomain::Q => solve_q_raw(ctx, prob, eq_exprs, inv_exprs, var_order, bindings),
        CoeffDomain::Fp(modulus) => {
            solve_fp_raw(ctx, eq_exprs, inv_exprs, var_order, bindings, modulus)
        }
    }
}

pub(super) fn map_algebra_err_raw(err: AlgebraError) -> RawSystemResult {
    match err {
        AlgebraError::Cancelled { signal, detail } => {
            RawSystemResult::Interrupted { signal, detail }
        }
        AlgebraError::ResourceLimitExceeded {
            limit_name,
            limit,
            observed,
            detail,
        } => RawSystemResult::Undetermined {
            code: UndeterminedCode::ResourceLimitExceeded,
            limit_info: Some(ResourceLimitInfo::new(limit_name, limit, observed)),
            detail,
        },
        AlgebraError::UnobservedDependency { slots } => RawSystemResult::Undetermined {
            code: UndeterminedCode::UnobservedDependency,
            limit_info: None,
            detail: format!("unobserved algebraic dependency: {}", slots.join(", ")),
        },
        other => RawSystemResult::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            limit_info: None,
            detail: other.to_string(),
        },
    }
}

fn solve_z_raw(
    ctx: &CompileCtx<'_>,
    prob: &LoweredSolveProblem,
    eq_exprs: &[PolyExpr],
    inv_exprs: &[PolyExpr],
    var_order: &VarOrder,
    bindings: &ExprBindings,
) -> RawSystemResult {
    let expanded = run_shigure_guarded(ctx.ir, ctx.control, || {
        let eqs_z: Result<Vec<_>, _> = eq_exprs
            .iter()
            .map(|p| Poly::from_expr_z(p, bindings))
            .collect();
        let eqs_q: Result<Vec<_>, _> = eq_exprs
            .iter()
            .map(|p| Poly::from_expr_q(p, bindings))
            .collect();
        let invs_q: Result<Vec<_>, _> = inv_exprs
            .iter()
            .map(|p| Poly::from_expr_q(p, bindings))
            .collect();
        Ok::<_, AlgebraError>((eqs_z?, eqs_q?, invs_q?))
    });
    let (eqs_z, eqs_q, invs_q) = match expanded {
        Ok(Ok(x)) => x,
        Ok(Err(e)) => return map_algebra_err_raw(e),
        Err(EvalError::Interrupted { signal, detail }) => {
            return RawSystemResult::Interrupted { signal, detail };
        }
        Err(e) => {
            return RawSystemResult::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: e.to_string(),
            };
        }
    };

    if let Some((mat, rhs)) = try_affine_rows(&eqs_z, var_order.len()) {
        match run_shigure_guarded(ctx.ir, ctx.control, || {
            solve_affine_z(&mat, &rhs, var_order.len())
        }) {
            Ok(Ok(AffineSolutionZ::Consistent {
                particular,
                kernel_basis,
                ..
            })) => {
                let sample = bigint_slice_to_param_map(var_order.vars(), &particular);
                let is_unique = kernel_basis.is_empty();
                if invs_q.is_empty() || is_unique {
                    return RawSystemResult::Consistent {
                        sample,
                        is_unique,
                        fp_solutions: None,
                    };
                }
                match run_shigure_guarded(ctx.ir, ctx.control, || {
                    rabinowitsch_solve(&eqs_q, &invs_q, var_order)
                }) {
                    Ok(Ok(rab)) if rab.is_empty_over_closure => RawSystemResult::Inconsistent,
                    Ok(Err(e)) => map_algebra_err_raw(e),
                    Err(EvalError::Interrupted { signal, detail }) => {
                        RawSystemResult::Interrupted { signal, detail }
                    }
                    Ok(Ok(_)) => RawSystemResult::Undetermined {
                        code: UndeterminedCode::NonlinearPointExistenceOutOfScope,
                        limit_info: None,
                        detail: format!(
                            "cannot decide Z reachability with `invertible` constraints and free parameters in `{}`",
                            prob.change_qname
                        ),
                    },
                    Err(e) => RawSystemResult::Undetermined {
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        limit_info: None,
                        detail: e.to_string(),
                    },
                }
            }
            Ok(Ok(AffineSolutionZ::Inconsistent { .. })) => RawSystemResult::Inconsistent,
            Ok(Err(e)) => map_algebra_err_raw(e),
            Err(EvalError::Interrupted { signal, detail }) => {
                RawSystemResult::Interrupted { signal, detail }
            }
            Err(e) => RawSystemResult::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: e.to_string(),
            },
        }
    } else {
        match run_shigure_guarded(ctx.ir, ctx.control, || {
            rabinowitsch_solve(&eqs_q, &invs_q, var_order)
        }) {
            Ok(Ok(rab)) if rab.is_empty_over_closure => RawSystemResult::Inconsistent,
            Ok(Ok(_)) => RawSystemResult::Undetermined {
                code: UndeterminedCode::NonlinearPointExistenceOutOfScope,
                limit_info: None,
                detail: format!(
                    "nonlinear Z reachability in `{}` is out of exact integer scope",
                    prob.change_qname
                ),
            },
            Ok(Err(e)) => map_algebra_err_raw(e),
            Err(EvalError::Interrupted { signal, detail }) => {
                RawSystemResult::Interrupted { signal, detail }
            }
            Err(e) => RawSystemResult::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: e.to_string(),
            },
        }
    }
}

fn solve_q_raw(
    ctx: &CompileCtx<'_>,
    prob: &LoweredSolveProblem,
    eq_exprs: &[PolyExpr],
    inv_exprs: &[PolyExpr],
    var_order: &VarOrder,
    bindings: &ExprBindings,
) -> RawSystemResult {
    let expanded = run_shigure_guarded(ctx.ir, ctx.control, || {
        let eqs_q: Result<Vec<_>, _> = eq_exprs
            .iter()
            .map(|p| Poly::from_expr_q(p, bindings))
            .collect();
        let invs_q: Result<Vec<_>, _> = inv_exprs
            .iter()
            .map(|p| Poly::from_expr_q(p, bindings))
            .collect();
        Ok::<_, AlgebraError>((eqs_q?, invs_q?))
    });
    let (eqs_q, invs_q) = match expanded {
        Ok(Ok(x)) => x,
        Ok(Err(e)) => return map_algebra_err_raw(e),
        Err(EvalError::Interrupted { signal, detail }) => {
            return RawSystemResult::Interrupted { signal, detail };
        }
        Err(e) => {
            return RawSystemResult::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: e.to_string(),
            };
        }
    };
    let num_vars = var_order.len();
    if let Some((mat, rhs)) = try_affine_rows(&eqs_q, num_vars) {
        return match run_shigure_guarded(ctx.ir, ctx.control, || {
            solve_affine_q(&mat, &rhs, num_vars)
        }) {
            Ok(Ok(AffineSolutionQ::Inconsistent { .. })) => RawSystemResult::Inconsistent,
            Ok(Ok(AffineSolutionQ::Consistent {
                particular,
                kernel_basis,
                ..
            })) => {
                let is_unique = kernel_basis.is_empty();
                if invs_q.is_empty() || is_unique {
                    RawSystemResult::Consistent {
                        sample: rat_slice_to_param_map(var_order.vars(), &particular),
                        is_unique,
                        fp_solutions: None,
                    }
                } else {
                    let pts = sample_affine_points_q(
                        &particular,
                        &kernel_basis,
                        &invs_q,
                        ctx.ir.limits.max_enum_points,
                    );
                    if let Some(pt) = pts.first() {
                        RawSystemResult::Consistent {
                            sample: rat_slice_to_param_map(var_order.vars(), pt),
                            is_unique: false,
                            fp_solutions: None,
                        }
                    } else {
                        match run_shigure_guarded(ctx.ir, ctx.control, || {
                            rabinowitsch_solve(&eqs_q, &invs_q, var_order)
                        }) {
                            Ok(Ok(rab)) if rab.is_empty_over_closure => {
                                RawSystemResult::Inconsistent
                            }
                            Ok(Err(e)) => map_algebra_err_raw(e),
                            Err(EvalError::Interrupted { signal, detail }) => {
                                RawSystemResult::Interrupted { signal, detail }
                            }
                            _ => RawSystemResult::Undetermined {
                                code: UndeterminedCode::NonlinearPointExistenceOutOfScope,
                                limit_info: None,
                                detail: format!(
                                    "cannot find Q point satisfying `invertible` constraints in `{}`",
                                    prob.change_qname
                                ),
                            },
                        }
                    }
                }
            }
            Ok(Err(e)) => map_algebra_err_raw(e),
            Err(EvalError::Interrupted { signal, detail }) => {
                RawSystemResult::Interrupted { signal, detail }
            }
            Err(e) => RawSystemResult::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: e.to_string(),
            },
        };
    }

    if !invs_q.is_empty() {
        return match run_shigure_guarded(ctx.ir, ctx.control, || {
            rabinowitsch_solve(&eqs_q, &invs_q, var_order)
        }) {
            Ok(Ok(rab)) if rab.is_empty_over_closure => RawSystemResult::Inconsistent,
            Ok(Ok(rab)) => {
                if let Some((mat, rhs)) = try_affine_rows(&rab.parameter_equations, num_vars) {
                    match run_shigure_guarded(ctx.ir, ctx.control, || {
                        solve_affine_q(&mat, &rhs, num_vars)
                    }) {
                        Ok(Ok(AffineSolutionQ::Inconsistent { .. })) => RawSystemResult::Inconsistent,
                        Ok(Ok(AffineSolutionQ::Consistent {
                            particular,
                            kernel_basis,
                            ..
                        })) => {
                            let pts = sample_affine_points_q(
                                &particular,
                                &kernel_basis,
                                &invs_q,
                                ctx.ir.limits.max_enum_points,
                            );
                            if let Some(pt) = pts.first() {
                                RawSystemResult::Consistent {
                                    sample: rat_slice_to_param_map(var_order.vars(), pt),
                                    is_unique: kernel_basis.is_empty(),
                                    fp_solutions: None,
                                }
                            } else {
                                RawSystemResult::Undetermined {
                                    code: UndeterminedCode::NonlinearPointExistenceOutOfScope,
                                    limit_info: None,
                                    detail: format!(
                                        "cannot find Q point satisfying `invertible` constraints in `{}`",
                                        prob.change_qname
                                    ),
                                }
                            }
                        }
                        Ok(Err(e)) => map_algebra_err_raw(e),
                        Err(EvalError::Interrupted { signal, detail }) => {
                            RawSystemResult::Interrupted { signal, detail }
                        }
                        Err(e) => RawSystemResult::Undetermined {
                            code: UndeterminedCode::ApplicabilityConditionNotMet,
                            limit_info: None,
                            detail: e.to_string(),
                        },
                    }
                } else {
                    RawSystemResult::Undetermined {
                        code: UndeterminedCode::NonlinearPointExistenceOutOfScope,
                        limit_info: None,
                        detail: format!(
                            "nonlinear Q reachability in `{}` is out of rational point existence scope",
                            prob.change_qname
                        ),
                    }
                }
            }
            Ok(Err(e)) => map_algebra_err_raw(e),
            Err(EvalError::Interrupted { signal, detail }) => {
                RawSystemResult::Interrupted { signal, detail }
            }
            Err(e) => RawSystemResult::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: e.to_string(),
            },
        };
    }

    match run_shigure_guarded(ctx.ir, ctx.control, || {
        solve_polynomial_system_q(&eqs_q, &invs_q, var_order, &PointDomain::RationalPoints)
    }) {
        Ok(SystemPointOutcome::AffineQ(AffineSolutionQ::Consistent {
            particular,
            kernel_basis,
            ..
        })) => RawSystemResult::Consistent {
            sample: rat_slice_to_param_map(var_order.vars(), &particular),
            is_unique: kernel_basis.is_empty(),
            fp_solutions: None,
        },
        Ok(
            SystemPointOutcome::AffineQ(AffineSolutionQ::Inconsistent { .. })
            | SystemPointOutcome::Empty { .. },
        ) => RawSystemResult::Inconsistent,
        Ok(SystemPointOutcome::Undetermined(reason)) => {
            let limit_info = match &reason {
                SilenceReason::ResourceLimitExceeded {
                    limit_name,
                    limit,
                    observed,
                    ..
                } => Some(ResourceLimitInfo::new(limit_name, *limit, *observed)),
                _ => None,
            };
            let (code, detail, _) = map_silence_reason(&reason);
            RawSystemResult::Undetermined {
                code,
                limit_info,
                detail,
            }
        }
        Ok(
            SystemPointOutcome::NonEmptyOverClosure { .. }
            | SystemPointOutcome::AffineZ(_)
            | SystemPointOutcome::FiniteField(_),
        ) => RawSystemResult::Undetermined {
            code: UndeterminedCode::NonlinearPointExistenceOutOfScope,
            limit_info: None,
            detail: format!(
                "nonlinear Q reachability in `{}` is out of rational point existence scope",
                prob.change_qname
            ),
        },
        Err(EvalError::Interrupted { signal, detail }) => {
            RawSystemResult::Interrupted { signal, detail }
        }
        Err(e) => RawSystemResult::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            limit_info: None,
            detail: e.to_string(),
        },
    }
}

fn solve_fp_raw(
    ctx: &CompileCtx<'_>,
    eq_exprs: &[PolyExpr],
    inv_exprs: &[PolyExpr],
    var_order: &VarOrder,
    bindings: &ExprBindings,
    modulus: &num_bigint::BigUint,
) -> RawSystemResult {
    let expanded = run_shigure_guarded(ctx.ir, ctx.control, || {
        let eqs_fp: Result<Vec<_>, _> = eq_exprs
            .iter()
            .map(|p| Poly::from_expr_fp(p, bindings, modulus))
            .collect();
        let invs_fp: Result<Vec<_>, _> = inv_exprs
            .iter()
            .map(|p| Poly::from_expr_fp(p, bindings, modulus))
            .collect();
        Ok::<_, AlgebraError>((eqs_fp?, invs_fp?))
    });
    let (eqs_fp, invs_fp) = match expanded {
        Ok(Ok(x)) => x,
        Ok(Err(e)) => return map_algebra_err_raw(e),
        Err(EvalError::Interrupted { signal, detail }) => {
            return RawSystemResult::Interrupted { signal, detail };
        }
        Err(e) => {
            return RawSystemResult::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: e.to_string(),
            };
        }
    };
    match run_shigure_guarded(ctx.ir, ctx.control, || {
        solve_fp_enumeration(
            &eqs_fp,
            &invs_fp,
            var_order.len(),
            modulus,
            ctx.ir.limits.max_fp_points,
        )
    }) {
        Ok(Ok(res)) if res.solutions.is_empty() => RawSystemResult::Inconsistent,
        Ok(Ok(res)) => {
            let sols: Vec<BTreeMap<String, ScalarLit>> = res
                .solutions
                .iter()
                .map(|s| fp_elems_to_param_map(var_order.vars(), s))
                .collect();
            let sample = sols[0].clone();
            let is_unique = sols.len() == 1;
            RawSystemResult::Consistent {
                sample,
                is_unique,
                fp_solutions: Some(sols),
            }
        }
        Ok(Err(reason)) => {
            let limit_info = match &reason {
                SilenceReason::ResourceLimitExceeded {
                    limit_name,
                    limit,
                    observed,
                    ..
                } => Some(ResourceLimitInfo::new(limit_name, *limit, *observed)),
                _ => None,
            };
            let (code, detail, _) = map_silence_reason(&reason);
            RawSystemResult::Undetermined {
                code,
                limit_info,
                detail,
            }
        }
        Err(EvalError::Interrupted { signal, detail }) => {
            RawSystemResult::Interrupted { signal, detail }
        }
        Err(e) => RawSystemResult::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            limit_info: None,
            detail: e.to_string(),
        },
    }
}

pub(super) enum OverlayGoalLowerOutcome {
    Ready {
        goal_eqs: Vec<PolyExpr>,
        invertibles: Vec<LoweredConstraint>,
    },
    Early(AlgReachability),
}

fn goal_index_of_label(label: &str) -> Option<usize> {
    let rest = label.strip_prefix("goal_")?;
    let idx_str = rest.split('_').next()?;
    idx_str.parse::<usize>().ok()
}

pub(super) fn build_overlay_goals_and_invertibles(
    ctx: &CompileCtx<'_>,
    args: &WhyNotAlgArgs<'_>,
    include_goals: bool,
) -> OverlayGoalLowerOutcome {
    let prob = args.prob;
    let allow_slot_keys: BTreeSet<(String, String)> = prob
        .allow_slots
        .iter()
        .map(|s| (s.subject_id.clone(), s.field_name.clone()))
        .collect();
    let Some(snap) = ctx.ir.object_model.snapshots.get(&prob.snapshot_id) else {
        return OverlayGoalLowerOutcome::Ready {
            goal_eqs: Vec::new(),
            invertibles: prob.invertibles.clone(),
        };
    };
    let has_non_allow_override = args.assign_map.iter().any(|(k, opt_val)| {
        if allow_slot_keys.contains(k) {
            return false;
        }
        let baseline = snap
            .subjects
            .get(&k.0)
            .and_then(|s| s.fields.get(&k.1))
            .and_then(|fs| match fs {
                FieldState::Known { value, .. } => Some(value),
                FieldState::Missing { .. } => None,
            });
        match (baseline, opt_val) {
            (Some(b), Some(v)) => !values_equal(b, v),
            (None, None) => false,
            _ => true,
        }
    });

    if !has_non_allow_override {
        let goal_eqs: Vec<PolyExpr> = if include_goals {
            prob.equalities
                .iter()
                .filter(|c| {
                    goal_index_of_label(&c.label)
                        .is_some_and(|gi| args.param_dependent_goal_indices.contains(&gi))
                })
                .map(|c| c.poly.clone())
                .collect()
        } else {
            Vec::new()
        };
        return OverlayGoalLowerOutcome::Ready {
            goal_eqs,
            invertibles: prob.invertibles.clone(),
        };
    }

    let need_goals = include_goals && !args.param_dependent_goal_indices.is_empty();
    let need_invs = !args.ch.invertible_exprs.is_empty();
    if !need_goals && !need_invs {
        return OverlayGoalLowerOutcome::Ready {
            goal_eqs: Vec::new(),
            invertibles: Vec::new(),
        };
    }

    let mut post_overrides: BTreeMap<(String, String), PolyExpr> = prob
        .allow_slots
        .iter()
        .map(|s| {
            (
                (s.subject_id.clone(), s.field_name.clone()),
                s.post_poly.clone(),
            )
        })
        .collect();
    for ((subj, field), opt_val) in args.assign_map {
        if allow_slot_keys.contains(&(subj.clone(), field.clone())) {
            continue;
        }
        let ov_poly = match opt_val {
            Some(v) => {
                let fty = snap
                    .subjects
                    .get(subj)
                    .and_then(|s| s.fields.get(field))
                    .map(|fs| match fs {
                        FieldState::Known { ty, .. } | FieldState::Missing { ty, .. } => ty,
                    });
                fty.and_then(|ty| scalar_from_typed_ir_value(v, ty, &prob.domain))
                    .map(PolyExpr::constant)
            }
            None => Some(PolyExpr::unobserved(format!("{subj}.{field}"), None)),
        };
        if let Some(p) = ov_poly {
            post_overrides.insert((subj.clone(), field.clone()), p);
        }
    }

    let entity_params: Vec<(String, archsig_lang::check::schema::ResolvedType)> = args
        .ch
        .params
        .iter()
        .filter(|(_, ty)| entity_or_arrow_qname(ty).is_some())
        .cloned()
        .collect();
    let active_tuples: Vec<BTreeMap<String, String>> = match args.when_tuples {
        Some(wt) => wt
            .iter()
            .map(|m| {
                m.iter()
                    .filter_map(|(k, v)| match v {
                        IrValue::SubjectRef { subject, .. } => Some((k.clone(), subject.clone())),
                        _ => None,
                    })
                    .collect()
            })
            .collect(),
        None => match resolve_entity_tuples(
            &prob.snapshot_id,
            snap,
            &entity_params,
            &prob.explicit_bindings,
            ctx.ir.limits.max_enum_points,
        ) {
            Ok(t) => t,
            Err(EntityTupleError::LimitExceeded { max_pts, actual }) => {
                return OverlayGoalLowerOutcome::Early(AlgReachability::Undetermined {
                    code: UndeterminedCode::ResourceLimitExceeded,
                    limit_info: Some(ResourceLimitInfo::new(
                        "max_enum_points",
                        max_pts as u64,
                        actual as u64,
                    )),
                    detail: format!(
                        "entity tuple count {actual} exceeds max_enum_points={max_pts}"
                    ),
                    missing_slots: Vec::new(),
                });
            }
            Err(EntityTupleError::Usage(e)) => {
                return OverlayGoalLowerOutcome::Early(AlgReachability::Undetermined {
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    limit_info: None,
                    detail: e.message,
                    missing_slots: Vec::new(),
                });
            }
        },
    };
    let arg_vars: BTreeMap<String, PolyExpr> = prob
        .search_vars
        .iter()
        .map(|v| (v.clone(), PolyExpr::param(v.clone())))
        .collect();
    let mutable_type_fields: BTreeSet<(String, String)> = args
        .ch
        .allows
        .iter()
        .filter(|a| !args.ch.fixed_fields.contains(&a.type_field))
        .map(|a| a.type_field.clone())
        .collect();

    let mut equalities = Vec::new();
    let mut inequalities_le_zero = Vec::new();
    let mut invertibles = Vec::new();
    let mut missing_acc = BTreeSet::new();

    for (ti, tup) in active_tuples.iter().enumerate() {
        let goal_env = build_tuple_poly_env(TupleEnvArgs {
            ir: ctx.ir,
            snap_id: &prob.snapshot_id,
            module_name: &args.ch.module,
            snap,
            domain: &prob.domain,
            tup,
            arg_vars: &arg_vars,
            post_overrides: &post_overrides,
            separate_pre_post: true,
        });
        if need_goals {
            for &gi in args.param_dependent_goal_indices {
                if let Some(gexpr) = args.ch.goal_exprs.get(gi) {
                    let mut acc = FormulaLowerAcc {
                        ir: ctx.ir,
                        snap_id: &prob.snapshot_id,
                        snap,
                        module_name: &args.ch.module,
                        domain: &prob.domain,
                        label_prefix: &format!("goal_{gi}_t{ti}"),
                        locs: Vec::new(),
                        entity_params: &entity_params,
                        search_vars: &prob.search_vars,
                        mutable_type_fields: &mutable_type_fields,
                        tup,
                        post_overrides: &post_overrides,
                        separate_pre_post: true,
                        equalities: &mut equalities,
                        inequalities_le_zero: &mut inequalities_le_zero,
                        missing_acc: &mut missing_acc,
                    };
                    if let Some(early) =
                        lower_constraint_formula(gexpr, &goal_env, &mut acc, ctx.control, 0)
                    {
                        return OverlayGoalLowerOutcome::Early(map_lower_early(early));
                    }
                }
            }
        }
        for (ii, iexpr) in args.ch.invertible_exprs.iter().enumerate() {
            match expr_to_poly(iexpr, &goal_env, 0) {
                Ok(poly) => {
                    collect_poly_missing(&prob.snapshot_id, &poly, &mut missing_acc);
                    invertibles.push(LoweredConstraint {
                        label: format!("invertible_{ii}_t{ti}"),
                        poly,
                        locations: Vec::new(),
                    });
                }
                Err(e) => {
                    return OverlayGoalLowerOutcome::Early(
                        match poly_err_to_solve_outcome(
                            &e,
                            Some(&prob.snapshot_id),
                            Some(format!(
                                "invertible clause on target overlay: {}",
                                e.message()
                            )),
                            Vec::new(),
                        ) {
                            SolveLowerOutcome::Interrupted { signal, detail } => {
                                AlgReachability::Interrupted { signal, detail }
                            }
                            SolveLowerOutcome::Undetermined {
                                code,
                                limit_info,
                                detail,
                                missing_slots,
                                ..
                            } => AlgReachability::Undetermined {
                                code,
                                limit_info,
                                detail,
                                missing_slots: missing_slots.into_iter().collect(),
                            },
                            _ => AlgReachability::Undetermined {
                                code: UndeterminedCode::ApplicabilityConditionNotMet,
                                limit_info: None,
                                detail: e.message(),
                                missing_slots: Vec::new(),
                            },
                        },
                    );
                }
            }
        }
    }

    if !missing_acc.is_empty() {
        return OverlayGoalLowerOutcome::Early(AlgReachability::Undetermined {
            code: UndeterminedCode::UnobservedDependency,
            limit_info: None,
            detail: format!(
                "parameter-dependent `goal`/`invertible` depends on unobserved slot on target overlay in `{}`",
                prob.change_qname
            ),
            missing_slots: missing_acc.into_iter().collect(),
        });
    }

    OverlayGoalLowerOutcome::Ready {
        goal_eqs: equalities.into_iter().map(|c| c.poly).collect(),
        invertibles,
    }
}

fn map_lower_early(early: SolveLowerOutcome) -> AlgReachability {
    match early {
        SolveLowerOutcome::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
            ..
        } => AlgReachability::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots: missing_slots.into_iter().collect(),
        },
        SolveLowerOutcome::Interrupted { signal, detail } => {
            AlgReachability::Interrupted { signal, detail }
        }
        SolveLowerOutcome::Ready(_) => unreachable!(),
    }
}
