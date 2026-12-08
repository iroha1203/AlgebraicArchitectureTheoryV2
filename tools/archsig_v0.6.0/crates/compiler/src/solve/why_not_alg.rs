//! `solve --why-not` の代数的 `allow` 像到達可能性チェック。

use crate::poly_lower::scalar_from_typed_ir_value;
use crate::shigure_bridge::{CompileCtx, map_silence_reason, run_shigure_guarded};
use crate::solve::algebraic_finalize::affine_row_from_poly_q;
use crate::solve::lower::LoweredSolveProblem;
use crate::solve::restore::{
    bigint_slice_to_param_map, eval_poly_expr_at, fp_elems_to_param_map, rat_slice_to_param_map,
    sample_affine_points_q,
};
use archsig_eval::{EvalError, format_ir_value};
use archsig_ir::{IrValue, UndeterminedCode};
use archsig_shigure::algebra::linear::{
    AffineSolutionQ, AffineSolutionZ, SystemPointOutcome, solve_affine_q, solve_affine_z,
    solve_fp_enumeration, solve_polynomial_system_q,
};
use archsig_shigure::algebra::poly::{AlgebraError, Poly, VarOrder};
use archsig_shigure::algebra::scalar::Rat;
use archsig_shigure::algebra::{ExprBindings, rabinowitsch_solve};
use archsig_shigure::ir::change::PointDomain;
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use std::collections::BTreeMap;

pub(super) enum AlgReachability {
    Reachable(BTreeMap<String, ScalarLit>),
    Unreachable(String),
    Undetermined {
        code: UndeterminedCode,
        detail: String,
    },
    Interrupted {
        signal: archsig_common::control::Signal,
        detail: String,
    },
}

pub(super) fn check_algebraic_allow_reachability(
    ctx: &CompileCtx<'_>,
    prob: &LoweredSolveProblem,
    assign_map: &BTreeMap<(String, String), Option<IrValue>>,
) -> AlgReachability {
    let mut eq_exprs = Vec::new();
    for slot in &prob.allow_slots {
        let key = (slot.subject_id.clone(), slot.field_name.clone());
        let is_assigned = assign_map.contains_key(&key);
        let target_ir = match assign_map.get(&key) {
            Some(Some(v)) => v.clone(),
            Some(None) => {
                return AlgReachability::Unreachable(format!(
                    "`{}.{}` cannot be set to `missing` under algebraic `allow` in `{}`",
                    slot.subject_id, slot.field_name, prob.change_qname
                ));
            }
            None => match &slot.baseline {
                Some(b) => b.clone(),
                None => continue,
            },
        };
        let Some(lit) = scalar_from_typed_ir_value(&target_ir, &slot.field_ty, &prob.domain) else {
            if is_assigned {
                return AlgReachability::Unreachable(format!(
                    "`{}.{}` = {} is incompatible with algebraic domain {:?}",
                    slot.subject_id,
                    slot.field_name,
                    format_ir_value(&target_ir),
                    prob.domain
                ));
            }
            continue;
        };
        eq_exprs.push(PolyExpr::diff(slot.post_poly.clone(), PolyExpr::Const(lit)));
    }

    if eq_exprs.is_empty() && prob.invertibles.is_empty() {
        return AlgReachability::Reachable(BTreeMap::new());
    }
    if prob.search_vars.is_empty() {
        let empty = BTreeMap::new();
        for eq in &eq_exprs {
            match eval_poly_expr_at(eq, &empty, &prob.domain) {
                Ok(val) if !is_zero_scalar(&val) => {
                    return AlgReachability::Unreachable(format!(
                        "assignment violates fixed algebraic allow relation in `{}`",
                        prob.change_qname
                    ));
                }
                Ok(_) => {}
                Err(e) => {
                    return AlgReachability::Undetermined {
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        detail: e,
                    };
                }
            }
        }
        return AlgReachability::Reachable(empty);
    }

    let var_order = match VarOrder::new(prob.search_vars.clone()) {
        Ok(v) => v,
        Err(e) => return map_algebra_err(e),
    };
    let bindings = ExprBindings::params_only(&var_order);

    match &prob.domain {
        CoeffDomain::Z => check_z(ctx, prob, &eq_exprs, &var_order, &bindings),
        CoeffDomain::Q => check_q(ctx, prob, &eq_exprs, &var_order, &bindings),
        CoeffDomain::Fp(modulus) => check_fp(ctx, prob, &eq_exprs, &var_order, &bindings, modulus),
    }
}

fn check_z(
    ctx: &CompileCtx<'_>,
    prob: &LoweredSolveProblem,
    eq_exprs: &[PolyExpr],
    var_order: &VarOrder,
    bindings: &ExprBindings,
) -> AlgReachability {
    let expanded = run_shigure_guarded(ctx.ir, ctx.control, || {
        let eqs_z: Result<Vec<_>, _> = eq_exprs
            .iter()
            .map(|p| Poly::from_expr_z(p, bindings))
            .collect();
        let eqs_q: Result<Vec<_>, _> = eq_exprs
            .iter()
            .map(|p| Poly::from_expr_q(p, bindings))
            .collect();
        let invs_q: Result<Vec<_>, _> = prob
            .invertibles
            .iter()
            .map(|c| Poly::from_expr_q(&c.poly, bindings))
            .collect();
        Ok::<_, AlgebraError>((eqs_z?, eqs_q?, invs_q?))
    });
    let (eqs_z, eqs_q, invs_q) = match expanded {
        Ok(Ok(x)) => x,
        Ok(Err(e)) => return map_algebra_err(e),
        Err(EvalError::Interrupted { signal, detail }) => {
            return AlgReachability::Interrupted { signal, detail };
        }
        Err(e) => {
            return AlgReachability::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: e.to_string(),
            };
        }
    };

    if eqs_z.iter().all(Poly::is_affine) {
        let (mat, rhs) =
            crate::poly_lower::polys_to_affine_rows(&eqs_z, var_order.len(), &0.into());
        match run_shigure_guarded(ctx.ir, ctx.control, || {
            solve_affine_z(&mat, &rhs, var_order.len())
        }) {
            Ok(Ok(AffineSolutionZ::Consistent {
                particular,
                kernel_basis,
                ..
            })) => {
                if invs_q.is_empty() || kernel_basis.is_empty() {
                    return AlgReachability::Reachable(bigint_slice_to_param_map(
                        var_order.vars(),
                        &particular,
                    ));
                }
                match run_shigure_guarded(ctx.ir, ctx.control, || {
                    rabinowitsch_solve(&eqs_q, &invs_q, var_order)
                }) {
                    Ok(Ok(rab)) if rab.is_empty_over_closure => {
                        return AlgReachability::Unreachable(format!(
                            "assignment is unreachable in Z `allow` image of `{}`",
                            prob.change_qname
                        ));
                    }
                    Ok(Err(e)) => return map_algebra_err(e),
                    Err(EvalError::Interrupted { signal, detail }) => {
                        return AlgReachability::Interrupted { signal, detail };
                    }
                    Ok(Ok(_)) => {
                        return AlgReachability::Undetermined {
                            code: UndeterminedCode::NonlinearPointExistenceOutOfScope,
                            detail: format!(
                                "cannot decide Z `allow` reachability with `invertible` constraints and free parameters in `{}`",
                                prob.change_qname
                            ),
                        };
                    }
                    Err(e) => {
                        return AlgReachability::Undetermined {
                            code: UndeterminedCode::ApplicabilityConditionNotMet,
                            detail: e.to_string(),
                        };
                    }
                }
            }
            Ok(Ok(AffineSolutionZ::Inconsistent { .. })) => {
                return AlgReachability::Unreachable(format!(
                    "assignment is unreachable in Z `allow` image of `{}`",
                    prob.change_qname
                ));
            }
            Ok(Err(e)) => return map_algebra_err(e),
            Err(EvalError::Interrupted { signal, detail }) => {
                return AlgReachability::Interrupted { signal, detail };
            }
            Err(e) => {
                return AlgReachability::Undetermined {
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail: e.to_string(),
                };
            }
        }
    }
    match run_shigure_guarded(ctx.ir, ctx.control, || {
        rabinowitsch_solve(&eqs_q, &invs_q, var_order)
    }) {
        Ok(Ok(rab)) if rab.is_empty_over_closure => AlgReachability::Unreachable(format!(
            "assignment is unreachable in `allow` image of `{}`",
            prob.change_qname
        )),
        Ok(Ok(_)) => AlgReachability::Undetermined {
            code: UndeterminedCode::NonlinearPointExistenceOutOfScope,
            detail: format!(
                "nonlinear Z `allow` reachability in `{}` is out of exact integer scope",
                prob.change_qname
            ),
        },
        Ok(Err(e)) => map_algebra_err(e),
        Err(EvalError::Interrupted { signal, detail }) => {
            AlgReachability::Interrupted { signal, detail }
        }
        Err(e) => AlgReachability::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            detail: e.to_string(),
        },
    }
}

fn map_algebra_err(err: AlgebraError) -> AlgReachability {
    match err {
        AlgebraError::Cancelled { signal, detail } => {
            AlgReachability::Interrupted { signal, detail }
        }
        AlgebraError::ResourceLimitExceeded { detail, .. } => AlgReachability::Undetermined {
            code: UndeterminedCode::ResourceLimitExceeded,
            detail,
        },
        AlgebraError::UnobservedDependency { slots } => AlgReachability::Undetermined {
            code: UndeterminedCode::UnobservedDependency,
            detail: format!("unobserved algebraic dependency: {}", slots.join(", ")),
        },
        other => AlgReachability::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            detail: other.to_string(),
        },
    }
}

fn check_q(
    ctx: &CompileCtx<'_>,
    prob: &LoweredSolveProblem,
    eq_exprs: &[PolyExpr],
    var_order: &VarOrder,
    bindings: &ExprBindings,
) -> AlgReachability {
    let expanded = run_shigure_guarded(ctx.ir, ctx.control, || {
        let eqs_q: Result<Vec<_>, _> = eq_exprs
            .iter()
            .map(|p| Poly::from_expr_q(p, bindings))
            .collect();
        let invs_q: Result<Vec<_>, _> = prob
            .invertibles
            .iter()
            .map(|c| Poly::from_expr_q(&c.poly, bindings))
            .collect();
        Ok::<_, AlgebraError>((eqs_q?, invs_q?))
    });
    let (eqs_q, invs_q) = match expanded {
        Ok(Ok(x)) => x,
        Ok(Err(e)) => return map_algebra_err(e),
        Err(EvalError::Interrupted { signal, detail }) => {
            return AlgReachability::Interrupted { signal, detail };
        }
        Err(e) => {
            return AlgReachability::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: e.to_string(),
            };
        }
    };
    let num_vars = var_order.len();
    if eqs_q.iter().all(Poly::is_affine) {
        let mat_rhs: Vec<(Vec<Rat>, Rat)> = eqs_q
            .iter()
            .map(|p| affine_row_from_poly_q(p, num_vars))
            .collect();
        let mat: Vec<Vec<Rat>> = mat_rhs.iter().map(|(r, _)| r.clone()).collect();
        let rhs: Vec<Rat> = mat_rhs.iter().map(|(_, b)| b.clone()).collect();
        return match run_shigure_guarded(ctx.ir, ctx.control, || {
            solve_affine_q(&mat, &rhs, num_vars)
        }) {
            Ok(Ok(AffineSolutionQ::Inconsistent { .. })) => AlgReachability::Unreachable(format!(
                "assignment is unreachable in Q `allow` image of `{}`",
                prob.change_qname
            )),
            Ok(Ok(AffineSolutionQ::Consistent {
                particular,
                kernel_basis,
                ..
            })) => {
                if invs_q.is_empty() || kernel_basis.is_empty() {
                    AlgReachability::Reachable(rat_slice_to_param_map(
                        var_order.vars(),
                        &particular,
                    ))
                } else {
                    let pts = sample_affine_points_q(
                        &particular,
                        &kernel_basis,
                        &invs_q,
                        ctx.ir.limits.max_enum_points.max(16),
                    );
                    if let Some(pt) = pts.first() {
                        AlgReachability::Reachable(rat_slice_to_param_map(var_order.vars(), pt))
                    } else {
                        match run_shigure_guarded(ctx.ir, ctx.control, || {
                            rabinowitsch_solve(&eqs_q, &invs_q, var_order)
                        }) {
                            Ok(Ok(rab)) if rab.is_empty_over_closure => {
                                AlgReachability::Unreachable(format!(
                                    "assignment is unreachable in Q `allow` image of `{}`",
                                    prob.change_qname
                                ))
                            }
                            Ok(Err(e)) => map_algebra_err(e),
                            Err(EvalError::Interrupted { signal, detail }) => {
                                AlgReachability::Interrupted { signal, detail }
                            }
                            _ => AlgReachability::Undetermined {
                                code: UndeterminedCode::NonlinearPointExistenceOutOfScope,
                                detail: format!(
                                    "cannot find Q point satisfying `invertible` constraints in `{}`",
                                    prob.change_qname
                                ),
                            },
                        }
                    }
                }
            }
            Ok(Err(e)) => map_algebra_err(e),
            Err(EvalError::Interrupted { signal, detail }) => {
                AlgReachability::Interrupted { signal, detail }
            }
            Err(e) => AlgReachability::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: e.to_string(),
            },
        };
    }

    if !invs_q.is_empty() {
        return match run_shigure_guarded(ctx.ir, ctx.control, || {
            rabinowitsch_solve(&eqs_q, &invs_q, var_order)
        }) {
            Ok(Ok(rab)) if rab.is_empty_over_closure => AlgReachability::Unreachable(format!(
                "assignment is unreachable in Q `allow` image of `{}`",
                prob.change_qname
            )),
            Ok(Ok(rab)) if rab.parameter_equations.iter().all(Poly::is_affine) => {
                let mat_rhs: Vec<(Vec<Rat>, Rat)> = rab
                    .parameter_equations
                    .iter()
                    .map(|p| affine_row_from_poly_q(p, num_vars))
                    .collect();
                let mat: Vec<Vec<Rat>> = mat_rhs.iter().map(|(r, _)| r.clone()).collect();
                let rhs: Vec<Rat> = mat_rhs.iter().map(|(_, b)| b.clone()).collect();
                match run_shigure_guarded(ctx.ir, ctx.control, || {
                    solve_affine_q(&mat, &rhs, num_vars)
                }) {
                    Ok(Ok(AffineSolutionQ::Inconsistent { .. })) => {
                        AlgReachability::Unreachable(format!(
                            "assignment is unreachable in Q `allow` image of `{}`",
                            prob.change_qname
                        ))
                    }
                    Ok(Ok(AffineSolutionQ::Consistent {
                        particular,
                        kernel_basis,
                        ..
                    })) => {
                        let pts = sample_affine_points_q(
                            &particular,
                            &kernel_basis,
                            &invs_q,
                            ctx.ir.limits.max_enum_points.max(16),
                        );
                        if let Some(pt) = pts.first() {
                            AlgReachability::Reachable(rat_slice_to_param_map(var_order.vars(), pt))
                        } else {
                            AlgReachability::Undetermined {
                                code: UndeterminedCode::NonlinearPointExistenceOutOfScope,
                                detail: format!(
                                    "cannot find Q point satisfying `invertible` constraints in `{}`",
                                    prob.change_qname
                                ),
                            }
                        }
                    }
                    Ok(Err(e)) => map_algebra_err(e),
                    Err(EvalError::Interrupted { signal, detail }) => {
                        AlgReachability::Interrupted { signal, detail }
                    }
                    Err(e) => AlgReachability::Undetermined {
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        detail: e.to_string(),
                    },
                }
            }
            Ok(Ok(_)) => AlgReachability::Undetermined {
                code: UndeterminedCode::NonlinearPointExistenceOutOfScope,
                detail: format!(
                    "nonlinear Q `allow` reachability in `{}` is out of rational point existence scope",
                    prob.change_qname
                ),
            },
            Ok(Err(e)) => map_algebra_err(e),
            Err(EvalError::Interrupted { signal, detail }) => {
                AlgReachability::Interrupted { signal, detail }
            }
            Err(e) => AlgReachability::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: e.to_string(),
            },
        };
    }

    let outcome = run_shigure_guarded(ctx.ir, ctx.control, || {
        solve_polynomial_system_q(&eqs_q, &invs_q, var_order, &PointDomain::RationalPoints)
    });
    match outcome {
        Ok(SystemPointOutcome::AffineQ(AffineSolutionQ::Consistent { particular, .. })) => {
            AlgReachability::Reachable(rat_slice_to_param_map(var_order.vars(), &particular))
        }
        Ok(
            SystemPointOutcome::AffineQ(AffineSolutionQ::Inconsistent { .. })
            | SystemPointOutcome::Empty { .. },
        ) => AlgReachability::Unreachable(format!(
            "assignment is unreachable in Q `allow` image of `{}`",
            prob.change_qname
        )),
        Ok(SystemPointOutcome::Undetermined(reason)) => {
            let (code, detail, _) = map_silence_reason(&reason);
            AlgReachability::Undetermined { code, detail }
        }
        Ok(
            SystemPointOutcome::NonEmptyOverClosure { .. }
            | SystemPointOutcome::AffineZ(_)
            | SystemPointOutcome::FiniteField(_),
        ) => AlgReachability::Undetermined {
            code: UndeterminedCode::NonlinearPointExistenceOutOfScope,
            detail: format!(
                "nonlinear Q `allow` reachability in `{}` is out of rational point existence scope",
                prob.change_qname
            ),
        },
        Err(EvalError::Interrupted { signal, detail }) => {
            AlgReachability::Interrupted { signal, detail }
        }
        Err(e) => AlgReachability::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            detail: e.to_string(),
        },
    }
}

fn check_fp(
    ctx: &CompileCtx<'_>,
    prob: &LoweredSolveProblem,
    eq_exprs: &[PolyExpr],
    var_order: &VarOrder,
    bindings: &ExprBindings,
    modulus: &num_bigint::BigUint,
) -> AlgReachability {
    let expanded = run_shigure_guarded(ctx.ir, ctx.control, || {
        let eqs_fp: Result<Vec<_>, _> = eq_exprs
            .iter()
            .map(|p| Poly::from_expr_fp(p, bindings, modulus))
            .collect();
        let invs_fp: Result<Vec<_>, _> = prob
            .invertibles
            .iter()
            .map(|c| Poly::from_expr_fp(&c.poly, bindings, modulus))
            .collect();
        Ok::<_, AlgebraError>((eqs_fp?, invs_fp?))
    });
    let (eqs_fp, invs_fp) = match expanded {
        Ok(Ok(x)) => x,
        Ok(Err(e)) => return map_algebra_err(e),
        Err(EvalError::Interrupted { signal, detail }) => {
            return AlgReachability::Interrupted { signal, detail };
        }
        Err(e) => {
            return AlgReachability::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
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
        Ok(Ok(res)) if res.solutions.is_empty() => AlgReachability::Unreachable(format!(
            "assignment is unreachable in Fp({modulus}) `allow` image of `{}`",
            prob.change_qname
        )),
        Ok(Ok(res)) => {
            AlgReachability::Reachable(fp_elems_to_param_map(var_order.vars(), &res.solutions[0]))
        }
        Ok(Err(reason)) => {
            let (code, detail, _) = map_silence_reason(&reason);
            AlgReachability::Undetermined { code, detail }
        }
        Err(EvalError::Interrupted { signal, detail }) => {
            AlgReachability::Interrupted { signal, detail }
        }
        Err(e) => AlgReachability::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            detail: e.to_string(),
        },
    }
}

fn is_zero_scalar(s: &ScalarLit) -> bool {
    match s {
        ScalarLit::Z(n) => n == &num_bigint::BigInt::default(),
        ScalarLit::Q { num, .. } => num == &num_bigint::BigInt::default(),
        ScalarLit::Fp { value, .. } => value == &num_bigint::BigUint::default(),
    }
}
