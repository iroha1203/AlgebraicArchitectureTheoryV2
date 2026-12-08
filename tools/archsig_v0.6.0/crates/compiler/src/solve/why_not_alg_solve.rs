//! `solve --why-not` 用の係数域別（Z / Q / Fp）連立等式・可逆元ソルバヘルパ。

use crate::shigure_bridge::{CompileCtx, map_silence_reason, run_shigure_guarded};
use crate::solve::algebraic_finalize::affine_row_from_poly_q;
use crate::solve::lower::LoweredSolveProblem;
use crate::solve::restore::{
    bigint_slice_to_param_map, fp_elems_to_param_map, rat_slice_to_param_map,
    sample_affine_points_q,
};
use archsig_eval::EvalError;
use archsig_ir::UndeterminedCode;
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

pub(super) enum RawSystemResult {
    Consistent {
        sample: BTreeMap<String, ScalarLit>,
        is_unique: bool,
        fp_solutions: Option<Vec<BTreeMap<String, ScalarLit>>>,
    },
    Inconsistent,
    Undetermined {
        code: UndeterminedCode,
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
        AlgebraError::ResourceLimitExceeded { detail, .. } => RawSystemResult::Undetermined {
            code: UndeterminedCode::ResourceLimitExceeded,
            detail,
        },
        AlgebraError::UnobservedDependency { slots } => RawSystemResult::Undetermined {
            code: UndeterminedCode::UnobservedDependency,
            detail: format!("unobserved algebraic dependency: {}", slots.join(", ")),
        },
        other => RawSystemResult::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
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
                        detail: format!(
                            "cannot decide Z reachability with `invertible` constraints and free parameters in `{}`",
                            prob.change_qname
                        ),
                    },
                    Err(e) => RawSystemResult::Undetermined {
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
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
                        ctx.ir.limits.max_enum_points.max(16),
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
                detail: e.to_string(),
            },
        };
    }

    if !invs_q.is_empty() {
        return match run_shigure_guarded(ctx.ir, ctx.control, || {
            rabinowitsch_solve(&eqs_q, &invs_q, var_order)
        }) {
            Ok(Ok(rab)) if rab.is_empty_over_closure => RawSystemResult::Inconsistent,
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
                            ctx.ir.limits.max_enum_points.max(16),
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
                        detail: e.to_string(),
                    },
                }
            }
            Ok(Ok(_)) => RawSystemResult::Undetermined {
                code: UndeterminedCode::NonlinearPointExistenceOutOfScope,
                detail: format!(
                    "nonlinear Q reachability in `{}` is out of rational point existence scope",
                    prob.change_qname
                ),
            },
            Ok(Err(e)) => map_algebra_err_raw(e),
            Err(EvalError::Interrupted { signal, detail }) => {
                RawSystemResult::Interrupted { signal, detail }
            }
            Err(e) => RawSystemResult::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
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
            let (code, detail, _) = map_silence_reason(&reason);
            RawSystemResult::Undetermined { code, detail }
        }
        Ok(
            SystemPointOutcome::NonEmptyOverClosure { .. }
            | SystemPointOutcome::AffineZ(_)
            | SystemPointOutcome::FiniteField(_),
        ) => RawSystemResult::Undetermined {
            code: UndeterminedCode::NonlinearPointExistenceOutOfScope,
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
            let (code, detail, _) = map_silence_reason(&reason);
            RawSystemResult::Undetermined { code, detail }
        }
        Err(EvalError::Interrupted { signal, detail }) => {
            RawSystemResult::Interrupted { signal, detail }
        }
        Err(e) => RawSystemResult::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            detail: e.to_string(),
        },
    }
}
