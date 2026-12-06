//! 経路 2（`Z` SNF）・経路 3（`Q` 半空間 dispatch）・経路 4（多項式 / `Fp` / `Rabinowitsch`）。

use crate::shigure_bridge::{
    CompileCtx, build_limit_actions_from_code, eval_err_to_ir, finalize_interrupted,
    map_silence_reason, run_shigure_guarded, shigure_json_to_wire,
};
use crate::solve::SolveRequest;
use crate::solve_algebraic_finalize::{
    DomainDispatchCtx, EstablishedArgs, LowerUndetArgs, RefutedDiagArgs, SilenceArgs,
    affine_row_from_poly_q, expand_fp_polys, expand_q_polys, expand_z_polys, extract_affine_z,
    finalize_candidates_established, finalize_lower_undetermined, finalize_refuted_with_diagnosis,
    finalize_silence, handle_alg_error, lift_poly_z_to_q, snf_empty_witness_json,
    solve_q_halfspace,
};
use crate::solve_lower::{SolveLowerOutcome, lower_solve_problem};
use crate::solve_restore::{
    bigint_slice_to_param_map, fp_elems_to_param_map, is_unit_scalar, rat_slice_to_param_map,
    sample_affine_points_q, sample_affine_points_z,
};
use archsig_eval::EvalError;
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, EvidenceDoc, Finding, FindingKind, IrChange, IrError, IrResult, ResponseEnvelope,
    Severity, UndeterminedCode, WireJson,
};
use archsig_shigure::algebra::linear::{
    AffineSolutionQ, AffineSolutionZ, SystemPointOutcome, solve_affine_q, solve_affine_z,
    solve_fp_enumeration, solve_polynomial_system_q,
};
use archsig_shigure::algebra::poly::{Poly, VarOrder};
use archsig_shigure::algebra::scalar::Rat;
use archsig_shigure::algebra::{ExprBindings, rabinowitsch_solve};
use archsig_shigure::ir::change::PointDomain;
use archsig_shigure::ir::result::SilenceReason;
use archsig_shigure::ir::term::CoeffDomain;
use num_bigint::BigInt;
use std::collections::BTreeMap;

pub fn run_solve_algebraic(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    ch: &IrChange,
    canon: &str,
    cache_key: Option<&CommandCacheKey>,
    req: &SolveRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let inputs_doc = WireJson::obj([
        ("change", WireJson::Str(ch.qname.clone())),
        ("snapshot", WireJson::Str(snap_id.to_owned())),
    ]);

    let prob = match lower_solve_problem(
        ctx.ir,
        snap_id,
        ch,
        &req.targets,
        &req.bindings,
        ctx.control,
    )? {
        SolveLowerOutcome::Ready(p) => p,
        SolveLowerOutcome::Interrupted { signal, detail } => {
            return finalize_interrupted(
                ctx,
                "solve",
                canon,
                signal,
                detail,
                vec![BackendKind::ShigureSolve],
                inputs_doc,
            );
        }
        SolveLowerOutcome::Undetermined {
            code,
            detail,
            missing_slots,
            locations,
        } => {
            return finalize_lower_undetermined(LowerUndetArgs {
                ctx,
                snap_id,
                canon,
                cache_key,
                change_qname: &ch.qname,
                code,
                detail,
                missing_slots: &missing_slots,
                locations,
                inputs_doc,
            });
        }
    };

    let var_order = VarOrder::new(prob.search_vars.clone())
        .map_err(|e| IrError::invalid("var_order", e.to_string()))?;
    let bindings = ExprBindings::params_only(&var_order);
    let max_cands = req.max_candidates.unwrap_or(8).max(1);
    let dctx = DomainDispatchCtx {
        ctx,
        prob: &prob,
        var_order: &var_order,
        bindings: &bindings,
        max_cands,
        req,
        canon,
        cache_key,
        inputs_doc,
    };

    match prob.domain.clone() {
        CoeffDomain::Z => dispatch_z_domain(&dctx),
        CoeffDomain::Q => dispatch_q_domain(&dctx),
        CoeffDomain::Fp(modulus) => dispatch_fp_domain(&dctx, &modulus),
    }
}

fn dispatch_z_domain(dctx: &DomainDispatchCtx<'_>) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let ctx = dctx.ctx;
    let prob = dctx.prob;
    let (eqs_z, invs_z) = match expand_z_polys(ctx, prob, dctx.bindings) {
        Ok(p) => p,
        Err(EvalError::Interrupted { signal, detail }) => {
            return finalize_interrupted(
                ctx,
                "solve",
                dctx.canon,
                signal,
                detail,
                vec![BackendKind::Snf],
                dctx.inputs_doc.clone(),
            );
        }
        Err(EvalError::Undetermined { code, detail, .. }) => {
            let acts = build_limit_actions_from_code(ctx.ir, code, &detail);
            return finalize_silence(SilenceArgs {
                ctx,
                change_qname: &prob.change_qname,
                canon: dctx.canon,
                cache_key: dctx.cache_key,
                backends: vec![BackendKind::Snf],
                code,
                detail,
                acts,
                inputs_doc: dctx.inputs_doc.clone(),
            });
        }
        Err(e) => return Err(eval_err_to_ir(e)),
    };

    if !prob.inequalities_le_zero.is_empty() {
        return finalize_silence(SilenceArgs {
            ctx,
            change_qname: &prob.change_qname,
            canon: dctx.canon,
            cache_key: dctx.cache_key,
            backends: vec![BackendKind::Snf],
            code: UndeterminedCode::IntegerInequalityOutOfScope,
            detail: "integer inequality repair is out of Z SNF scope".to_owned(),
            acts: Vec::new(),
            inputs_doc: dctx.inputs_doc.clone(),
        });
    }

    let num_vars = dctx.var_order.len();
    if invs_z.is_empty() && eqs_z.iter().all(Poly::is_affine) {
        return solve_z_affine_snf(dctx, &eqs_z, num_vars);
    }

    let eqs_q: Vec<Poly<Rat>> = eqs_z.iter().map(lift_poly_z_to_q).collect();
    let invs_q: Vec<Poly<Rat>> = invs_z.iter().map(lift_poly_z_to_q).collect();

    if !invs_z.is_empty() && eqs_z.iter().all(Poly::is_affine) {
        let (mat, rhs) = extract_affine_z(&eqs_z, num_vars);
        let snf_res =
            match run_shigure_guarded(ctx.ir, ctx.control, || solve_affine_z(&mat, &rhs, num_vars))
            {
                Ok(Ok(r)) => r,
                Ok(Err(e)) => return handle_alg_error(dctx, BackendKind::ShigureSolve, e),
                Err(EvalError::Interrupted { signal, detail }) => {
                    return finalize_interrupted(
                        ctx,
                        "solve",
                        dctx.canon,
                        signal,
                        detail,
                        vec![BackendKind::Snf],
                        dctx.inputs_doc.clone(),
                    );
                }
                Err(e) => return Err(eval_err_to_ir(e)),
            };
        match snf_res {
            AffineSolutionZ::Inconsistent {
                row_certificate,
                divisor,
                rhs_value,
                verified,
            } => {
                let mut certs = BTreeMap::new();
                certs.insert(
                    "empty_witness".to_owned(),
                    snf_empty_witness_json(
                        &row_certificate,
                        divisor.as_ref(),
                        &rhs_value,
                        verified,
                    ),
                );
                return finalize_refuted_with_diagnosis(
                    dctx,
                    RefutedDiagArgs {
                        backends: vec![BackendKind::Snf],
                        eqs_q: &eqs_q,
                        z_affine: Some((mat, rhs)),
                        has_open_conditions: false,
                        has_ineq: false,
                        certs,
                        findings: Vec::new(),
                        summary: format!(
                            "{}: integer SNF system has no Z solution before invertibility check",
                            prob.change_qname
                        ),
                    },
                );
            }
            AffineSolutionZ::Consistent {
                particular,
                kernel_basis,
                ..
            } if kernel_basis.is_empty() => {
                let param_map = bigint_slice_to_param_map(dctx.var_order.vars(), &particular);
                let mut all_units = true;
                for inv_c in &prob.invertibles {
                    if let Ok(lit) = crate::solve_restore::eval_poly_expr_at(
                        &inv_c.poly,
                        &param_map,
                        &prob.domain,
                    ) && !is_unit_scalar(&lit, &CoeffDomain::Z)
                    {
                        all_units = false;
                        break;
                    }
                }
                if all_units {
                    return finalize_candidates_established(
                        dctx,
                        EstablishedArgs {
                            backends: vec![BackendKind::Snf, BackendKind::ShigureSolve],
                            param_sets: vec![param_map],
                            has_freedom: false,
                            certs: BTreeMap::new(),
                            findings: Vec::new(),
                            summary: format!(
                                "{}: unique Z unit solution verified",
                                prob.change_qname
                            ),
                        },
                    );
                }
                let mut certs = BTreeMap::new();
                certs.insert(
                    "empty_witness".to_owned(),
                    WireJson::obj([
                        (
                            "kind",
                            WireJson::Str("unique_z_non_unit_invertible".to_owned()),
                        ),
                        (
                            "candidate",
                            WireJson::Obj(
                                param_map
                                    .iter()
                                    .map(|(k, v)| (k.clone(), WireJson::Str(v.to_string())))
                                    .collect(),
                            ),
                        ),
                        ("verified", WireJson::Bool(true)),
                    ]),
                );
                return finalize_refuted_with_diagnosis(
                    dctx,
                    RefutedDiagArgs {
                        backends: vec![BackendKind::Snf, BackendKind::ShigureSolve],
                        eqs_q: &eqs_q,
                        z_affine: Some((mat, rhs)),
                        has_open_conditions: true,
                        has_ineq: false,
                        certs,
                        findings: Vec::new(),
                        summary: format!(
                            "{}: unique integer candidate violates Z unit (`+/-1`) invertibility",
                            prob.change_qname
                        ),
                    },
                );
            }
            AffineSolutionZ::Consistent { .. } => {}
        }
    }

    solve_nonlinear_q_or_z(dctx, &eqs_q, &invs_q, true)
}

fn solve_z_affine_snf(
    dctx: &DomainDispatchCtx<'_>,
    eqs_z: &[Poly<BigInt>],
    num_vars: usize,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let ctx = dctx.ctx;
    let prob = dctx.prob;
    let (mat, rhs) = extract_affine_z(eqs_z, num_vars);
    let snf_res =
        match run_shigure_guarded(ctx.ir, ctx.control, || solve_affine_z(&mat, &rhs, num_vars)) {
            Ok(Ok(r)) => r,
            Ok(Err(e)) => return handle_alg_error(dctx, BackendKind::Snf, e),
            Err(EvalError::Interrupted { signal, detail }) => {
                return finalize_interrupted(
                    ctx,
                    "solve",
                    dctx.canon,
                    signal,
                    detail,
                    vec![BackendKind::Snf],
                    dctx.inputs_doc.clone(),
                );
            }
            Err(e) => return Err(eval_err_to_ir(e)),
        };

    let mut extra_findings = Vec::new();
    let mut certs = BTreeMap::new();
    if dctx.req.rational_relax {
        let mat_q: Vec<Vec<Rat>> = mat
            .iter()
            .map(|r| r.iter().map(|v| Rat::from_int(v.clone())).collect())
            .collect();
        let rhs_q: Vec<Rat> = rhs.iter().map(|v| Rat::from_int(v.clone())).collect();
        let q_sol = match run_shigure_guarded(ctx.ir, ctx.control, || {
            solve_affine_q(&mat_q, &rhs_q, num_vars)
        }) {
            Ok(Ok(sol)) => sol,
            Ok(Err(e)) => return handle_alg_error(dctx, BackendKind::ShigureSolve, e),
            Err(EvalError::Interrupted { signal, detail }) => {
                return finalize_interrupted(
                    ctx,
                    "solve",
                    dctx.canon,
                    signal,
                    detail,
                    vec![BackendKind::Snf, BackendKind::ShigureSolve],
                    dctx.inputs_doc.clone(),
                );
            }
            Err(e) => return Err(eval_err_to_ir(e)),
        };
        match &q_sol {
            AffineSolutionQ::Consistent {
                particular,
                kernel_basis,
                verified,
            } => {
                let q_str = particular
                    .iter()
                    .zip(dctx.var_order.vars())
                    .map(|(v, n)| format!("{n}={v}"))
                    .collect::<Vec<_>>()
                    .join(", ");
                certs.insert(
                    "rational_relaxation".to_owned(),
                    WireJson::obj([
                        ("solvable_over_q", WireJson::Bool(true)),
                        ("particular", WireJson::Str(q_str.clone())),
                        ("kernel_dim", WireJson::Nat(kernel_basis.len() as u64)),
                        ("verified", WireJson::Bool(*verified)),
                    ]),
                );
                extra_findings.push(Finding {
                    id: "f_rat_relax".to_owned(),
                    kind: FindingKind::Realization,
                    severity: Severity::Info,
                    code: "rational_relaxation_comparison".to_owned(),
                    title: format!("有理緩和参考解（Z 判定とは厳密分離）: {q_str}"),
                    detail: certs["rational_relaxation"].clone(),
                    locations: Vec::new(),
                });
            }
            AffineSolutionQ::Inconsistent { verified, .. } => {
                certs.insert(
                    "rational_relaxation".to_owned(),
                    WireJson::obj([
                        ("solvable_over_q", WireJson::Bool(false)),
                        ("verified", WireJson::Bool(*verified)),
                    ]),
                );
            }
        }
    }

    match snf_res {
        AffineSolutionZ::Consistent {
            particular,
            kernel_basis,
            smith_diagonals,
            verified,
        } => {
            let points = sample_affine_points_z(&particular, &kernel_basis, dctx.max_cands);
            let param_sets: Vec<BTreeMap<String, _>> = points
                .iter()
                .map(|p| bigint_slice_to_param_map(dctx.var_order.vars(), p))
                .collect();
            let has_freedom = !kernel_basis.is_empty();
            certs.insert(
                "snf".to_owned(),
                WireJson::obj([
                    (
                        "smith_diagonals",
                        WireJson::Arr(
                            smith_diagonals
                                .iter()
                                .map(|d| WireJson::Str(d.to_string()))
                                .collect(),
                        ),
                    ),
                    ("kernel_dim", WireJson::Nat(kernel_basis.len() as u64)),
                    ("verified", WireJson::Bool(verified)),
                ]),
            );
            finalize_candidates_established(
                dctx,
                EstablishedArgs {
                    backends: vec![BackendKind::Snf],
                    param_sets,
                    has_freedom,
                    certs,
                    findings: extra_findings,
                    summary: format!(
                        "{}: Z SNF solver found exact integer repair (kernel_dim={})",
                        prob.change_qname,
                        kernel_basis.len()
                    ),
                },
            )
        }
        AffineSolutionZ::Inconsistent {
            row_certificate,
            divisor,
            rhs_value,
            verified,
        } => {
            certs.insert(
                "empty_witness".to_owned(),
                snf_empty_witness_json(&row_certificate, divisor.as_ref(), &rhs_value, verified),
            );
            let eqs_q: Vec<Poly<Rat>> = eqs_z.iter().map(lift_poly_z_to_q).collect();
            finalize_refuted_with_diagnosis(
                dctx,
                RefutedDiagArgs {
                    backends: vec![BackendKind::Snf],
                    eqs_q: &eqs_q,
                    z_affine: Some((mat, rhs)),
                    has_open_conditions: false,
                    has_ineq: false,
                    certs,
                    findings: extra_findings,
                    summary: format!(
                        "{}: no integer repair exists under Z SNF exact arithmetic",
                        prob.change_qname
                    ),
                },
            )
        }
    }
}

fn dispatch_q_domain(dctx: &DomainDispatchCtx<'_>) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let ctx = dctx.ctx;
    let prob = dctx.prob;
    let (eqs_q, ineqs_q, invs_q) = match expand_q_polys(ctx, prob, dctx.bindings) {
        Ok(p) => p,
        Err(EvalError::Interrupted { signal, detail }) => {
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
        Err(EvalError::Undetermined { code, detail, .. }) => {
            let acts = build_limit_actions_from_code(ctx.ir, code, &detail);
            return finalize_silence(SilenceArgs {
                ctx,
                change_qname: &prob.change_qname,
                canon: dctx.canon,
                cache_key: dctx.cache_key,
                backends: vec![BackendKind::ShigureSolve],
                code,
                detail,
                acts,
                inputs_doc: dctx.inputs_doc.clone(),
            });
        }
        Err(e) => return Err(eval_err_to_ir(e)),
    };

    if !ineqs_q.is_empty() {
        if !invs_q.is_empty()
            || !eqs_q.iter().all(Poly::is_affine)
            || !ineqs_q.iter().all(Poly::is_affine)
        {
            return finalize_silence(SilenceArgs {
                ctx,
                change_qname: &prob.change_qname,
                canon: dctx.canon,
                cache_key: dctx.cache_key,
                backends: vec![BackendKind::RationalHalfspace],
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: "nonlinear inequalities or invertible halfspace constraints are outside rational halfspace solver".to_owned(),
                acts: Vec::new(),
                inputs_doc: dctx.inputs_doc.clone(),
            });
        }
        return solve_q_halfspace(dctx, &eqs_q, &ineqs_q);
    }

    if invs_q.is_empty() && eqs_q.iter().all(Poly::is_affine) {
        let outcome = match run_shigure_guarded(ctx.ir, ctx.control, || {
            solve_polynomial_system_q(&eqs_q, &[], dctx.var_order, &PointDomain::RationalPoints)
        }) {
            Ok(o) => o,
            Err(EvalError::Interrupted { signal, detail }) => {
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
            Err(e) => return Err(eval_err_to_ir(e)),
        };
        return match outcome {
            SystemPointOutcome::AffineQ(AffineSolutionQ::Consistent {
                particular,
                kernel_basis,
                verified,
            }) => {
                let pts = sample_affine_points_q(&particular, &kernel_basis, &[], dctx.max_cands);
                let param_sets: Vec<_> = pts
                    .iter()
                    .map(|p| rat_slice_to_param_map(dctx.var_order.vars(), p))
                    .collect();
                let mut certs = BTreeMap::new();
                certs.insert(
                    "affine_q".to_owned(),
                    WireJson::obj([
                        ("kernel_dim", WireJson::Nat(kernel_basis.len() as u64)),
                        ("verified", WireJson::Bool(verified)),
                    ]),
                );
                finalize_candidates_established(
                    dctx,
                    EstablishedArgs {
                        backends: vec![BackendKind::ShigureSolve, BackendKind::Preservation],
                        param_sets,
                        has_freedom: !kernel_basis.is_empty(),
                        certs,
                        findings: Vec::new(),
                        summary: format!("{}: exact Q affine solution(s) found", prob.change_qname),
                    },
                )
            }
            SystemPointOutcome::AffineQ(AffineSolutionQ::Inconsistent {
                certificate,
                verified,
            }) => {
                let mut certs = BTreeMap::new();
                certs.insert(
                    "empty_witness".to_owned(),
                    WireJson::obj([
                        ("kind", WireJson::Str("rational_row_certificate".to_owned())),
                        (
                            "certificate",
                            WireJson::Arr(
                                certificate
                                    .iter()
                                    .map(|r| WireJson::Str(r.to_string()))
                                    .collect(),
                            ),
                        ),
                        ("verified", WireJson::Bool(verified)),
                    ]),
                );
                finalize_refuted_with_diagnosis(
                    dctx,
                    RefutedDiagArgs {
                        backends: vec![BackendKind::ShigureSolve, BackendKind::Preservation],
                        eqs_q: &eqs_q,
                        z_affine: None,
                        has_open_conditions: false,
                        has_ineq: false,
                        certs,
                        findings: Vec::new(),
                        summary: format!("{}: no rational solution exists", prob.change_qname),
                    },
                )
            }
            SystemPointOutcome::Undetermined(reason) => {
                let (code, detail, acts) = map_silence_reason(&reason);
                finalize_silence(SilenceArgs {
                    ctx,
                    change_qname: &prob.change_qname,
                    canon: dctx.canon,
                    cache_key: dctx.cache_key,
                    backends: vec![BackendKind::ShigureSolve],
                    code,
                    detail,
                    acts,
                    inputs_doc: dctx.inputs_doc.clone(),
                })
            }
            _ => finalize_silence(SilenceArgs {
                ctx,
                change_qname: &prob.change_qname,
                canon: dctx.canon,
                cache_key: dctx.cache_key,
                backends: vec![BackendKind::ShigureSolve],
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: "unexpected outcome from affine Q solver".to_owned(),
                acts: Vec::new(),
                inputs_doc: dctx.inputs_doc.clone(),
            }),
        };
    }

    solve_nonlinear_q_or_z(dctx, &eqs_q, &invs_q, false)
}

fn solve_nonlinear_q_or_z(
    dctx: &DomainDispatchCtx<'_>,
    eqs_q: &[Poly<Rat>],
    invs_q: &[Poly<Rat>],
    is_z_domain: bool,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let ctx = dctx.ctx;
    let prob = dctx.prob;
    let rab = match run_shigure_guarded(ctx.ir, ctx.control, || {
        rabinowitsch_solve(eqs_q, invs_q, dctx.var_order)
    }) {
        Ok(Ok(r)) => r,
        Ok(Err(e)) => return handle_alg_error(dctx, BackendKind::ShigureSolve, e),
        Err(EvalError::Interrupted { signal, detail }) => {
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
        Err(e) => return Err(eval_err_to_ir(e)),
    };

    if rab.is_empty_over_closure {
        let mut certs = BTreeMap::new();
        if let Some(ew) = &rab.empty_witness {
            certs.insert(
                "empty_witness".to_owned(),
                shigure_json_to_wire(&ew.to_json()),
            );
        }
        return finalize_refuted_with_diagnosis(
            dctx,
            RefutedDiagArgs {
                backends: vec![BackendKind::ShigureSolve, BackendKind::Preservation],
                eqs_q,
                z_affine: None,
                has_open_conditions: !invs_q.is_empty(),
                has_ineq: false,
                certs,
                findings: Vec::new(),
                summary: format!(
                    "{}: system has empty Nullstellensatz locus (1 in ideal)",
                    prob.change_qname
                ),
            },
        );
    }

    let num_vars = dctx.var_order.len();
    if !is_z_domain && rab.parameter_equations.iter().all(Poly::is_affine) {
        let mat_rhs: Vec<(Vec<Rat>, Rat)> = rab
            .parameter_equations
            .iter()
            .map(|p| affine_row_from_poly_q(p, num_vars))
            .collect();
        let mat: Vec<Vec<Rat>> = mat_rhs.iter().map(|(r, _)| r.clone()).collect();
        let rhs: Vec<Rat> = mat_rhs.iter().map(|(_, b)| b.clone()).collect();
        let q_sol =
            match run_shigure_guarded(ctx.ir, ctx.control, || solve_affine_q(&mat, &rhs, num_vars))
            {
                Ok(Ok(sol)) => sol,
                Ok(Err(e)) => return handle_alg_error(dctx, BackendKind::ShigureSolve, e),
                Err(EvalError::Interrupted { signal, detail }) => {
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
                Err(e) => return Err(eval_err_to_ir(e)),
            };
        if let AffineSolutionQ::Consistent {
            particular,
            kernel_basis,
            ..
        } = q_sol
        {
            let pts = sample_affine_points_q(&particular, &kernel_basis, invs_q, dctx.max_cands);
            if !pts.is_empty() {
                let param_sets: Vec<_> = pts
                    .iter()
                    .map(|p| rat_slice_to_param_map(dctx.var_order.vars(), p))
                    .collect();
                return finalize_candidates_established(
                    dctx,
                    EstablishedArgs {
                        backends: vec![BackendKind::ShigureSolve, BackendKind::Preservation],
                        param_sets,
                        has_freedom: !kernel_basis.is_empty(),
                        certs: BTreeMap::new(),
                        findings: Vec::new(),
                        summary: format!(
                            "{}: Gröbner reduction produced constructive Q solution(s)",
                            prob.change_qname
                        ),
                    },
                );
            }
        }
    }

    let pd = if is_z_domain {
        PointDomain::IntegerPoints
    } else {
        PointDomain::RationalPoints
    };
    let reason = SilenceReason::NonLinearRationalOrIntegerExistence {
        point_domain: pd,
        detail: "ideal is nonempty over algebraic closure, but Q/Z point existence for nonlinear system is out of scope (N-8)"
            .to_owned(),
    };
    let (code, detail, acts) = map_silence_reason(&reason);
    finalize_silence(SilenceArgs {
        ctx,
        change_qname: &prob.change_qname,
        canon: dctx.canon,
        cache_key: dctx.cache_key,
        backends: vec![BackendKind::ShigureSolve, BackendKind::Preservation],
        code,
        detail,
        acts,
        inputs_doc: dctx.inputs_doc.clone(),
    })
}

fn dispatch_fp_domain(
    dctx: &DomainDispatchCtx<'_>,
    modulus: &num_bigint::BigUint,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let ctx = dctx.ctx;
    let prob = dctx.prob;
    let (eqs_fp, invs_fp) = match expand_fp_polys(ctx, prob, dctx.bindings, modulus) {
        Ok(p) => p,
        Err(EvalError::Interrupted { signal, detail }) => {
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
        Err(EvalError::Undetermined { code, detail, .. }) => {
            let acts = build_limit_actions_from_code(ctx.ir, code, &detail);
            return finalize_silence(SilenceArgs {
                ctx,
                change_qname: &prob.change_qname,
                canon: dctx.canon,
                cache_key: dctx.cache_key,
                backends: vec![BackendKind::ShigureSolve],
                code,
                detail,
                acts,
                inputs_doc: dctx.inputs_doc.clone(),
            });
        }
        Err(e) => return Err(eval_err_to_ir(e)),
    };

    let fp_res = match run_shigure_guarded(ctx.ir, ctx.control, || {
        solve_fp_enumeration(
            &eqs_fp,
            &invs_fp,
            dctx.var_order.len(),
            modulus,
            ctx.ir.limits.max_fp_points,
        )
    }) {
        Ok(Ok(r)) => r,
        Ok(Err(reason)) => {
            let (code, detail, acts) = map_silence_reason(&reason);
            return finalize_silence(SilenceArgs {
                ctx,
                change_qname: &prob.change_qname,
                canon: dctx.canon,
                cache_key: dctx.cache_key,
                backends: vec![BackendKind::ShigureSolve],
                code,
                detail,
                acts,
                inputs_doc: dctx.inputs_doc.clone(),
            });
        }
        Err(EvalError::Interrupted { signal, detail }) => {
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
        Err(e) => return Err(eval_err_to_ir(e)),
    };

    if fp_res.solutions.is_empty() {
        let mut certs = BTreeMap::new();
        certs.insert(
            "empty_witness".to_owned(),
            WireJson::obj([
                (
                    "kind",
                    WireJson::Str("exhaustive_fp_enumeration".to_owned()),
                ),
                ("modulus", WireJson::Str(modulus.to_string())),
                (
                    "domain_size",
                    WireJson::Nat(fp_res.total_domain_size as u64),
                ),
                ("verified", WireJson::Bool(true)),
            ]),
        );
        return finalize_refuted_with_diagnosis(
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
                    "{}: exhaustive Fp({modulus}) enumeration found 0 solutions",
                    prob.change_qname
                ),
            },
        );
    }

    let param_sets: Vec<_> = fp_res
        .solutions
        .iter()
        .take(dctx.max_cands)
        .map(|vals| fp_elems_to_param_map(dctx.var_order.vars(), vals))
        .collect();
    finalize_candidates_established(
        dctx,
        EstablishedArgs {
            backends: vec![BackendKind::ShigureSolve],
            param_sets,
            has_freedom: fp_res.solutions.len() > 1,
            certs: BTreeMap::new(),
            findings: Vec::new(),
            summary: format!(
                "{}: Fp({modulus}) enumeration found {} solution(s)",
                prob.change_qname,
                fp_res.solutions.len()
            ),
        },
    )
}
