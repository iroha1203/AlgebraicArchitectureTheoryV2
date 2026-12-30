//! 経路 2（`Z` SNF）・経路 3（`Q` 半空間 dispatch）・経路 4（多項式 / `Fp` / `Rabinowitsch`）。

use crate::shigure_bridge::{
    CompileCtx, eval_err_to_ir, finalize_interrupted, run_shigure_guarded,
};
use crate::solve::SolveRequest;
use crate::solve::algebraic_advanced::{
    CascadeFinalizeCtx, dispatch_fp_algebraic, extract_baseline_hint_q, extract_baseline_hint_z,
    finalize_system_cascade_outcome,
};
use crate::solve::algebraic_finalize::{
    DomainDispatchCtx, EstablishedArgs, EvalUndetArgs, LowerUndetArgs, RefutedDiagArgs,
    SilenceArgs, expand_q_polys, expand_z_polys, finalize_candidates_established,
    finalize_eval_undetermined, finalize_lower_undetermined, finalize_refuted_with_diagnosis,
    finalize_silence, handle_alg_error, lift_poly_z_to_q, snf_empty_witness_json,
    solve_q_halfspace,
};
use crate::solve::coalgebra_solve::solve_mixed_coalgebra;
use crate::solve::lower::SolveLowerOutcome;
use crate::solve::restore::{bigint_slice_to_param_map, sample_affine_points_z};
use archsig_eval::EvalError;
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, EvidenceDoc, Finding, FindingCode, FindingKind, IrChange, IrError, IrResult,
    ResponseEnvelope, Severity, UndeterminedCode, WireJson,
};
use archsig_shigure::algebra::ExprBindings;
use archsig_shigure::algebra::linear::{
    AffineSolutionQ, AffineSolutionZ, solve_affine_q, solve_affine_z,
};
use archsig_shigure::algebra::poly::{Poly, VarOrder, try_affine_rows};
use archsig_shigure::algebra::scalar::Rat;
use archsig_shigure::algebra::system_solve::{
    SystemCascadeOptions, solve_q_system_cascade, solve_z_system_cascade,
};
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

    let prob = match crate::solve::lower::lower_solve_problem_in_module_with_freeze(
        ctx.ir,
        &crate::solve::lower::SolveLowerRequest {
            snap_id,
            ch,
            targets: &req.targets,
            law_module: req.law_module.as_deref(),
            explicit_bindings: &req.bindings,
            freeze_slots: &req.freeze_slots,
            control: ctx.control,
        },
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
            limit_info,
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
                limit_info,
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
    let max_cands = req.max_candidates().unwrap_or(8);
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

    if !prob.discrete_params.is_empty() {
        return solve_mixed_coalgebra(&dctx);
    }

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
        Err(EvalError::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
            guarded_operations,
        }) => {
            return finalize_eval_undetermined(
                dctx,
                vec![BackendKind::Snf],
                EvalUndetArgs {
                    code,
                    limit_info,
                    detail,
                    missing_slots: &missing_slots,
                    guarded_operations,
                },
            );
        }
        Err(e) => return Err(eval_err_to_ir(e)),
    };

    if !prob.inequalities_le_zero.is_empty() {
        if !invs_z.is_empty() {
            return finalize_silence(SilenceArgs {
                ctx,
                change_qname: &prob.change_qname,
                canon: dctx.canon,
                cache_key: dctx.cache_key,
                backends: vec![BackendKind::Snf],
                code: UndeterminedCode::IntegerInequalityOutOfScope,
                limit_info: None,
                detail: "integer inequalities combined with invertible constraints are outside bounded integer solver scope"
                    .to_owned(),
                acts: Vec::new(),
                inputs_doc: dctx.inputs_doc.clone(),
            });
        }
        return crate::solve::bounded_int::run_solve_bounded_int(dctx, &eqs_z);
    }

    let num_vars = dctx.var_order.len();
    if invs_z.is_empty() && eqs_z.iter().all(Poly::is_affine) {
        return solve_z_affine_snf(dctx, &eqs_z, num_vars);
    }

    let eqs_q: Vec<Poly<Rat>> = eqs_z.iter().map(lift_poly_z_to_q).collect();
    let z_affine = if eqs_z.iter().all(Poly::is_affine) {
        try_affine_rows(&eqs_z, num_vars)
    } else {
        None
    };
    let hint_z = extract_baseline_hint_z(prob, dctx.var_order);
    let limits = ctx.ir.limits.clone();
    let opts = SystemCascadeOptions {
        max_candidates: dctx.max_cands,
        max_enum_points: limits.max_enum_points,
        max_fp_points: limits.max_fp_points,
        baseline_hint_z: hint_z.as_deref(),
        check_unique_z_invertibles: true,
        ..SystemCascadeOptions::default()
    };
    let outcome = match run_shigure_guarded(ctx.ir, ctx.control, || {
        solve_z_system_cascade(&eqs_z, &invs_z, dctx.var_order, &opts, &limits)
    }) {
        Ok(Ok(o)) => o,
        Ok(Err(e)) => return handle_alg_error(dctx, BackendKind::ShigureSolve, e),
        Err(e) => {
            return crate::solve::ariadne_finalize::handle_diag_eval_error(
                dctx,
                vec![BackendKind::ShigureSolve],
                e,
            );
        }
    };
    finalize_system_cascade_outcome(
        dctx,
        outcome,
        CascadeFinalizeCtx {
            eqs_q: &eqs_q,
            eqs_fp: None,
            z_affine,
            has_open_conditions: !invs_z.is_empty(),
            modulus: None,
        },
    )
}

fn solve_z_affine_snf(
    dctx: &DomainDispatchCtx<'_>,
    eqs_z: &[Poly<BigInt>],
    num_vars: usize,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let ctx = dctx.ctx;
    let prob = dctx.prob;
    let Some((mat, rhs)) = try_affine_rows(eqs_z, num_vars) else {
        return finalize_silence(SilenceArgs {
            ctx,
            change_qname: &prob.change_qname,
            canon: dctx.canon,
            cache_key: dctx.cache_key,
            backends: vec![BackendKind::Snf],
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            limit_info: None,
            detail: "non-affine polynomial rejected by Z SNF solver".to_owned(),
            acts: Vec::new(),
            inputs_doc: dctx.inputs_doc.clone(),
        });
    };
    let snf_res =
        match run_shigure_guarded(ctx.ir, ctx.control, || solve_affine_z(&mat, &rhs, num_vars)) {
            Ok(Ok(r)) => r,
            Ok(Err(e)) => return handle_alg_error(dctx, BackendKind::Snf, e),
            Err(e) => {
                return crate::solve::ariadne_finalize::handle_diag_eval_error(
                    dctx,
                    vec![BackendKind::Snf],
                    e,
                );
            }
        };

    let mut extra_findings = Vec::new();
    let mut certs = BTreeMap::new();
    if matches!(
        dctx.req.mode,
        crate::solve::SolveMode::Standard {
            rational_relax: true,
            ..
        }
    ) {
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
            Err(e) => {
                return crate::solve::ariadne_finalize::handle_diag_eval_error(
                    dctx,
                    vec![BackendKind::Snf, BackendKind::ShigureSolve],
                    e,
                );
            }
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
                let mut relax_entries = vec![
                    ("solvable_over_q", WireJson::Bool(true)),
                    ("particular", WireJson::Str(q_str.clone())),
                    ("kernel_dim", WireJson::Nat(kernel_basis.len() as u64)),
                    ("verified", WireJson::Bool(*verified)),
                ];
                let mut prime_note = String::new();
                if let AffineSolutionZ::Inconsistent {
                    divisor: Some(div),
                    rhs_value,
                    ..
                } = &snf_res
                    && let Some((p_min, p_pow)) =
                        crate::solve::syzygy_diag::minimal_prime_obstruction_modulus(div, rhs_value)
                {
                    let p_json = p_min
                        .to_string()
                        .parse::<u64>()
                        .map_or_else(|_| WireJson::Str(p_min.to_string()), WireJson::Nat);
                    let pp_json = p_pow
                        .to_string()
                        .parse::<u64>()
                        .map_or_else(|_| WireJson::Str(p_pow.to_string()), WireJson::Nat);
                    relax_entries.push(("minimal_prime_modulus", p_json));
                    relax_entries.push(("minimal_prime_power_modulus", pp_json));
                    relax_entries.push((
                        "minimal_invariant_factor",
                        WireJson::Str(num_traits::Signed::abs(div).to_string()),
                    ));
                    prime_note = format!("（整数障害の最小素数法: p={p_min}）");
                }
                certs.insert(
                    "rational_relaxation".to_owned(),
                    WireJson::obj(relax_entries),
                );
                extra_findings.push(Finding {
                    id: "f_rat_relax".to_owned(),
                    kind: FindingKind::Realization,
                    severity: Severity::Info,
                    code: FindingCode::Domain(
                        archsig_ir::DomainFindingCode::RationalRelaxationComparison,
                    ),
                    title: format!("有理緩和参考解（Z 判定とは厳密分離）: {q_str}{prime_note}"),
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
        Err(EvalError::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
            guarded_operations,
        }) => {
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
                limit_info: None,
                detail: "nonlinear inequalities or invertible halfspace constraints are outside rational halfspace solver".to_owned(),
                acts: Vec::new(),
                inputs_doc: dctx.inputs_doc.clone(),
            });
        }
        return solve_q_halfspace(dctx, &eqs_q, &ineqs_q);
    }

    if invs_q.is_empty()
        && eqs_q.iter().all(Poly::is_affine)
        && let Some((env, ev, _)) = crate::solve::ariadne_solve::try_ariadne_solve(
            dctx,
            &eqs_q,
            &Rat::zero(),
            false,
            &eqs_q,
        )?
    {
        return Ok((env, ev));
    }

    let hint_q = extract_baseline_hint_q(prob, dctx.var_order);
    let limits = ctx.ir.limits.clone();
    let opts = SystemCascadeOptions {
        max_candidates: dctx.max_cands,
        max_enum_points: limits.max_enum_points,
        max_fp_points: limits.max_fp_points,
        baseline_hint_q: hint_q.as_deref(),
        allow_q_affine_with_invs: true,
        ..SystemCascadeOptions::default()
    };
    let outcome = match run_shigure_guarded(ctx.ir, ctx.control, || {
        solve_q_system_cascade(&eqs_q, &invs_q, dctx.var_order, &opts, &limits)
    }) {
        Ok(Ok(o)) => o,
        Ok(Err(e)) => return handle_alg_error(dctx, BackendKind::ShigureSolve, e),
        Err(e) => {
            return crate::solve::ariadne_finalize::handle_diag_eval_error(
                dctx,
                vec![BackendKind::ShigureSolve],
                e,
            );
        }
    };
    finalize_system_cascade_outcome(
        dctx,
        outcome,
        CascadeFinalizeCtx {
            eqs_q: &eqs_q,
            eqs_fp: None,
            z_affine: None,
            has_open_conditions: !invs_q.is_empty(),
            modulus: None,
        },
    )
}

fn dispatch_fp_domain(
    dctx: &DomainDispatchCtx<'_>,
    modulus: &num_bigint::BigUint,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    dispatch_fp_algebraic(dctx, modulus)
}
