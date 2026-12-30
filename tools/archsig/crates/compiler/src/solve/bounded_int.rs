//! 有界整数・差分不等式ソルバの `solve` IR ディスパッチ・再評価・終端化（Issue `#6249` A 案 / PRD C1）。
//!
//! 純粋な Bellman–Ford 閉包・区間伝播・有限列挙は `solve::bounded_int_solver` に分離されている。

use crate::shigure_bridge::{
    ComputeOutcomeArgs, finalize_compute_outcome, finalize_interrupted, run_shigure_guarded,
};
use crate::solve::algebraic_finalize::{
    DomainDispatchCtx, RefutedDiagArgs, SilenceArgs, finalize_refuted_with_diagnosis,
    finalize_silence, handle_alg_error, lift_poly_z_to_q,
};
pub(crate) use crate::solve::bounded_int_solver::{
    BoundedIntSolveOutcome, solve_bounded_int_system,
};
use crate::solve::restore::{
    bigint_slice_to_param_map, restore_and_reeval_candidate, sort_and_reindex_candidates,
};
use archsig_common::control::Checkpoint;
use archsig_eval::EvalError;
use archsig_ir::{
    ApplicabilityCheck, BackendKind, EvidenceDoc, Finding, HumanGate, IrResult, NextAction,
    ProofScopeKind, ResponseEnvelope, UndeterminedCode, Verdict, WireJson,
};
use archsig_shigure::algebra::poly::Poly;
use archsig_shigure::algebra::scalar::Rat;
use num_bigint::BigInt;
use std::collections::BTreeMap;

/// `solve` の `Z` 不等式ディスパッチ入口。
/// 全候補を通常 Evaluator で全件再検査し、`CandidateSpace` と `SolutionSet` を厳密分離して返す。
pub(crate) fn run_solve_bounded_int(
    dctx: &DomainDispatchCtx<'_>,
    eqs_z: &[Poly<BigInt>],
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let ctx = dctx.ctx;
    let prob = dctx.prob;
    let ineqs_z: Vec<(Poly<BigInt>, bool, String)> =
        match run_shigure_guarded(ctx.ir, ctx.control, || {
            prob.inequalities_le_zero
                .iter()
                .map(|c| {
                    Poly::from_expr_z(&c.poly, dctx.bindings)
                        .map(|p| (p, c.strict, c.label.clone()))
                })
                .collect::<Result<Vec<_>, _>>()
        }) {
            Ok(Ok(v)) => v,
            Ok(Err(e)) => return handle_alg_error(dctx, BackendKind::Snf, e),
            Err(e) => {
                return crate::solve::ariadne_finalize::handle_diag_eval_error(
                    dctx,
                    vec![BackendKind::Snf],
                    e,
                );
            }
        };

    let outcome = match run_shigure_guarded(ctx.ir, ctx.control, || {
        solve_bounded_int_system(eqs_z, &ineqs_z, dctx.var_order, &ctx.ir.limits, ctx.control)
    }) {
        Ok(Ok(o)) => o,
        Ok(Err(e)) => return handle_alg_error(dctx, BackendKind::Snf, e),
        Err(e) => {
            return crate::solve::ariadne_finalize::handle_diag_eval_error(
                dctx,
                vec![BackendKind::Snf],
                e,
            );
        }
    };

    match outcome {
        BoundedIntSolveOutcome::Interrupted { signal, detail } => finalize_interrupted(
            ctx,
            "solve",
            dctx.canon,
            signal,
            detail,
            vec![BackendKind::Snf],
            dctx.inputs_doc.clone(),
        ),
        BoundedIntSolveOutcome::OutOfScope { detail } => finalize_silence(SilenceArgs {
            ctx,
            change_qname: &prob.change_qname,
            canon: dctx.canon,
            cache_key: dctx.cache_key,
            backends: vec![BackendKind::Snf],
            code: UndeterminedCode::IntegerInequalityOutOfScope,
            limit_info: None,
            detail,
            acts: Vec::new(),
            inputs_doc: dctx.inputs_doc.clone(),
        }),
        BoundedIntSolveOutcome::LimitExceeded { limit_info, detail } => {
            finalize_silence(SilenceArgs {
                ctx,
                change_qname: &prob.change_qname,
                canon: dctx.canon,
                cache_key: dctx.cache_key,
                backends: vec![BackendKind::Snf],
                code: UndeterminedCode::ResourceLimitExceeded,
                limit_info: Some(limit_info),
                detail,
                acts: Vec::new(),
                inputs_doc: dctx.inputs_doc.clone(),
            })
        }
        BoundedIntSolveOutcome::Infeasible { reason, witness } => {
            let mut certs = BTreeMap::new();
            certs.insert("empty_witness".to_owned(), witness.clone());
            certs.insert(
                "bounded_int_difference".to_owned(),
                WireJson::obj([
                    (
                        "candidate_space",
                        WireJson::Str(format!("Z^{}", dctx.var_order.len())),
                    ),
                    ("solution_set_cardinality", WireJson::Nat(0)),
                    ("unique_solution", WireJson::Bool(false)),
                    ("infeasible_witness", witness),
                ]),
            );
            let eqs_q: Vec<Poly<Rat>> = eqs_z.iter().map(lift_poly_z_to_q).collect();
            let detail_msg = format!(
                "{}: no integer solution satisfies bounded difference/affine constraints ({reason})",
                prob.change_qname
            );
            let finding = archsig_ir::Finding {
                id: "solve.bounded_int.infeasible".to_owned(),
                kind: archsig_ir::FindingKind::Obstruction,
                severity: archsig_ir::Severity::Blocking,
                code: archsig_ir::FindingCode::Domain(
                    archsig_ir::DomainFindingCode::FiniteRepairUnsatisfiable,
                ),
                title: detail_msg.clone(),
                detail: WireJson::obj([
                    ("detail", WireJson::Str(detail_msg.clone())),
                    ("change", WireJson::Str(prob.change_qname.clone())),
                    ("reason", WireJson::Str(reason)),
                ]),
                locations: Vec::new(),
            };
            finalize_refuted_with_diagnosis(
                dctx,
                RefutedDiagArgs {
                    backends: vec![BackendKind::Snf],
                    eqs_q: &eqs_q,
                    z_affine: None,
                    has_open_conditions: false,
                    has_ineq: true,
                    certs,
                    findings: vec![finding],
                    summary: detail_msg,
                },
            )
        }
        BoundedIntSolveOutcome::Solutions {
            solutions,
            derived_bounds,
            box_cardinality,
        } => {
            let mut verified = Vec::with_capacity(solutions.len());
            for (idx, pt) in solutions.iter().enumerate() {
                if let Err(sig) = ctx.control.checkpoint(Checkpoint::FiniteIteration) {
                    return finalize_interrupted(
                        ctx,
                        "solve",
                        dctx.canon,
                        sig,
                        "bounded integer candidate verification cancelled".to_owned(),
                        vec![BackendKind::Snf],
                        dctx.inputs_doc.clone(),
                    );
                }
                let pmap = bigint_slice_to_param_map(dctx.var_order.vars(), pt);
                let cand = match restore_and_reeval_candidate(ctx, prob, idx, &pmap) {
                    Ok(c) => c,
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
                        return crate::solve::algebraic_finalize::finalize_eval_undetermined(
                            dctx,
                            vec![BackendKind::Snf],
                            crate::solve::algebraic_finalize::EvalUndetArgs {
                                code,
                                limit_info,
                                detail,
                                missing_slots: &missing_slots,
                                guarded_operations,
                            },
                        );
                    }
                    Err(e) => return Err(crate::shigure_bridge::eval_err_to_ir(e)),
                };
                if cand.reeval_ok {
                    verified.push(cand);
                }
            }

            let bounds_json = WireJson::obj(dctx.var_order.vars().iter().zip(&derived_bounds).map(
                |(v, (l, u))| {
                    (
                        v.as_str(),
                        WireJson::obj([
                            ("min", WireJson::Str(l.to_string())),
                            ("max", WireJson::Str(u.to_string())),
                        ]),
                    )
                },
            ));

            if verified.is_empty() {
                let mut certs = BTreeMap::new();
                let witness = WireJson::obj([
                    ("kind", WireJson::Str("bounded_int_reeval_empty".to_owned())),
                    (
                        "enumerated_algebraic_points",
                        WireJson::Nat(solutions.len() as u64),
                    ),
                    ("solution_set_cardinality", WireJson::Nat(0)),
                ]);
                certs.insert("empty_witness".to_owned(), witness);
                certs.insert(
                    "bounded_int_difference".to_owned(),
                    WireJson::obj([
                        (
                            "candidate_space",
                            WireJson::Str(format!("Z^{}", dctx.var_order.len())),
                        ),
                        ("derived_bounds", bounds_json),
                        (
                            "box_cardinality",
                            WireJson::Str(box_cardinality.to_string()),
                        ),
                        ("solution_set_cardinality", WireJson::Nat(0)),
                        ("unique_solution", WireJson::Bool(false)),
                        ("all_solutions_verified", WireJson::Bool(true)),
                    ]),
                );
                let eqs_q: Vec<Poly<Rat>> = eqs_z.iter().map(lift_poly_z_to_q).collect();
                let detail_msg = format!(
                    "{}: bounded integer search enumerated {} point(s), 0 passed exact model reevaluation",
                    prob.change_qname,
                    solutions.len()
                );
                let finding = archsig_ir::Finding {
                    id: "solve.bounded_int.reeval_refuted".to_owned(),
                    kind: archsig_ir::FindingKind::Obstruction,
                    severity: archsig_ir::Severity::Blocking,
                    code: archsig_ir::FindingCode::Domain(
                        archsig_ir::DomainFindingCode::FiniteRepairUnsatisfiable,
                    ),
                    title: detail_msg.clone(),
                    detail: WireJson::obj([
                        ("detail", WireJson::Str(detail_msg.clone())),
                        ("change", WireJson::Str(prob.change_qname.clone())),
                        ("enumerated_points", WireJson::Nat(solutions.len() as u64)),
                    ]),
                    locations: Vec::new(),
                };
                return finalize_refuted_with_diagnosis(
                    dctx,
                    RefutedDiagArgs {
                        backends: vec![BackendKind::Snf],
                        eqs_q: &eqs_q,
                        z_affine: None,
                        has_open_conditions: false,
                        has_ineq: true,
                        certs,
                        findings: vec![finding],
                        summary: detail_msg,
                    },
                );
            }

            sort_and_reindex_candidates(&mut verified);
            let total_verified = verified.len();
            let unique_solution = total_verified == 1;
            let has_freedom = total_verified > 1;
            let truncated = total_verified > dctx.max_cands;
            let candidates: Vec<_> = verified
                .into_iter()
                .take(dctx.max_cands)
                .map(|r| r.entry)
                .collect();

            let mut certs = BTreeMap::new();
            certs.insert(
                "bounded_int_difference".to_owned(),
                WireJson::obj([
                    (
                        "candidate_space",
                        WireJson::Str(format!("Z^{}", dctx.var_order.len())),
                    ),
                    ("derived_bounds", bounds_json),
                    (
                        "box_cardinality",
                        WireJson::Str(box_cardinality.to_string()),
                    ),
                    (
                        "solution_set_cardinality",
                        WireJson::Nat(total_verified as u64),
                    ),
                    ("unique_solution", WireJson::Bool(unique_solution)),
                    (
                        "displayed_candidates",
                        WireJson::Nat(candidates.len() as u64),
                    ),
                    ("truncated_display", WireJson::Bool(truncated)),
                    ("all_solutions_verified", WireJson::Bool(true)),
                ]),
            );

            let mut backends = vec![BackendKind::Snf];
            let mut findings: Vec<Finding> = Vec::new();
            if dctx.req.is_diagnose()
                && let Err(eval_err) =
                    crate::solve::ariadne_finalize::append_solve_structural_diagnostics(
                        ctx,
                        prob,
                        false,
                        &mut backends,
                        &mut findings,
                        &mut certs,
                    )
            {
                return crate::solve::ariadne_finalize::handle_diag_eval_error(
                    dctx, backends, eval_err,
                );
            }

            let next_actions = if has_freedom {
                vec![NextAction::AskHuman {
                    gate: HumanGate::ChooseAmongSolutions,
                    options: (0..candidates.len()).map(|i| format!("#{i}")).collect(),
                    reason: format!(
                        "{total_verified} valid bounded integer solution(s) exist; choose one to verify or apply"
                    ),
                }]
            } else {
                Vec::new()
            };

            let summary = if unique_solution {
                format!(
                    "{}: bounded integer difference solver found unique exact integer solution (1/1 verified)",
                    prob.change_qname
                )
            } else {
                format!(
                    "{}: bounded integer difference solver found {total_verified} exact integer solution(s) (showing {})",
                    prob.change_qname,
                    candidates.len()
                )
            };

            finalize_compute_outcome(
                ctx,
                dctx.cache_key,
                ComputeOutcomeArgs {
                    command: "solve",
                    canonical_args: dctx.canon,
                    verdict: Verdict::Established,
                    interrupt_kind: None,
                    summary,
                    findings,
                    candidates,
                    missing_slots: Vec::new(),
                    next_actions,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    backends_used: backends,
                    applicability_satisfied: true,
                    bounded: false,
                    vacuously_true_empty_fiber: false,
                    reevaluation_verified: true,
                    caveat: "exact bounded integer difference/affine solver with exhaustive independent model reevaluation"
                        .to_owned(),
                    applicability_checks: vec![ApplicabilityCheck {
                        name: "bounded_int_exhaustive_reeval".to_owned(),
                        passed: true,
                        detail: format!(
                            "verified all {total_verified} solution(s) in finite Z^{} box",
                            dctx.var_order.len()
                        ),
                    }],
                    certificates: certs,
                    reevaluation_doc: WireJson::obj([
                        ("checked", WireJson::Bool(true)),
                        ("verified_solutions", WireJson::Nat(total_verified as u64)),
                    ]),
                    inputs_doc: dctx.inputs_doc.clone(),
                },
            )
        }
    }
}
