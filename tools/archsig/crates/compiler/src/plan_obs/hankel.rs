//! Stage B-4 `plan-obs --from-trace`: ブラックボックス線形最小実現・Hankel 復元・同型比較（Finding 3 対応）。

use crate::plan_obs::PlanObsRequest;
use crate::plan_obs::hankel_law::{
    CompareTargetArgs, CompareTargetErr, eval_body_path, ir_value_to_scalar_vec,
    synthesis_to_body_spec, synthesize_compare_target,
};
use crate::poly_lower::{int_to_scalar, provenance_to_source_ref};
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, UndeterminedOutcomeArgs, eval_err_to_ir,
    finalize_compute_outcome, finalize_guarded_undetermined_outcome, finalize_interrupted,
    finalize_undetermined_outcome, handle_eval_err_or_undet, map_shigure_verdict,
    run_shigure_guarded, run_shigure_validated, shigure_checks_to_ir,
};
use archsig_ir::model::{IrTrace, IrValue};
use archsig_ir::provenance::provenance_to_location;
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, Finding, FindingCode, FindingKind, HumanGate,
    IrError, IrResult, NextAction, ProofScopeKind, ResponseEnvelope, Severity, UndeterminedCode,
    UnifiedIr, Verdict, WireJson,
};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::hankel::{
    HankelCompareSpec, HankelOpSpec, HankelSortSpec, HankelTableEntrySpec, HankelTaskSpec,
    validate_hankel_task,
};
use archsig_shigure::ir::provenance::{MathClause, Provenance};
use archsig_shigure::ir::term::{CoeffDomain, ScalarLit};
use archsig_shigure::solve_hankel_realization_task;
use num_bigint::{BigInt, BigUint};
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) fn run_plan_obs_hankel(
    ctx: &CompileCtx<'_>,
    req: &PlanObsRequest,
    cache_key: &CommandCacheKey,
    canonical_args: &str,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let trace_id = req.trace.as_deref().ok_or_else(|| {
        IrError::usage(
            "missing_trace",
            "`plan-obs --from-trace` requires a trace ID",
        )
    })?;
    let trace = ctx
        .ir
        .operation_system
        .traces
        .get(trace_id)
        .ok_or_else(|| IrError::usage("unknown_trace", format!("trace `{trace_id}` not found")))?;

    let mut input_pairs = vec![
        ("trace", WireJson::Str(trace_id.to_owned())),
        ("check_minimality", WireJson::Bool(req.check_minimality)),
        (
            "compare",
            req.compare
                .as_ref()
                .map_or(WireJson::Null, |c| WireJson::Str(c.clone())),
        ),
    ];
    if !req.predict_words.is_empty() {
        input_pairs.push((
            "predict_words",
            WireJson::Arr(
                req.predict_words
                    .iter()
                    .cloned()
                    .map(WireJson::Str)
                    .collect(),
            ),
        ));
    }
    let inputs_doc = WireJson::obj(input_pairs);

    let trace_locs: Vec<_> = provenance_to_location(&trace.provenance)
        .into_iter()
        .collect();
    let coeff_domain = match infer_trace_coeff_domain(&trace.observing, trace) {
        Ok(d) => d,
        Err(detail) => {
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "plan-obs",
                    canonical_args,
                    code: UndeterminedCode::UnsupportedCoeffRing,
                    detail,
                    backends_used: vec![BackendKind::HankelRealization],
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    vacuously_true_empty_fiber: false,
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                    limit_info: None,
                },
            );
        }
    };
    let mut prov = Provenance::new(
        ctx.ir
            .object_model
            .origins
            .values()
            .map(provenance_to_source_ref)
            .collect(),
        vec![MathClause::AatCh23Thm23Dot10, MathClause::AatCh23Lem23Dot8],
    );
    if prov.origins.is_empty() {
        prov.origins
            .push(provenance_to_source_ref(&trace.provenance));
    }

    let built = match build_hankel_from_trace(ctx.ir, trace, &coeff_domain, req) {
        Ok(b) => b,
        Err(detail) => {
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "plan-obs",
                    canonical_args,
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail,
                    backends_used: vec![BackendKind::HankelRealization],
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    vacuously_true_empty_fiber: false,
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                    limit_info: None,
                },
            );
        }
    };

    let parsed_predict_words = parse_predict_words(&req.predict_words, &built.spec, trace_id)?;

    if !built.table_conflicts.is_empty() {
        let findings: Vec<Finding> = built
            .table_conflicts
            .iter()
            .enumerate()
            .map(|(i, msg)| Finding {
                id: format!("plan-obs.hankel.conflict.{i}"),
                kind: FindingKind::Counterexample,
                severity: Severity::Blocking,
                code: FindingCode::Domain(archsig_ir::DomainFindingCode::InconsistentTraceEntries),
                title: msg.clone(),
                detail: WireJson::obj([("detail", WireJson::Str(msg.clone()))]),
                locations: trace_locs.clone(),
            })
            .collect();
        return finalize_compute_outcome(
            ctx,
            Some(cache_key),
            ComputeOutcomeArgs {
                command: "plan-obs",
                canonical_args,
                verdict: Verdict::Refuted,
                interrupt_kind: None,
                summary: format!(
                    "plan-obs --from-trace {trace_id}: conflicting trace outputs for identical op path"
                ),
                findings,
                candidates: Vec::new(),
                missing_slots: Vec::new(),
                next_actions: vec![NextAction::AskHuman {
                    gate: HumanGate::ReviewConstraintsOrScope,
                    options: vec!["add_state_sort".to_owned(), "clean_trace".to_owned()],
                    reason: "identical step path produced incompatible outputs".to_owned(),
                }],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                backends_used: vec![BackendKind::HankelRealization],
                applicability_satisfied: true,
                bounded: true,
                vacuously_true_empty_fiber: false,
                reevaluation_verified: true,
                caveat: "conflicting trace table entries refute deterministic linear realization"
                    .to_owned(),
                applicability_checks: Vec::new(),
                certificates: BTreeMap::new(),
                reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
                inputs_doc,
            },
        );
    }

    let checked = match run_shigure_validated(ctx.ir, ctx.control, "hankel_validation", || {
        validate_hankel_task(built.spec.clone(), prov.clone())
    }) {
        Ok(c) => c,
        Err(archsig_eval::EvalError::Invalid(detail)) => {
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "plan-obs",
                    canonical_args,
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail: format!("hankel validation failed: {detail}"),
                    backends_used: vec![BackendKind::HankelRealization],
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    vacuously_true_empty_fiber: false,
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                    limit_info: None,
                },
            );
        }
        Err(e) => {
            return handle_eval_err_or_undet(
                ctx,
                "plan-obs",
                canonical_args,
                vec![BackendKind::HankelRealization],
                inputs_doc,
                e,
            );
        }
    };

    let mut synth_out = match run_shigure_guarded(ctx.ir, ctx.control, || {
        solve_hankel_realization_task(&checked)
    }) {
        Ok(o) => o,
        Err(archsig_eval::EvalError::Interrupted { signal, detail }) => {
            return finalize_interrupted(
                ctx,
                "plan-obs",
                canonical_args,
                signal,
                detail,
                vec![BackendKind::HankelRealization],
                inputs_doc,
            );
        }
        Err(e) => return Err(eval_err_to_ir(e)),
    };

    let mut built = built;
    if matches!(
        synth_out.verdict,
        archsig_shigure::ir::result::Verdict::Refuted
    ) && let Some(hd) = synth_out.hankel_realization()
        && let Some(synth) = hd.synthesis.as_ref()
    {
        let mut retry_spec = built.spec.clone();
        let mut shrunk = false;
        for s in &mut retry_spec.sorts {
            if let Some(rs) = synth.reconstructed_sorts.iter().find(|r| r.sort == s.name)
                && rs.hankel_rank >= 1
                && rs.hankel_rank < s.state_dim
            {
                s.state_dim = rs.hankel_rank;
                shrunk = true;
            }
        }
        if shrunk {
            let new_max_dim = retry_spec
                .sorts
                .iter()
                .map(|s| s.state_dim)
                .max()
                .unwrap_or(1);
            let new_max_len = 2 * new_max_dim.saturating_sub(1) + 1;
            let mut moved_long = Vec::new();
            if let Some(ref mut tbl) = retry_spec.hankel_table {
                let mut kept = Vec::with_capacity(tbl.len());
                for e in tbl.drain(..) {
                    if e.path.len() <= new_max_len {
                        kept.push(e);
                    } else {
                        let fwd_ops: Vec<String> = e.path.iter().rev().cloned().collect();
                        let vals: Vec<ScalarLit> = e
                            .matrix
                            .into_iter()
                            .filter_map(|r| r.into_iter().next())
                            .collect();
                        moved_long.push((e.src, fwd_ops, vals));
                    }
                }
                *tbl = kept;
            }
            if let Ok(retry_checked) =
                run_shigure_validated(ctx.ir, ctx.control, "hankel_retry_validation", || {
                    validate_hankel_task(retry_spec.clone(), prov.clone())
                })
                && let Ok(retry_out) = run_shigure_guarded(ctx.ir, ctx.control, || {
                    solve_hankel_realization_task(&retry_checked)
                })
                && matches!(
                    retry_out.verdict,
                    archsig_shigure::ir::result::Verdict::Established
                )
            {
                built.spec = retry_spec;
                built.extra_long_entries.extend(moved_long);
                synth_out = retry_out;
            }
        }
    }

    if let archsig_shigure::ir::result::Verdict::Undetermined(reason) = &synth_out.verdict {
        return crate::shigure_bridge::finalize_shigure_undetermined(
            ctx,
            crate::shigure_bridge::ShigureUndetArgs {
                command: "plan-obs",
                canonical_args,
                cache_key: Some(cache_key),
                snap_id: req.snapshot.as_deref(),
                backends_used: vec![BackendKind::HankelRealization],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                extra_missing_slots: Vec::new(),
                extra_next_actions: Vec::new(),
                inputs_doc,
            },
            reason,
        );
    }

    run_hankel_post_synthesis_checks(
        ctx,
        req,
        cache_key,
        canonical_args,
        HankelPostSynthArgs {
            trace_id,
            trace,
            trace_locs,
            coeff_domain,
            prov,
            built,
            parsed_predict_words,
            synth_out,
            inputs_doc,
        },
    )
}

struct HankelPostSynthArgs<'a> {
    trace_id: &'a str,
    trace: &'a IrTrace,
    trace_locs: Vec<archsig_ir::SourceLocation>,
    coeff_domain: CoeffDomain,
    prov: Provenance,
    built: BuiltHankel,
    parsed_predict_words: Vec<ParsedPredictWord>,
    synth_out: archsig_shigure::ir::result::SolverOutcome,
    inputs_doc: WireJson,
}

fn run_hankel_post_synthesis_checks(
    ctx: &CompileCtx<'_>,
    req: &PlanObsRequest,
    cache_key: &CommandCacheKey,
    canonical_args: &str,
    args: HankelPostSynthArgs<'_>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let HankelPostSynthArgs {
        trace_id,
        trace,
        trace_locs,
        coeff_domain,
        prov,
        built,
        parsed_predict_words,
        synth_out,
        inputs_doc,
    } = args;
    let synth_verdict = synth_out.verdict.clone();
    let mut final_outcome = synth_out.clone();
    let mut long_refutations = Vec::new();
    let mut computed_predictions: Vec<HankelPrediction> = Vec::new();
    let mut prediction_eval_failed: Option<String> = None;
    if let Some(detail) = synth_out.hankel_realization()
        && let Some(synth) = detail.synthesis.as_ref()
        && let Some(left_body) = synthesis_to_body_spec(synth, &coeff_domain)
    {
        for (sort_name, fwd_ops, expected_vec) in &built.extra_long_entries {
            if let Some(pred) = eval_body_path(&left_body, sort_name, fwd_ops, &coeff_domain)
                && &pred != expected_vec
            {
                long_refutations.push((fwd_ops.clone(), expected_vec.clone(), pred));
            }
        }
        for pw in &parsed_predict_words {
            match eval_body_path(&left_body, &pw.sort, &pw.fwd_ops, &coeff_domain) {
                Some(pred) => {
                    let rev_path: Vec<String> = pw.fwd_ops.iter().rev().cloned().collect();
                    let observed_in_trace = built.spec.hankel_table.as_ref().is_some_and(|tbl| {
                        tbl.iter().any(|e| e.src == pw.sort && e.path == rev_path)
                    }) || built
                        .extra_long_entries
                        .iter()
                        .any(|(s, w, _)| s == &pw.sort && w == &pw.fwd_ops);
                    computed_predictions.push(HankelPrediction {
                        raw_word: pw.raw.clone(),
                        sort: pw.sort.clone(),
                        fwd_ops: pw.fwd_ops.clone(),
                        predicted: pred,
                        observed_in_trace,
                    });
                }
                None => {
                    prediction_eval_failed = Some(format!(
                        "failed to evaluate holdout word `{}` on synthesized realization for sort `{}`",
                        pw.raw, pw.sort
                    ));
                    break;
                }
            }
        }

        let can_verify_body = !synth.reconstructed_sorts.is_empty()
            && synth
                .reconstructed_sorts
                .iter()
                .all(|rs| !rs.input_matrix.is_empty() && !rs.output_matrix.is_empty());

        if can_verify_body && (req.check_minimality || req.compare.is_some()) {
            let mut verify_sorts = built.spec.sorts.clone();
            for s in &mut verify_sorts {
                if let Some(sr) = synth
                    .reconstructed_sorts
                    .iter()
                    .find(|rs| rs.sort == s.name)
                    && !sr.input_matrix.is_empty()
                {
                    s.state_dim = sr.input_matrix.len();
                }
            }
            let required_op_names: BTreeSet<String> =
                built.spec.ops.iter().map(|o| o.name.clone()).collect();
            let compare_body = if let Some(cmp_id) = &req.compare {
                match synthesize_compare_target(
                    ctx,
                    CompareTargetArgs {
                        cmp_id,
                        sorts: &verify_sorts,
                        required_op_names: &required_op_names,
                        trace,
                        domain: &coeff_domain,
                        req,
                        prov: &prov,
                    },
                ) {
                    Ok(right_body) => Some(HankelCompareSpec {
                        left: left_body.clone(),
                        right: right_body,
                    }),
                    Err(CompareTargetErr::Interrupted { signal, detail }) => {
                        return finalize_interrupted(
                            ctx,
                            "plan-obs",
                            canonical_args,
                            signal,
                            detail,
                            vec![BackendKind::HankelRealization],
                            inputs_doc,
                        );
                    }
                    Err(CompareTargetErr::Guarded {
                        guarded_operations,
                        law_module,
                        detail,
                    }) => {
                        let cmd = format!(
                            "archsig tla export --law-module {law_module} --out .archsig/tla/run1 --create-parents"
                        );
                        let reason = format!(
                            "guarded operation(s) `{}` require bounded TLA+ model checking",
                            guarded_operations.join(", ")
                        );
                        return finalize_guarded_undetermined_outcome(
                            ctx,
                            Some(cache_key),
                            UndeterminedOutcomeArgs {
                                command: "plan-obs",
                                canonical_args,
                                code: UndeterminedCode::GuardedOperationRequiresModelCheck,
                                detail,
                                backends_used: vec![BackendKind::HankelRealization],
                                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                                vacuously_true_empty_fiber: false,
                                missing_slots: Vec::new(),
                                next_actions: vec![NextAction::RunTla {
                                    command: cmd,
                                    reason,
                                }],
                                inputs_doc,
                                limit_info: None,
                            },
                            guarded_operations,
                            req.snapshot.as_deref(),
                        );
                    }
                    Err(CompareTargetErr::Undetermined(u)) => {
                        let uargs = UndeterminedOutcomeArgs {
                            command: "plan-obs",
                            canonical_args,
                            code: u.code,
                            detail: u.detail,
                            backends_used: vec![BackendKind::HankelRealization],
                            scope_kind: ProofScopeKind::ExactAlgebraicModel,
                            vacuously_true_empty_fiber: false,
                            missing_slots: u.missing_slots,
                            next_actions: u.next_actions,
                            inputs_doc,
                            limit_info: u.limit_info,
                        };
                        if u.code == UndeterminedCode::GuardedOperationRequiresModelCheck {
                            return finalize_guarded_undetermined_outcome(
                                ctx,
                                Some(cache_key),
                                uargs,
                                u.guarded_operations,
                                req.snapshot.as_deref(),
                            );
                        }
                        return finalize_undetermined_outcome(ctx, Some(cache_key), uargs);
                    }
                    Err(CompareTargetErr::Fatal(e)) => return Err(e),
                }
            } else {
                None
            };

            let verify_spec = HankelTaskSpec {
                name: format!("{}_verify", built.spec.name),
                coeff_domain: built.spec.coeff_domain.clone(),
                unobserved_slots: Vec::new(),
                nonlinear_out_of_scope: false,
                sorts: verify_sorts,
                ops: built.spec.ops.clone(),
                laws: built.spec.laws.clone(),
                hankel_table: None,
                minimality_check: req.check_minimality.then_some(left_body),
                compare_realizations: compare_body,
            };
            let checked_v =
                match run_shigure_validated(ctx.ir, ctx.control, "hankel_verify_validation", || {
                    validate_hankel_task(verify_spec, prov)
                }) {
                    Ok(c) => c,
                    Err(archsig_eval::EvalError::Invalid(detail)) => {
                        return finalize_undetermined_outcome(
                            ctx,
                            Some(cache_key),
                            UndeterminedOutcomeArgs {
                                command: "plan-obs",
                                canonical_args,
                                code: UndeterminedCode::ApplicabilityConditionNotMet,
                                detail: format!(
                                    "hankel compare/minimality validation failed: {detail}"
                                ),
                                backends_used: vec![BackendKind::HankelRealization],
                                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                                vacuously_true_empty_fiber: false,
                                missing_slots: Vec::new(),
                                next_actions: Vec::new(),
                                inputs_doc,
                                limit_info: None,
                            },
                        );
                    }
                    Err(e) => {
                        return handle_eval_err_or_undet(
                            ctx,
                            "plan-obs",
                            canonical_args,
                            vec![BackendKind::HankelRealization],
                            inputs_doc,
                            e,
                        );
                    }
                };
            let vo = match run_shigure_guarded(ctx.ir, ctx.control, || {
                solve_hankel_realization_task(&checked_v)
            }) {
                Ok(o) => o,
                Err(archsig_eval::EvalError::Interrupted { signal, detail }) => {
                    return finalize_interrupted(
                        ctx,
                        "plan-obs",
                        canonical_args,
                        signal,
                        detail,
                        vec![BackendKind::HankelRealization],
                        inputs_doc,
                    );
                }
                Err(e) => return Err(eval_err_to_ir(e)),
            };
            if let Some(mut merged_detail) = vo.hankel_realization().cloned() {
                merged_detail.synthesis = Some(synth.clone());
                final_outcome.detail = archsig_shigure::ir::result::SolverDetail::HankelRealization(
                    Box::new(merged_detail),
                );
            }
            final_outcome.verdict = if matches!(
                vo.verdict,
                archsig_shigure::ir::result::Verdict::Undetermined(_)
            ) {
                vo.verdict
            } else if matches!(synth_verdict, archsig_shigure::ir::result::Verdict::Refuted)
                || matches!(vo.verdict, archsig_shigure::ir::result::Verdict::Refuted)
            {
                archsig_shigure::ir::result::Verdict::Refuted
            } else {
                vo.verdict
            };
            final_outcome.applicability.extend(vo.applicability);
        }
    }

    if let archsig_shigure::ir::result::Verdict::Undetermined(ref reason) = final_outcome.verdict {
        return crate::shigure_bridge::finalize_shigure_undetermined(
            ctx,
            crate::shigure_bridge::ShigureUndetArgs {
                command: "plan-obs",
                canonical_args,
                cache_key: Some(cache_key),
                snap_id: req.snapshot.as_deref(),
                backends_used: vec![BackendKind::HankelRealization],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                extra_missing_slots: Vec::new(),
                extra_next_actions: Vec::new(),
                inputs_doc,
            },
            reason,
        );
    }

    finalize_hankel_outcome(
        ctx,
        cache_key,
        canonical_args,
        HankelFinalizeArgs {
            trace_id,
            trace_locs,
            coeff_domain,
            built,
            parsed_predict_words,
            final_outcome,
            long_refutations,
            computed_predictions,
            prediction_eval_failed,
            inputs_doc,
        },
    )
}

type LongWordRefutation = (Vec<String>, Vec<ScalarLit>, Vec<ScalarLit>);

struct HankelFinalizeArgs<'a> {
    trace_id: &'a str,
    trace_locs: Vec<archsig_ir::SourceLocation>,
    coeff_domain: CoeffDomain,
    built: BuiltHankel,
    parsed_predict_words: Vec<ParsedPredictWord>,
    final_outcome: archsig_shigure::ir::result::SolverOutcome,
    long_refutations: Vec<LongWordRefutation>,
    computed_predictions: Vec<HankelPrediction>,
    prediction_eval_failed: Option<String>,
    inputs_doc: WireJson,
}

fn finalize_hankel_outcome(
    ctx: &CompileCtx<'_>,
    cache_key: &CommandCacheKey,
    canonical_args: &str,
    args: HankelFinalizeArgs<'_>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let HankelFinalizeArgs {
        trace_id,
        trace_locs,
        coeff_domain,
        built,
        parsed_predict_words,
        final_outcome,
        long_refutations,
        computed_predictions,
        prediction_eval_failed,
        inputs_doc,
    } = args;
    let mut verdict = map_shigure_verdict(&final_outcome.verdict);
    if !long_refutations.is_empty() {
        verdict = Verdict::Refuted;
    }

    let mut findings = Vec::new();
    let mut candidates = Vec::new();
    let mut certificates = BTreeMap::new();
    let mut reeval_ok = long_refutations.is_empty();

    for (idx, (fwd_ops, exp, pred)) in long_refutations.into_iter().enumerate() {
        findings.push(Finding {
            id: format!("plan-obs.hankel.long_word.{idx}"),
            kind: FindingKind::Counterexample,
            severity: Severity::Blocking,
            code: FindingCode::Domain(archsig_ir::DomainFindingCode::HankelLongWordRefutation),
            title: format!(
                "trace word [{}] > 2N-1 refutes bounded realization",
                fwd_ops.join(", ")
            ),
            detail: WireJson::obj([
                (
                    "word",
                    WireJson::Arr(fwd_ops.into_iter().map(WireJson::Str).collect()),
                ),
                (
                    "expected",
                    WireJson::Arr(exp.iter().map(|s| WireJson::Str(s.to_string())).collect()),
                ),
                (
                    "predicted",
                    WireJson::Arr(pred.iter().map(|s| WireJson::Str(s.to_string())).collect()),
                ),
            ]),
            locations: trace_locs.clone(),
        });
    }

    if let Some(hd) = &final_outcome.hankel_realization() {
        certificates.insert("hankel_realization".to_owned(), hd.to_json());
        if let Some(synth) = &hd.synthesis {
            reeval_ok &= synth.reevaluation.matched;
            for sort_r in &synth.reconstructed_sorts {
                candidates.push(CandidateEntry {
                    index: candidates.len(),
                    kind: "hankel_sort_realization".to_owned(),
                    label: format!("{} (rank {})", sort_r.sort, sort_r.hankel_rank),
                    cost: None,
                    payload: sort_r.to_json(),
                });
            }
            for op_r in &synth.reconstructed_ops {
                findings.push(Finding {
                    id: format!("plan-obs.hankel.op.{}", op_r.op),
                    kind: FindingKind::Realization,
                    severity: Severity::Info,
                    code: FindingCode::Domain(
                        archsig_ir::DomainFindingCode::ReconstructedLinearOperator,
                    ),
                    title: format!(
                        "reconstructed operator `{}` ({} -> {})",
                        op_r.op, op_r.src, op_r.dst
                    ),
                    detail: op_r.to_json(),
                    locations: trace_locs.clone(),
                });
            }
        }
        if let Some(min_d) = &hd.minimality
            && !min_d.all_minimal
        {
            reeval_ok = false;
        }
        if let Some(cmp) = &hd.comparison {
            reeval_ok &= cmp.reevaluation.matched;
            if let Some(sep) = &cmp.shortest_separating_word {
                findings.push(Finding {
                    id: "plan-obs.hankel.separating_word".to_owned(),
                    kind: FindingKind::Counterexample,
                    severity: Severity::Blocking,
                    code: FindingCode::Domain(
                        archsig_ir::DomainFindingCode::NonIsomorphicRealizations,
                    ),
                    title: format!("shortest separating word: [{}]", sep.path.join(", ")),
                    detail: sep.to_json(),
                    locations: trace_locs.clone(),
                });
            }
        }
        if let Some(synth) = &hd.synthesis
            && verdict == Verdict::Established
            && reeval_ok
            && synth.condition1_satisfied
            && synth.condition2_satisfied
            && synth.condition3_satisfied
            && !synth.reconstructed_sorts.is_empty()
        {
            let max_word_len = built
                .spec
                .hankel_table
                .as_ref()
                .and_then(|tbl| tbl.iter().map(|e| e.path.len()).max())
                .unwrap_or(0);
            let mr = crate::plan_obs::hankel_handle::build_persisted_minimal_realization(
                ctx.ir,
                trace_id,
                &coeff_domain,
                synth,
                max_word_len,
            );
            certificates.insert("minimal_realization".to_owned(), mr.to_wire_json());
        }
    }

    if verdict == Verdict::Established && !parsed_predict_words.is_empty() {
        if let Some(err_detail) = prediction_eval_failed {
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "plan-obs",
                    canonical_args,
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail: err_detail,
                    backends_used: vec![BackendKind::HankelRealization],
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    vacuously_true_empty_fiber: false,
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                    limit_info: None,
                },
            );
        }
        if computed_predictions.len() != parsed_predict_words.len() {
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "plan-obs",
                    canonical_args,
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail: format!(
                        "synthesized Hankel realization for trace `{trace_id}` could not produce predictions for all requested `--predict` words"
                    ),
                    backends_used: vec![BackendKind::HankelRealization],
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    vacuously_true_empty_fiber: false,
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                    limit_info: None,
                },
            );
        }
        let mut pred_items = Vec::with_capacity(computed_predictions.len());
        for p in computed_predictions {
            let predicted_display = if p.predicted.len() == 1 {
                p.predicted[0].to_string()
            } else {
                format!(
                    "({})",
                    p.predicted
                        .iter()
                        .map(ToString::to_string)
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            };
            let payload = WireJson::obj([
                ("raw_word", WireJson::Str(p.raw_word)),
                ("sort", WireJson::Str(p.sort)),
                (
                    "word",
                    WireJson::Arr(p.fwd_ops.iter().cloned().map(WireJson::Str).collect()),
                ),
                (
                    "predicted",
                    WireJson::Arr(
                        p.predicted
                            .iter()
                            .map(|s| WireJson::Str(s.to_string()))
                            .collect(),
                    ),
                ),
                (
                    "predicted_display",
                    WireJson::Str(predicted_display.clone()),
                ),
                ("observed_in_trace", WireJson::Bool(p.observed_in_trace)),
            ]);
            candidates.push(CandidateEntry {
                index: candidates.len(),
                kind: "hankel_prediction".to_owned(),
                label: format!("[{}] => {predicted_display}", p.fwd_ops.join(" -> ")),
                cost: None,
                payload: payload.clone(),
            });
            pred_items.push(payload);
        }
        certificates.insert(
            "hankel_predictions".to_owned(),
            WireJson::obj([
                ("trace", WireJson::Str(trace_id.to_owned())),
                ("predictions", WireJson::Arr(pred_items)),
            ]),
        );
    }

    if verdict == Verdict::Refuted && !findings.iter().any(|f| f.severity == Severity::Blocking) {
        let mut cond1_failures: Vec<String> = Vec::new();
        let mut snf_diags: Vec<WireJson> = Vec::new();
        if let Some(hd) = &final_outcome.hankel_realization()
            && let Some(synth) = &hd.synthesis
        {
            cond1_failures.extend(synth.condition1_failures.iter().cloned());
            cond1_failures.extend(synth.condition2_failures.iter().cloned());
            cond1_failures.extend(synth.condition3_failures.iter().cloned());
            for rs in &synth.reconstructed_sorts {
                if !rs.snf_diagonals.is_empty() {
                    snf_diags.push(WireJson::obj([
                        ("sort", WireJson::Str(rs.sort.clone())),
                        ("hankel_rank", WireJson::Nat(rs.hankel_rank as u64)),
                        (
                            "snf_diagonals",
                            WireJson::Arr(
                                rs.snf_diagonals
                                    .iter()
                                    .cloned()
                                    .map(WireJson::Str)
                                    .collect(),
                            ),
                        ),
                    ]));
                }
            }
        }
        let title = if cond1_failures.is_empty() {
            "trace Hankel synthesis or reevaluation refuted".to_owned()
        } else {
            format!(
                "trace Hankel synthesis refuted: {}",
                cond1_failures.join("; ")
            )
        };
        let mut detail_fields = vec![("trace", WireJson::Str(trace_id.to_owned()))];
        if !cond1_failures.is_empty() {
            detail_fields.push((
                "condition_failures",
                WireJson::Arr(cond1_failures.into_iter().map(WireJson::Str).collect()),
            ));
        }
        if !snf_diags.is_empty() {
            detail_fields.push(("snf_obstructions", WireJson::Arr(snf_diags)));
        }
        findings.push(Finding {
            id: "plan-obs.hankel.synthesis_refuted".to_owned(),
            kind: FindingKind::Counterexample,
            severity: Severity::Blocking,
            code: FindingCode::Domain(archsig_ir::DomainFindingCode::HankelRealizationRefuted),
            title,
            detail: WireJson::obj(detail_fields),
            locations: trace_locs,
        });
    }

    let next_actions = if verdict == Verdict::Refuted {
        vec![NextAction::AskHuman {
            gate: HumanGate::ReviewConstraintsOrScope,
            options: vec![
                "increase_max_state_dim".to_owned(),
                "inspect_separating_word".to_owned(),
            ],
            reason: "trace behavior could not be minimally/isomorphically realized under bound"
                .to_owned(),
        }]
    } else {
        Vec::new()
    };

    finalize_compute_outcome(
        ctx,
        Some(cache_key),
        ComputeOutcomeArgs {
            command: "plan-obs",
            canonical_args,
            verdict,
            interrupt_kind: None,
            summary: format!(
                "plan-obs --from-trace {trace_id}: {} (reconstructed: {})",
                verdict.as_str(),
                candidates.len()
            ),
            findings,
            candidates,
            missing_slots: Vec::new(),
            next_actions,
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: vec![BackendKind::HankelRealization],
            applicability_satisfied: true,
            bounded: true,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: reeval_ok,
            caveat: "bounded black-box Hankel linear realization up to word length 2N-1".to_owned(),
            applicability_checks: shigure_checks_to_ir(&final_outcome.applicability),
            certificates,
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(reeval_ok))]),
            inputs_doc,
        },
    )
}

pub(crate) struct BuiltHankel {
    pub spec: HankelTaskSpec,
    pub table_conflicts: Vec<String>,
    pub extra_long_entries: Vec<(String, Vec<String>, Vec<ScalarLit>)>,
}

fn collect_observing_ty_domain(
    ty: &ResolvedType,
    obs_q: &mut bool,
    obs_z: &mut bool,
    obs_fps: &mut BTreeSet<BigUint>,
    unsupported: &mut bool,
) {
    match ty {
        ResolvedType::Q => *obs_q = true,
        ResolvedType::Z => *obs_z = true,
        ResolvedType::Bool => {}
        ResolvedType::Fp(p) => {
            obs_fps.insert(p.clone());
        }
        ResolvedType::Tuple(xs) => {
            for x in xs {
                collect_observing_ty_domain(x, obs_q, obs_z, obs_fps, unsupported);
            }
        }
        ResolvedType::List(inner) => {
            collect_observing_ty_domain(inner, obs_q, obs_z, obs_fps, unsupported);
        }
        _ => *unsupported = true,
    }
}

pub(crate) fn infer_trace_coeff_domain(
    observing: &ResolvedType,
    trace: &IrTrace,
) -> Result<CoeffDomain, String> {
    let mut obs_q = false;
    let mut obs_z = false;
    let mut obs_fps = BTreeSet::new();
    let mut unsupported = false;
    collect_observing_ty_domain(
        observing,
        &mut obs_q,
        &mut obs_z,
        &mut obs_fps,
        &mut unsupported,
    );
    if unsupported {
        return Err("trace observing type contains non-scalar component".to_owned());
    }
    if obs_fps.len() > 1 || (!obs_fps.is_empty() && (obs_q || obs_z)) {
        return Err("mixed finite-field and integer/rational observing type in trace".to_owned());
    }
    if obs_q && obs_z {
        return Err("mixed Z and Q observing type in trace".to_owned());
    }

    let mut lit_q = false;
    let mut lit_z = false;
    let mut lit_fps = BTreeSet::new();
    for e in &trace.entries {
        if let Some(out_val) = &e.output {
            collect_ir_value_domain(out_val, &mut lit_q, &mut lit_z, &mut lit_fps);
        }
    }

    let mut fps = obs_fps;
    fps.extend(lit_fps);
    if fps.len() > 1 || (!fps.is_empty() && (obs_q || obs_z || lit_q || lit_z)) {
        return Err("mixed finite-field and integer/rational types in trace".to_owned());
    }
    if lit_q && !obs_q && (obs_z || lit_z) {
        return Err("mixed Z and Q output literals on Z-typed trace".to_owned());
    }
    if let Some(p) = fps.into_iter().next() {
        return Ok(CoeffDomain::Fp(p));
    }
    if obs_q || lit_q {
        return Ok(CoeffDomain::Q);
    }
    Ok(CoeffDomain::Z)
}

fn collect_ir_value_domain(
    val: &IrValue,
    has_q: &mut bool,
    has_z: &mut bool,
    fps: &mut BTreeSet<BigUint>,
) {
    match val {
        IrValue::Int(_) => *has_z = true,
        IrValue::Rat(_) => *has_q = true,
        IrValue::Fp { modulus, .. } => {
            fps.insert(modulus.clone());
        }
        IrValue::Tuple(xs) | IrValue::List(xs) => {
            for x in xs {
                collect_ir_value_domain(x, has_q, has_z, fps);
            }
        }
        _ => {}
    }
}

fn lookup_sort_state_dim(ir: &UnifiedIr, req: &PlanObsRequest, sort_name: &str) -> usize {
    let short = sort_name.rsplit('.').next().unwrap_or(sort_name);
    if let Some(explicit) = req
        .max_state_dims
        .get(sort_name)
        .or_else(|| req.max_state_dims.get(short))
        .copied()
        .or(req.default_max_state_dim)
    {
        return explicit.max(1);
    }
    let entity = ir.object_model.entities.get(sort_name).or_else(|| {
        ir.object_model
            .entities
            .iter()
            .find(|(k, _)| k.ends_with(&format!(".{short}")))
            .map(|(_, v)| v)
    });
    if let Some(ent) = entity {
        let count = ent
            .fields
            .iter()
            .filter(|f| {
                matches!(
                    f.ty,
                    ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_)
                )
            })
            .count();
        if count > 0 {
            return count;
        }
    }
    1
}

fn resolve_trace_op_sort(ir: &UnifiedIr, op_name: &str, sort_names: &[String]) -> Option<String> {
    if sort_names.len() == 1 {
        return Some(sort_names[0].clone());
    }
    let matched_ops: Vec<_> = ir
        .operation_system
        .operations
        .values()
        .filter(|op| op.qname == op_name || op.name == op_name)
        .collect();
    if matched_ops.len() != 1 {
        return None;
    }
    let (_, pty) = matched_ops[0].params.first()?;
    let ptq = match pty {
        ResolvedType::Entity(q) | ResolvedType::Ref(q) | ResolvedType::Arrow(q) => q.as_str(),
        ResolvedType::Owned { target, .. } => target.as_str(),
        _ => return None,
    };
    sort_names
        .iter()
        .find(|s| *s == ptq || s.ends_with(&format!(".{ptq}")) || ptq.ends_with(&format!(".{s}")))
        .cloned()
}

pub(crate) fn build_hankel_from_trace(
    ir: &UnifiedIr,
    trace: &IrTrace,
    domain: &CoeffDomain,
    req: &PlanObsRequest,
) -> Result<BuiltHankel, String> {
    if trace.entries.is_empty() {
        return Err(format!("trace `{}` has zero entries", trace.id));
    }
    let sort_names: Vec<String> = if trace.on_types.is_empty() {
        vec!["State".to_owned()]
    } else {
        trace.on_types.clone()
    };

    let mut op_names = BTreeSet::new();
    let mut op_first_args: BTreeMap<String, Vec<Option<IrValue>>> = BTreeMap::new();
    let mut output_dim = 1usize;
    let mut parsed_entries = Vec::new();

    for entry in &trace.entries {
        if sort_names.len() > 1 && entry.steps.is_empty() {
            return Err(format!(
                "multi-sort trace `{}` cannot use an empty step path `[]` without an explicit sort carrier",
                trace.id
            ));
        }
        let mut fwd_ops = Vec::with_capacity(entry.steps.len());
        for st in &entry.steps {
            op_names.insert(st.op.clone());
            fwd_ops.push(st.op.clone());
            if let Some(prev_args) = op_first_args.get(&st.op) {
                if prev_args != &st.args {
                    return Err(format!(
                        "trace `{}` invokes op `{}` with varying step arguments; parameterized step args require separate op symbols",
                        trace.id, st.op
                    ));
                }
            } else {
                op_first_args.insert(st.op.clone(), st.args.clone());
            }
        }
        let vec_out = entry
            .output
            .as_ref()
            .and_then(|v| ir_value_to_scalar_vec(v, domain))
            .ok_or_else(|| {
                format!(
                    "trace `{}` output could not be lowered to scalars",
                    trace.id
                )
            })?;
        output_dim = output_dim.max(vec_out.len());
        let rev_path: Vec<String> = fwd_ops.iter().rev().cloned().collect();
        parsed_entries.push((fwd_ops, rev_path, vec_out));
    }

    let mut op_sorts = BTreeMap::new();
    for name in &op_names {
        let sort = resolve_trace_op_sort(ir, name, &sort_names).ok_or_else(|| {
            format!(
                "multi-sort trace `{}` op `{name}` could not be resolved to a unique sort among [{}]",
                trace.id,
                sort_names.join(", ")
            )
        })?;
        op_sorts.insert(name.clone(), sort);
    }

    let mut covered_sorts = BTreeSet::new();
    let mut resolved_entries = Vec::with_capacity(parsed_entries.len());
    for (fwd_ops, rev_path, vec_out) in parsed_entries {
        let entry_sort = if let Some(first_op) = fwd_ops.first() {
            let s0 = op_sorts[first_op].clone();
            for op_n in &fwd_ops[1..] {
                if op_sorts[op_n] != s0 {
                    return Err(format!(
                        "trace `{}` path [{}] crosses incompatible operation sorts",
                        trace.id,
                        fwd_ops.join(", ")
                    ));
                }
            }
            s0
        } else {
            sort_names[0].clone()
        };
        covered_sorts.insert(entry_sort.clone());
        resolved_entries.push((entry_sort, fwd_ops, rev_path, vec_out));
    }
    if covered_sorts.len() < sort_names.len() {
        return Err(format!(
            "multi-sort trace `{}` leaves sort(s) disconnected from trace entries",
            trace.id
        ));
    }

    let sorts: Vec<HankelSortSpec> = sort_names
        .iter()
        .map(|s| HankelSortSpec {
            name: s.clone(),
            state_dim: lookup_sort_state_dim(ir, req, s),
            input_dim: 1,
            output_dim,
        })
        .collect();
    let total_n: usize = sorts.iter().map(|s| s.state_dim).sum();
    let max_len = total_n.saturating_mul(2).saturating_sub(1);

    let ops: Vec<HankelOpSpec> = op_names
        .into_iter()
        .map(|name| {
            let s = op_sorts[&name].clone();
            HankelOpSpec {
                name,
                src: s.clone(),
                dst: s,
            }
        })
        .collect();

    let zero = int_to_scalar(&BigInt::zero(), domain).map_err(|e| e.message())?;
    let mut by_path: BTreeMap<(String, String, Vec<String>), Vec<Vec<ScalarLit>>> = BTreeMap::new();
    let mut table_conflicts = Vec::new();
    let mut extra_long_entries = Vec::new();

    for (entry_sort, fwd_ops, rev_path, mut vals) in resolved_entries {
        while vals.len() < output_dim {
            vals.push(zero.clone());
        }
        if rev_path.len() > max_len {
            extra_long_entries.push((entry_sort, fwd_ops, vals));
            continue;
        }
        let mat: Vec<Vec<ScalarLit>> = vals.into_iter().map(|v| vec![v]).collect();
        let key = (entry_sort.clone(), entry_sort, rev_path);
        if let Some(prev) = by_path.get(&key) {
            if prev != &mat {
                table_conflicts.push(format!(
                    "path [{}] mapped to conflicting outputs",
                    key.2.join(", ")
                ));
            }
        } else {
            by_path.insert(key, mat);
        }
    }

    let table: Vec<HankelTableEntrySpec> = by_path
        .into_iter()
        .map(|((src, dst, path), matrix)| HankelTableEntrySpec {
            path,
            src,
            dst,
            matrix,
        })
        .collect();

    let mut unobserved_slots = Vec::new();
    if ops.is_empty() && max_len > 0 {
        unobserved_slots.push(format!(
            "trace `{}` has no observed operation words up to length 2N-1={max_len}",
            trace.id
        ));
    }

    Ok(BuiltHankel {
        spec: HankelTaskSpec {
            name: format!("hankel_{}", trace.id),
            coeff_domain: domain.clone(),
            unobserved_slots,
            nonlinear_out_of_scope: false,
            sorts,
            ops,
            laws: Vec::new(),
            hankel_table: Some(table),
            minimality_check: None,
            compare_realizations: None,
        },
        table_conflicts,
        extra_long_entries,
    })
}

struct ParsedPredictWord {
    raw: String,
    sort: String,
    fwd_ops: Vec<String>,
}

struct HankelPrediction {
    raw_word: String,
    sort: String,
    fwd_ops: Vec<String>,
    predicted: Vec<ScalarLit>,
    observed_in_trace: bool,
}

fn parse_predict_words(
    raw_words: &[String],
    spec: &HankelTaskSpec,
    trace_id: &str,
) -> IrResult<Vec<ParsedPredictWord>> {
    if raw_words.is_empty() {
        return Ok(Vec::new());
    }
    let op_by_name: BTreeMap<&str, &HankelOpSpec> =
        spec.ops.iter().map(|o| (o.name.as_str(), o)).collect();
    let resolve_op = |tok: &str| -> IrResult<&HankelOpSpec> {
        if let Some(op) = op_by_name.get(tok) {
            return Ok(op);
        }
        let suffix = format!(".{tok}");
        let matches: Vec<&HankelOpSpec> = spec
            .ops
            .iter()
            .filter(|o| o.name.ends_with(&suffix))
            .collect();
        match matches.as_slice() {
            [only] => Ok(*only),
            [] => Err(IrError::usage(
                "unknown_operation",
                format!(
                    "`--predict` operation `{tok}` not found in trace `{trace_id}` (known ops: {})",
                    spec.ops
                        .iter()
                        .map(|o| o.name.as_str())
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            )),
            _ => Err(IrError::usage(
                "ambiguous_operation",
                format!("`--predict` operation `{tok}` is ambiguous in trace `{trace_id}`"),
            )),
        }
    };
    let resolve_sort = |raw_sort: &str| -> IrResult<String> {
        let s = raw_sort.trim();
        if let Some(found) = spec.sorts.iter().find(|x| x.name == s) {
            return Ok(found.name.clone());
        }
        let suffix = format!(".{s}");
        let matches: Vec<&HankelSortSpec> = spec
            .sorts
            .iter()
            .filter(|x| x.name.ends_with(&suffix))
            .collect();
        match matches.as_slice() {
            [only] => Ok(only.name.clone()),
            _ => Err(IrError::usage(
                "unknown_sort",
                format!("`--predict` sort `{s}` not found in trace `{trace_id}`"),
            )),
        }
    };

    let mut expanded_raw: Vec<String> = Vec::with_capacity(raw_words.len());
    for raw in raw_words {
        let t = raw.trim();
        let has_bracket_sep = t.contains('[');
        let has_step_sep = t.contains('.') || t.contains("->");
        if t.contains(',') && (has_bracket_sep || has_step_sep) {
            let mut depth = 0usize;
            let mut start = 0usize;
            let mut parts: Vec<&str> = Vec::new();
            for (idx, ch) in t.char_indices() {
                match ch {
                    '[' => depth += 1,
                    ']' => depth = depth.saturating_sub(1),
                    ',' if depth == 0 => {
                        parts.push(t[start..idx].trim());
                        start = idx + 1;
                    }
                    _ => {}
                }
            }
            parts.push(t[start..].trim());
            for p in parts {
                if !p.is_empty() {
                    expanded_raw.push(p.to_owned());
                }
            }
        } else {
            expanded_raw.push(raw.clone());
        }
    }

    let mut out = Vec::with_capacity(expanded_raw.len());
    for raw in &expanded_raw {
        let trimmed = raw.trim();
        let (explicit_sort, steps_part) = if let Some((s, rest)) = trimmed.split_once(':') {
            (Some(resolve_sort(s)?), rest.trim())
        } else {
            (None, trimmed)
        };
        let stripped = steps_part
            .strip_prefix('[')
            .and_then(|s| s.strip_suffix(']'))
            .unwrap_or(steps_part)
            .trim();
        let raw_tokens: Vec<&str> = if stripped.is_empty()
            || stripped.eq_ignore_ascii_case("empty")
            || stripped.eq_ignore_ascii_case("eps")
            || stripped == "ε"
        {
            Vec::new()
        } else if op_by_name.contains_key(stripped) {
            vec![stripped]
        } else if stripped.contains("->") {
            stripped.split("->").map(str::trim).collect()
        } else if stripped.contains(';') {
            stripped.split(';').map(str::trim).collect()
        } else if stripped.contains(',') {
            stripped.split(',').map(str::trim).collect()
        } else if stripped.split_whitespace().count() > 1 {
            stripped.split_whitespace().collect()
        } else if stripped.contains('.') {
            stripped.split('.').map(str::trim).collect()
        } else {
            vec![stripped]
        };

        let mut fwd_ops = Vec::with_capacity(raw_tokens.len());
        let mut initial_sort: Option<String> = explicit_sort.clone();
        let mut cur_sort: Option<String> = explicit_sort.clone();
        for tok in raw_tokens {
            if tok.is_empty() {
                return Err(IrError::usage(
                    "invalid_flag_value",
                    format!("`--predict` word `{raw}` contains an empty operation step"),
                ));
            }
            let op_spec = resolve_op(tok)?;
            if let Some(ref cur) = cur_sort {
                if cur != &op_spec.src {
                    return Err(IrError::usage(
                        "invalid_flag_value",
                        format!(
                            "`--predict` word `{raw}` mixes incompatible sort `{}` with operation `{}` (src `{}`)",
                            cur, op_spec.name, op_spec.src
                        ),
                    ));
                }
            } else {
                initial_sort = Some(op_spec.src.clone());
            }
            cur_sort = Some(op_spec.dst.clone());
            fwd_ops.push(op_spec.name.clone());
        }
        let sort = match initial_sort {
            Some(s) => s,
            None => {
                if spec.sorts.len() == 1 {
                    spec.sorts[0].name.clone()
                } else {
                    return Err(IrError::usage(
                        "ambiguous_sort",
                        format!(
                            "`--predict` empty word `{raw}` on multi-sort trace `{trace_id}` requires `Sort:` prefix"
                        ),
                    ));
                }
            }
        };
        out.push(ParsedPredictWord {
            raw: raw.clone(),
            sort,
            fwd_ops,
        });
    }
    Ok(out)
}
