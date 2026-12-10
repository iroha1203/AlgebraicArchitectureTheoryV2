//! Stage B-4 `plan-obs --from-trace`: ブラックボックス線形最小実現・Hankel 復元・同型比較（Finding 3 対応）。

use crate::plan_obs::PlanObsRequest;
use crate::plan_obs::hankel_law::{
    CompareTargetArgs, CompareTargetErr, eval_body_path, synthesis_to_body_spec,
    synthesize_compare_target, value_expr_canonical_key, value_expr_to_scalar_vec,
};
use crate::poly_lower::{int_to_scalar, provenance_to_source_ref};
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, UndeterminedOutcomeArgs, eval_err_to_ir,
    finalize_compute_outcome, finalize_guarded_undetermined_outcome, finalize_interrupted,
    finalize_undetermined_outcome, handle_eval_err_or_undet, map_shigure_verdict,
    map_silence_reason, raw_slots_to_keys, run_shigure_guarded, run_shigure_validated,
    shigure_checks_to_ir, silence_reason_guarded_operations, silence_reason_limit_info,
    silence_reason_unobserved_slots, slot_keys_to_missing_slots,
};
use archsig_ir::model::IrTrace;
use archsig_ir::provenance::provenance_to_location;
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, Finding, FindingCode, FindingKind, HumanGate, IrError, IrResult,
    NextAction, ProofScopeKind, ResponseEnvelope, Severity, UndeterminedCode, UnifiedIr, Verdict,
    WireJson,
};
use archsig_lang::ast::archmap::{ValueExpr, ValueExprKind};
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

    let inputs_doc = WireJson::obj([
        ("trace", WireJson::Str(trace_id.to_owned())),
        ("check_minimality", WireJson::Bool(req.check_minimality)),
        (
            "compare",
            req.compare
                .as_ref()
                .map_or(WireJson::Null, |c| WireJson::Str(c.clone())),
        ),
    ]);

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

    let synth_out = match run_shigure_guarded(ctx.ir, ctx.control, || {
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

    if let archsig_shigure::ir::result::Verdict::Undetermined(reason) = &synth_out.verdict {
        let limit_info = silence_reason_limit_info(reason);
        let (code, detail, acts) = map_silence_reason(reason);
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "plan-obs",
                canonical_args,
                code,
                detail,
                backends_used: vec![BackendKind::HankelRealization],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: false,
                missing_slots: Vec::new(),
                next_actions: acts,
                inputs_doc,
                limit_info,
            },
        );
    }

    let synth_verdict = synth_out.verdict.clone();
    let mut final_outcome = synth_out.clone();
    let mut long_refutations = Vec::new();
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
                    Err(CompareTargetErr::Undetermined {
                        code,
                        detail,
                        missing_slots,
                        next_actions,
                    }) => {
                        return finalize_undetermined_outcome(
                            ctx,
                            Some(cache_key),
                            UndeterminedOutcomeArgs {
                                command: "plan-obs",
                                canonical_args,
                                code,
                                detail,
                                backends_used: vec![BackendKind::HankelRealization],
                                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                                vacuously_true_empty_fiber: false,
                                missing_slots,
                                next_actions,
                                inputs_doc,
                                limit_info: None,
                            },
                        );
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

    if let archsig_shigure::ir::result::Verdict::Undetermined(reason) = &final_outcome.verdict {
        let limit_info = silence_reason_limit_info(reason);
        let (code, detail, acts) = map_silence_reason(reason);
        let raw_slots = silence_reason_unobserved_slots(reason);
        let keys = raw_slots_to_keys(req.snapshot.as_deref(), raw_slots);
        let missing_slots =
            slot_keys_to_missing_slots(ctx.ir, req.snapshot.as_deref().unwrap_or(""), &keys);
        let guarded_ops = silence_reason_guarded_operations(reason).to_vec();
        let uargs = UndeterminedOutcomeArgs {
            command: "plan-obs",
            canonical_args,
            code,
            detail,
            backends_used: vec![BackendKind::HankelRealization],
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            vacuously_true_empty_fiber: false,
            missing_slots,
            next_actions: acts,
            inputs_doc,
            limit_info,
        };
        if code == UndeterminedCode::GuardedOperationRequiresModelCheck {
            return finalize_guarded_undetermined_outcome(
                ctx,
                Some(cache_key),
                uargs,
                guarded_ops,
                req.snapshot.as_deref(),
            );
        }
        return finalize_undetermined_outcome(ctx, Some(cache_key), uargs);
    }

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
    }

    if verdict == Verdict::Refuted && !findings.iter().any(|f| f.severity == Severity::Blocking) {
        findings.push(Finding {
            id: "plan-obs.hankel.synthesis_refuted".to_owned(),
            kind: FindingKind::Counterexample,
            severity: Severity::Blocking,
            code: FindingCode::Domain(archsig_ir::DomainFindingCode::HankelRealizationRefuted),
            title: "trace Hankel synthesis or reevaluation refuted".to_owned(),
            detail: WireJson::obj([("trace", WireJson::Str(trace_id.to_owned()))]),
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
        collect_vexpr_domain(&e.output, &mut lit_q, &mut lit_z, &mut lit_fps);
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

fn collect_vexpr_domain(
    ve: &ValueExpr,
    has_q: &mut bool,
    has_z: &mut bool,
    fps: &mut BTreeSet<BigUint>,
) {
    match &ve.kind {
        ValueExprKind::Int(_) => *has_z = true,
        ValueExprKind::Rat { .. } => *has_q = true,
        ValueExprKind::Fp(fp) => {
            fps.insert(fp.modulus.clone());
        }
        ValueExprKind::Tuple(xs) | ValueExprKind::List(xs) => {
            for x in xs {
                collect_vexpr_domain(x, has_q, has_z, fps);
            }
        }
        ValueExprKind::Annotated { expr, .. } => collect_vexpr_domain(expr, has_q, has_z, fps),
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
    let mut op_first_args: BTreeMap<String, Vec<String>> = BTreeMap::new();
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
            let arg_keys: Vec<String> = st.args.iter().map(value_expr_canonical_key).collect();
            if let Some(prev_args) = op_first_args.get(&st.op) {
                if prev_args != &arg_keys {
                    return Err(format!(
                        "trace `{}` invokes op `{}` with varying step arguments; parameterized step args require separate op symbols",
                        trace.id, st.op
                    ));
                }
            } else {
                op_first_args.insert(st.op.clone(), arg_keys);
            }
        }
        let vec_out = value_expr_to_scalar_vec(&entry.output, domain).ok_or_else(|| {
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

    Ok(BuiltHankel {
        spec: HankelTaskSpec {
            name: format!("hankel_{}", trace.id),
            coeff_domain: domain.clone(),
            unobserved_slots: Vec::new(),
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
