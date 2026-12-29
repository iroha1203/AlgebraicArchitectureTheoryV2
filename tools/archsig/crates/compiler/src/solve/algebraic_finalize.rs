//! `solve_algebraic` の確定結果・診断反証・判定不能理由・多項式補助変換。

use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, actions_for_undetermined, finalize_compute_outcome,
    finalize_interrupted, make_guarded_undetermined_finding, make_resource_limit_finding,
    make_undetermined_finding, map_silence_reason, raw_slots_to_keys, run_shigure_guarded,
    slot_keys_to_missing_slots,
};
use crate::solve::SolveRequest;
use crate::solve::diagnose::{DiagnoseInput, DiagnoseOutcome, diagnose_refuted};
use crate::solve::lower::LoweredSolveProblem;
use crate::solve::restore::{
    rat_slice_to_param_map, restore_and_reeval_candidate, sort_and_reindex_candidates,
};
use archsig_eval::{EvalError, SlotKey, slot_key_to_ir_type};
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    ApplicabilityCheck, BackendKind, EvidenceDoc, Finding, FindingCode, FindingKind, HumanGate,
    MissingSlot, NextAction, ProofScopeKind, ResourceLimitInfo, ResponseEnvelope, Severity,
    SourceLocation, UndeterminedCode, Verdict, WireJson, provenance_to_location,
};
use archsig_shigure::algebra::ExprBindings;
use archsig_shigure::algebra::halfspace::{
    HalfspaceConstraint, HalfspaceOutcome, solve_rational_halfspace,
};
use archsig_shigure::algebra::poly::{AlgebraError, Poly, VarOrder};
use archsig_shigure::algebra::scalar::{FpElem, Rat};
use archsig_shigure::ir::result::SilenceReason;
use archsig_shigure::ir::term::ScalarLit;
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct DomainDispatchCtx<'a> {
    pub(crate) ctx: &'a CompileCtx<'a>,
    pub(crate) prob: &'a LoweredSolveProblem,
    pub(crate) var_order: &'a VarOrder,
    pub(crate) bindings: &'a ExprBindings,
    pub(crate) max_cands: usize,
    pub(crate) req: &'a SolveRequest,
    pub(crate) canon: &'a str,
    pub(crate) cache_key: Option<&'a CommandCacheKey>,
    pub(crate) inputs_doc: WireJson,
}

pub(crate) struct EstablishedArgs {
    pub(crate) backends: Vec<BackendKind>,
    pub(crate) param_sets: Vec<BTreeMap<String, ScalarLit>>,
    pub(crate) has_freedom: bool,
    pub(crate) certs: BTreeMap<String, WireJson>,
    pub(crate) findings: Vec<Finding>,
    pub(crate) summary: String,
}

pub(crate) struct RefutedDiagArgs<'a> {
    pub(crate) backends: Vec<BackendKind>,
    pub(crate) eqs_q: &'a [Poly<Rat>],
    pub(crate) z_affine: Option<(Vec<Vec<BigInt>>, Vec<BigInt>)>,
    pub(crate) has_open_conditions: bool,
    pub(crate) has_ineq: bool,
    pub(crate) certs: BTreeMap<String, WireJson>,
    pub(crate) findings: Vec<Finding>,
    pub(crate) summary: String,
}

pub(crate) struct LowerUndetArgs<'a> {
    pub(crate) ctx: &'a CompileCtx<'a>,
    pub(crate) snap_id: &'a str,
    pub(crate) canon: &'a str,
    pub(crate) cache_key: Option<&'a CommandCacheKey>,
    pub(crate) change_qname: &'a str,
    pub(crate) code: UndeterminedCode,
    pub(crate) limit_info: Option<ResourceLimitInfo>,
    pub(crate) detail: String,
    pub(crate) missing_slots: &'a BTreeSet<SlotKey>,
    pub(crate) locations: Vec<SourceLocation>,
    pub(crate) inputs_doc: WireJson,
}

pub(crate) struct SilenceArgs<'a> {
    pub(crate) ctx: &'a CompileCtx<'a>,
    pub(crate) change_qname: &'a str,
    pub(crate) canon: &'a str,
    pub(crate) cache_key: Option<&'a CommandCacheKey>,
    pub(crate) backends: Vec<BackendKind>,
    pub(crate) code: UndeterminedCode,
    pub(crate) limit_info: Option<ResourceLimitInfo>,
    pub(crate) detail: String,
    pub(crate) acts: Vec<NextAction>,
    pub(crate) inputs_doc: WireJson,
}

pub(crate) fn finalize_candidates_established(
    dctx: &DomainDispatchCtx<'_>,
    args: EstablishedArgs,
) -> IrResultAlias {
    let EstablishedArgs {
        mut backends,
        param_sets,
        has_freedom,
        mut certs,
        mut findings,
        summary,
    } = args;
    let mut restored = Vec::with_capacity(param_sets.len());
    for (i, pmap) in param_sets.iter().enumerate() {
        let cand = match restore_and_reeval_candidate(dctx.ctx, dctx.prob, i, pmap) {
            Ok(c) => c,
            Err(EvalError::Interrupted { signal, detail }) => {
                return finalize_interrupted(
                    dctx.ctx,
                    "solve",
                    dctx.canon,
                    signal,
                    detail,
                    backends,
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
                    backends,
                    EvalUndetArgs {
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
        restored.push(cand);
    }
    sort_and_reindex_candidates(&mut restored);
    let all_ok = !restored.is_empty() && restored.iter().all(|r| r.reeval_ok);
    if !all_ok {
        let reasons: Vec<String> = restored
            .iter()
            .filter(|r| !r.reeval_ok)
            .map(|r| r.detail_msg.clone())
            .collect();
        return finalize_silence(SilenceArgs {
            ctx: dctx.ctx,
            change_qname: &dctx.prob.change_qname,
            canon: dctx.canon,
            cache_key: dctx.cache_key,
            backends,
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            limit_info: None,
            detail: format!(
                "restored candidate failed model reevaluation: {}",
                reasons.join("; ")
            ),
            acts: Vec::new(),
            inputs_doc: dctx.inputs_doc.clone(),
        });
    }
    let candidates: Vec<_> = restored.iter().map(|r| r.entry.clone()).collect();
    let next_actions = if candidates.len() > 1 || has_freedom {
        vec![NextAction::AskHuman {
            gate: HumanGate::ChooseAmongSolutions,
            options: (0..candidates.len()).map(|i| format!("#{i}")).collect(),
            reason: "multiple valid repair candidates exist; choose one to verify or apply"
                .to_owned(),
        }]
    } else {
        Vec::new()
    };

    if dctx.req.is_diagnose()
        && let Err(eval_err) = crate::solve::tower_diag::append_tower_lim1_diagnostics(
            dctx.ctx,
            dctx.prob,
            false,
            &mut backends,
            &mut findings,
            &mut certs,
        )
    {
        return crate::solve::ariadne_finalize::handle_diag_eval_error(dctx, backends, eval_err);
    }
    if dctx.req.is_diagnose()
        && let Err(eval_err) = crate::solve::tor1_diag::append_derived_tor1_diagnostics(
            dctx.ctx,
            dctx.prob,
            &mut backends,
            &mut findings,
            &mut certs,
        )
    {
        return crate::solve::ariadne_finalize::handle_diag_eval_error(dctx, backends, eval_err);
    }
    if dctx.req.is_diagnose()
        && let Err(eval_err) = crate::solve::syzygy_diag::append_linear_syzygy_diagnostics(
            dctx.ctx,
            dctx.prob,
            &mut backends,
            &mut findings,
            &mut certs,
        )
    {
        return crate::solve::ariadne_finalize::handle_diag_eval_error(dctx, backends, eval_err);
    }

    finalize_compute_outcome(
        dctx.ctx,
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
            caveat: "exact algebraic solver with independent model reevaluation".to_owned(),
            applicability_checks: vec![ApplicabilityCheck {
                name: "algebraic_solve_reeval".to_owned(),
                passed: true,
                detail: format!("verified {} candidate(s)", restored.len()),
            }],
            certificates: certs,
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
            inputs_doc: dctx.inputs_doc.clone(),
        },
    )
}

pub(crate) fn finalize_refuted_with_diagnosis(
    dctx: &DomainDispatchCtx<'_>,
    args: RefutedDiagArgs<'_>,
) -> IrResultAlias {
    let RefutedDiagArgs {
        mut backends,
        eqs_q,
        z_affine,
        has_open_conditions,
        has_ineq,
        mut certs,
        mut findings,
        summary,
    } = args;
    let diag = match diagnose_refuted(
        dctx.ctx,
        DiagnoseInput {
            prob: dctx.prob,
            var_order: dctx.var_order,
            eqs_q,
            z_affine,
            has_open_conditions,
            has_ineq,
            explicit_diagnose: dctx.req.is_diagnose(),
        },
    )? {
        DiagnoseOutcome::Done(d) => d,
        DiagnoseOutcome::Interrupted { signal, detail } => {
            if !backends.contains(&BackendKind::Interaction) {
                backends.push(BackendKind::Interaction);
            }
            return finalize_interrupted(
                dctx.ctx,
                "solve",
                dctx.canon,
                signal,
                detail,
                backends,
                dctx.inputs_doc.clone(),
            );
        }
    };
    for b in diag.backends {
        if !backends.contains(&b) {
            backends.push(b);
        }
    }
    findings.extend(diag.findings);
    certs.extend(diag.certificates);

    let mut next_actions = Vec::new();
    if let Some(ch) = dctx
        .ctx
        .ir
        .change_model
        .changes
        .get(&dctx.prob.change_qname)
    {
        match crate::solve::refuted_hints::collect_goal_pre_state_warnings(
            dctx.ctx.ir,
            dctx.ctx.control,
            &dctx.prob.snapshot_id,
            ch,
            &dctx.prob.explicit_bindings,
            Some(dctx.prob),
        ) {
            Ok(warns) => findings.extend(warns),
            Err((sig, detail)) => {
                return crate::shigure_bridge::finalize_interrupted(
                    dctx.ctx,
                    "solve",
                    dctx.canon,
                    sig,
                    detail,
                    backends,
                    dctx.inputs_doc.clone(),
                );
            }
        }
        match crate::solve::refuted_hints::analyze_out_of_scope_subject_violations(
            dctx.ctx,
            &dctx.prob.snapshot_id,
            ch,
            dctx.req,
            &dctx.prob.active_targets,
            &certs,
        ) {
            Ok(Some((oos_finding, oos_actions))) => {
                findings.push(oos_finding);
                next_actions.extend(oos_actions);
            }
            Ok(None) => {}
            Err((sig, detail)) => {
                return crate::shigure_bridge::finalize_interrupted(
                    dctx.ctx,
                    "solve",
                    dctx.canon,
                    sig,
                    detail,
                    backends,
                    dctx.inputs_doc.clone(),
                );
            }
        }
    }
    next_actions.push(NextAction::AskHuman {
        gate: HumanGate::ReviewConstraintsOrScope,
        options: vec!["expand_allow".to_owned(), "review_invariant".to_owned()],
        reason: "no repair satisfies constraints within current allow scope".to_owned(),
    });

    finalize_compute_outcome(
        dctx.ctx,
        dctx.cache_key,
        ComputeOutcomeArgs {
            command: "solve",
            canonical_args: dctx.canon,
            verdict: Verdict::Refuted,
            interrupt_kind: None,
            summary,
            findings,
            candidates: Vec::new(),
            missing_slots: Vec::new(),
            next_actions,
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: backends,
            applicability_satisfied: true,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: true,
            caveat: "exact refutation certificate with automated obstruction diagnosis".to_owned(),
            applicability_checks: Vec::new(),
            certificates: certs,
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
            inputs_doc: dctx.inputs_doc.clone(),
        },
    )
}

pub(crate) fn handle_alg_error(
    dctx: &DomainDispatchCtx<'_>,
    backend: BackendKind,
    err: AlgebraError,
) -> IrResultAlias {
    match err {
        AlgebraError::Cancelled { signal, detail } => finalize_interrupted(
            dctx.ctx,
            "solve",
            dctx.canon,
            signal,
            detail,
            vec![backend],
            dctx.inputs_doc.clone(),
        ),
        AlgebraError::UnobservedDependency { slots } => {
            let missing_slots = raw_slots_to_keys(Some(&dctx.prob.snapshot_id), &slots);
            finalize_eval_undetermined(
                dctx,
                vec![backend],
                EvalUndetArgs {
                    code: UndeterminedCode::UnobservedDependency,
                    limit_info: None,
                    detail: format!("unobserved slots: {}", slots.join(", ")),
                    missing_slots: &missing_slots,
                    guarded_operations: Vec::new(),
                },
            )
        }
        other => {
            let reason = SilenceReason::from_algebra_with(other, |e| {
                SilenceReason::ApplicabilityConditionNotMet {
                    condition: "algebra_solver".to_owned(),
                    detail: e.to_string(),
                }
            });
            finalize_solve_silence_reason(dctx, backend, &reason)
        }
    }
}

/// SHIGURE solver が返した `SilenceReason` を `Undetermined` 封筒へ共通変換する。
pub(crate) fn finalize_solve_silence_reason(
    dctx: &DomainDispatchCtx<'_>,
    backend: BackendKind,
    reason: &SilenceReason,
) -> IrResultAlias {
    let (code, detail, acts) = map_silence_reason(reason);
    let limit_info = crate::shigure_silence::silence_reason_limit_info(reason);
    let missing_slots = raw_slots_to_keys(
        Some(&dctx.prob.snapshot_id),
        crate::shigure_bridge::silence_reason_unobserved_slots(reason),
    );
    let guarded_operations =
        crate::shigure_bridge::silence_reason_guarded_operations(reason).to_vec();
    if code == UndeterminedCode::UnobservedDependency
        || code == UndeterminedCode::GuardedOperationRequiresModelCheck
    {
        return finalize_eval_undetermined(
            dctx,
            vec![backend],
            EvalUndetArgs {
                code,
                limit_info,
                detail,
                missing_slots: &missing_slots,
                guarded_operations,
            },
        );
    }
    finalize_silence(SilenceArgs {
        ctx: dctx.ctx,
        change_qname: &dctx.prob.change_qname,
        canon: dctx.canon,
        cache_key: dctx.cache_key,
        backends: vec![backend],
        code,
        limit_info,
        detail,
        acts,
        inputs_doc: dctx.inputs_doc.clone(),
    })
}

pub(crate) fn finalize_lower_undetermined(args: LowerUndetArgs<'_>) -> IrResultAlias {
    let LowerUndetArgs {
        ctx,
        snap_id,
        canon,
        cache_key,
        change_qname,
        code,
        limit_info,
        detail,
        missing_slots,
        locations,
        inputs_doc,
    } = args;
    let snap = &ctx.ir.object_model.snapshots[snap_id];
    let mslots: Vec<MissingSlot> = missing_slots
        .iter()
        .map(|k| {
            let locs = snap
                .subjects
                .get(&k.subject)
                .and_then(|s| provenance_to_location(&s.provenance))
                .into_iter()
                .collect();
            MissingSlot {
                snapshot: k.snapshot.clone(),
                subject: k.subject.clone(),
                field: k.display_field(),
                field_type: slot_key_to_ir_type(ctx.ir, k),
                suggested_locations: locs,
            }
        })
        .collect();
    let acts = if code == UndeterminedCode::UnobservedDependency {
        vec![NextAction::RunCommand {
            command: "archsig plan-obs --from <handle>".to_owned(),
            reason: "missing slots must be observed before algebraic solving".to_owned(),
        }]
    } else {
        actions_for_undetermined(code, limit_info.as_ref(), &detail)
    };
    let finding = if code == UndeterminedCode::ResourceLimitExceeded
        && let Some(info) = &limit_info
    {
        make_resource_limit_finding("f_sol_lower_undet", detail.clone(), detail.clone(), info)
    } else if code == UndeterminedCode::GuardedOperationRequiresModelCheck {
        make_guarded_undetermined_finding(
            "f_sol_lower_undet",
            detail.clone(),
            detail.clone(),
            crate::shigure_bridge::collect_ir_guarded_operations(ctx.ir),
            Some(snap_id),
        )
    } else {
        let mut extras = vec![("change", WireJson::Str(change_qname.to_owned()))];
        if code == UndeterminedCode::UnobservedDependency || !mslots.is_empty() {
            extras.push((
                "missing_slots",
                WireJson::Arr(
                    crate::shigure_bridge::missing_slot_labels(&mslots)
                        .into_iter()
                        .map(WireJson::Str)
                        .collect(),
                ),
            ));
        }
        Finding {
            id: "f_sol_lower_undet".to_owned(),
            kind: FindingKind::UndeterminedReason,
            severity: Severity::Blocking,
            code: FindingCode::Undetermined(code),
            title: detail.clone(),
            detail: archsig_ir::finding_detail::undetermined_detail_with_extras(
                code,
                detail.clone(),
                &extras,
            ),
            locations,
        }
    };
    finalize_compute_outcome(
        ctx,
        cache_key,
        ComputeOutcomeArgs {
            command: "solve",
            canonical_args: canon,
            verdict: Verdict::Undetermined,
            interrupt_kind: None,
            summary: detail,
            findings: vec![finding],
            candidates: Vec::new(),
            missing_slots: mslots,
            next_actions: acts,
            scope_kind: ProofScopeKind::PartialEvaluation,
            backends_used: vec![BackendKind::ShigureSolve],
            applicability_satisfied: code == UndeterminedCode::UnobservedDependency,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: false,
            caveat: "lowering could not reduce problem into exact solver domain".to_owned(),
            applicability_checks: Vec::new(),
            certificates: BTreeMap::new(),
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
            inputs_doc,
        },
    )
}

pub(crate) struct EvalUndetArgs<'a> {
    pub(crate) code: UndeterminedCode,
    pub(crate) limit_info: Option<ResourceLimitInfo>,
    pub(crate) detail: String,
    pub(crate) missing_slots: &'a BTreeSet<SlotKey>,
    pub(crate) guarded_operations: Vec<String>,
}

pub(crate) fn finalize_eval_undetermined(
    dctx: &DomainDispatchCtx<'_>,
    backends: Vec<BackendKind>,
    args: EvalUndetArgs<'_>,
) -> IrResultAlias {
    let EvalUndetArgs {
        code,
        limit_info,
        detail,
        missing_slots,
        guarded_operations,
    } = args;
    if code == UndeterminedCode::UnobservedDependency {
        let mslots = slot_keys_to_missing_slots(dctx.ctx.ir, &dctx.prob.snapshot_id, missing_slots);
        let acts = if mslots.is_empty() {
            actions_for_undetermined(code, None, &detail)
        } else {
            vec![NextAction::RunCommand {
                command: "archsig plan-obs --from <handle>".to_owned(),
                reason: "missing slots must be observed before algebraic solving".to_owned(),
            }]
        };
        let finding =
            make_undetermined_finding("f_sol_undet", code, detail.clone(), detail.clone(), &mslots);
        return finalize_compute_outcome(
            dctx.ctx,
            dctx.cache_key,
            ComputeOutcomeArgs {
                command: "solve",
                canonical_args: dctx.canon,
                verdict: Verdict::Undetermined,
                interrupt_kind: None,
                summary: detail,
                findings: vec![finding],
                candidates: Vec::new(),
                missing_slots: mslots,
                next_actions: acts,
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                backends_used: backends,
                applicability_satisfied: true,
                bounded: false,
                vacuously_true_empty_fiber: false,
                reevaluation_verified: false,
                caveat: "unobserved slot dependencies prevent exact solving".to_owned(),
                applicability_checks: Vec::new(),
                certificates: BTreeMap::new(),
                reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
                inputs_doc: dctx.inputs_doc.clone(),
            },
        );
    }
    if code == UndeterminedCode::GuardedOperationRequiresModelCheck {
        let acts = actions_for_undetermined(code, None, &detail);
        let finding = make_guarded_undetermined_finding(
            "f_sol_undet",
            detail.clone(),
            detail.clone(),
            guarded_operations,
            Some(&dctx.prob.snapshot_id),
        );
        return finalize_compute_outcome(
            dctx.ctx,
            dctx.cache_key,
            ComputeOutcomeArgs {
                command: "solve",
                canonical_args: dctx.canon,
                verdict: Verdict::Undetermined,
                interrupt_kind: None,
                summary: detail,
                findings: vec![finding],
                candidates: Vec::new(),
                missing_slots: Vec::new(),
                next_actions: acts,
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                backends_used: backends,
                applicability_satisfied: false,
                bounded: false,
                vacuously_true_empty_fiber: false,
                reevaluation_verified: false,
                caveat: "guarded operations require bounded model check".to_owned(),
                applicability_checks: Vec::new(),
                certificates: BTreeMap::new(),
                reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
                inputs_doc: dctx.inputs_doc.clone(),
            },
        );
    }
    let acts = actions_for_undetermined(code, limit_info.as_ref(), &detail);
    finalize_silence(SilenceArgs {
        ctx: dctx.ctx,
        change_qname: &dctx.prob.change_qname,
        canon: dctx.canon,
        cache_key: dctx.cache_key,
        backends,
        code,
        limit_info,
        detail,
        acts,
        inputs_doc: dctx.inputs_doc.clone(),
    })
}

pub(crate) fn finalize_silence(args: SilenceArgs<'_>) -> IrResultAlias {
    let SilenceArgs {
        ctx,
        change_qname,
        canon,
        cache_key,
        backends,
        code,
        limit_info,
        detail,
        acts,
        inputs_doc,
    } = args;
    let acts = if acts.is_empty() {
        actions_for_undetermined(code, limit_info.as_ref(), &detail)
    } else {
        acts
    };
    let finding = if code == UndeterminedCode::ResourceLimitExceeded
        && let Some(info) = &limit_info
    {
        make_resource_limit_finding("f_sol_undet", detail.clone(), detail.clone(), info)
    } else if code == UndeterminedCode::UnobservedDependency {
        Finding {
            id: "f_sol_undet".to_owned(),
            kind: FindingKind::UndeterminedReason,
            severity: Severity::Blocking,
            code: FindingCode::Undetermined(code),
            title: detail.clone(),
            detail: archsig_ir::finding_detail::unobserved_dependency_detail(
                detail.clone(),
                Vec::new(),
                &[("change", WireJson::Str(change_qname.to_owned()))],
            ),
            locations: Vec::new(),
        }
    } else if code == UndeterminedCode::GuardedOperationRequiresModelCheck {
        make_guarded_undetermined_finding(
            "f_sol_undet",
            detail.clone(),
            detail.clone(),
            crate::shigure_bridge::collect_ir_guarded_operations(ctx.ir),
            None,
        )
    } else {
        Finding {
            id: "f_sol_undet".to_owned(),
            kind: FindingKind::UndeterminedReason,
            severity: Severity::Blocking,
            code: FindingCode::Undetermined(code),
            title: detail.clone(),
            detail: archsig_ir::finding_detail::undetermined_detail_with_extras(
                code,
                detail.clone(),
                &[("change", WireJson::Str(change_qname.to_owned()))],
            ),
            locations: Vec::new(),
        }
    };
    finalize_compute_outcome(
        ctx,
        cache_key,
        ComputeOutcomeArgs {
            command: "solve",
            canonical_args: canon,
            verdict: Verdict::Undetermined,
            interrupt_kind: None,
            summary: detail,
            findings: vec![finding],
            candidates: Vec::new(),
            missing_slots: Vec::new(),
            next_actions: acts,
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: backends,
            applicability_satisfied: false,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: false,
            caveat: "undetermined under strict scope discipline".to_owned(),
            applicability_checks: Vec::new(),
            certificates: BTreeMap::new(),
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
            inputs_doc,
        },
    )
}

pub(crate) fn algebra_err_to_eval_err_in_snapshot(
    snap_id: Option<&str>,
    err: AlgebraError,
) -> EvalError {
    match err {
        AlgebraError::Cancelled { signal, detail } => EvalError::interrupted(signal, detail),
        AlgebraError::ResourceLimitExceeded {
            limit_name,
            limit,
            observed,
            detail,
        } => EvalError::resource_limit(ResourceLimitInfo::new(limit_name, limit, observed), detail),
        AlgebraError::UnobservedDependency { slots } => EvalError::undetermined_with_missing(
            UndeterminedCode::UnobservedDependency,
            format!("unobserved slots: {}", slots.join(", ")),
            raw_slots_to_keys(snap_id, &slots),
        ),
        AlgebraError::DomainMismatch { expected, actual } => EvalError::undetermined(
            UndeterminedCode::UnsupportedCoeffRing,
            format!("coefficient domain mismatch: expected {expected}, got {actual}"),
        ),
        AlgebraError::InvalidPrimeModulus { modulus } => EvalError::undetermined(
            UndeterminedCode::UnsupportedCoeffRing,
            format!("invalid prime modulus Fp({modulus})"),
        ),
        other => EvalError::undetermined(
            UndeterminedCode::ApplicabilityConditionNotMet,
            other.to_string(),
        ),
    }
}

pub(crate) fn algebra_err_to_eval_err(err: AlgebraError) -> EvalError {
    algebra_err_to_eval_err_in_snapshot(None, err)
}

pub(crate) fn lift_poly_z_to_q(poly: &Poly<BigInt>) -> Poly<Rat> {
    let mut out = Poly::zero(poly.num_vars(), Rat::zero());
    for (mono, coeff) in poly.terms() {
        out.add_term(mono.clone(), Rat::from_int(coeff.clone()));
    }
    out
}

pub(crate) fn snf_empty_witness_json(
    row_certificate: &[BigInt],
    divisor: Option<&BigInt>,
    rhs_value: &BigInt,
    verified: bool,
) -> WireJson {
    WireJson::obj([
        ("kind", WireJson::Str("snf_z_inconsistent".to_owned())),
        (
            "row_certificate",
            WireJson::Arr(
                row_certificate
                    .iter()
                    .map(|v| WireJson::Str(v.to_string()))
                    .collect(),
            ),
        ),
        (
            "divisor",
            divisor.map_or(WireJson::Null, |d| WireJson::Str(d.to_string())),
        ),
        ("rhs_value", WireJson::Str(rhs_value.to_string())),
        ("verified", WireJson::Bool(verified)),
    ])
}

type IrResultAlias = archsig_ir::IrResult<(ResponseEnvelope, EvidenceDoc)>;
type ZPolyPair = (Vec<Poly<BigInt>>, Vec<Poly<BigInt>>);
type QPolyTriple = (Vec<Poly<Rat>>, Vec<Poly<Rat>>, Vec<Poly<Rat>>);
type FpPolyPair = (Vec<Poly<FpElem>>, Vec<Poly<FpElem>>);

pub(crate) fn expand_z_polys(
    ctx: &CompileCtx<'_>,
    prob: &LoweredSolveProblem,
    bindings: &ExprBindings,
) -> Result<ZPolyPair, EvalError> {
    run_shigure_guarded(ctx.ir, ctx.control, || {
        let mut eqs = Vec::with_capacity(prob.equalities.len());
        for c in &prob.equalities {
            eqs.push(Poly::from_expr_z(&c.poly, bindings)?);
        }
        let mut invs = Vec::with_capacity(prob.invertibles.len());
        for c in &prob.invertibles {
            invs.push(Poly::from_expr_z(&c.poly, bindings)?);
        }
        Ok::<_, AlgebraError>((eqs, invs))
    })?
    .map_err(|e| algebra_err_to_eval_err_in_snapshot(Some(&prob.snapshot_id), e))
}

pub(crate) fn expand_q_polys(
    ctx: &CompileCtx<'_>,
    prob: &LoweredSolveProblem,
    bindings: &ExprBindings,
) -> Result<QPolyTriple, EvalError> {
    run_shigure_guarded(ctx.ir, ctx.control, || {
        let mut eqs = Vec::with_capacity(prob.equalities.len());
        for c in &prob.equalities {
            eqs.push(Poly::from_expr_q(&c.poly, bindings)?);
        }
        let mut ineqs = Vec::with_capacity(prob.inequalities_le_zero.len());
        for c in &prob.inequalities_le_zero {
            ineqs.push(Poly::from_expr_q(&c.poly, bindings)?);
        }
        let mut invs = Vec::with_capacity(prob.invertibles.len());
        for c in &prob.invertibles {
            invs.push(Poly::from_expr_q(&c.poly, bindings)?);
        }
        Ok::<_, AlgebraError>((eqs, ineqs, invs))
    })?
    .map_err(|e| algebra_err_to_eval_err_in_snapshot(Some(&prob.snapshot_id), e))
}

pub(crate) fn expand_fp_polys(
    ctx: &CompileCtx<'_>,
    prob: &LoweredSolveProblem,
    bindings: &ExprBindings,
    modulus: &num_bigint::BigUint,
) -> Result<FpPolyPair, EvalError> {
    run_shigure_guarded(ctx.ir, ctx.control, || {
        let mut eqs = Vec::with_capacity(prob.equalities.len());
        for c in &prob.equalities {
            eqs.push(Poly::from_expr_fp(&c.poly, bindings, modulus)?);
        }
        let mut invs = Vec::with_capacity(prob.invertibles.len());
        for c in &prob.invertibles {
            invs.push(Poly::from_expr_fp(&c.poly, bindings, modulus)?);
        }
        Ok::<_, AlgebraError>((eqs, invs))
    })?
    .map_err(|e| algebra_err_to_eval_err_in_snapshot(Some(&prob.snapshot_id), e))
}

pub(crate) fn solve_q_halfspace(
    dctx: &DomainDispatchCtx<'_>,
    eqs_q: &[Poly<Rat>],
    ineqs_q: &[Poly<Rat>],
) -> IrResultAlias {
    let n = dctx.var_order.len();
    let mut eq_rows = Vec::with_capacity(eqs_q.len());
    for (idx, p) in eqs_q.iter().enumerate() {
        let Some((coeffs, rhs)) = p.try_affine_row(n) else {
            return finalize_silence(SilenceArgs {
                ctx: dctx.ctx,
                change_qname: &dctx.prob.change_qname,
                canon: dctx.canon,
                cache_key: dctx.cache_key,
                backends: vec![BackendKind::RationalHalfspace],
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: "non-affine polynomial rejected by rational halfspace solver".to_owned(),
                acts: Vec::new(),
                inputs_doc: dctx.inputs_doc.clone(),
            });
        };
        let label = dctx
            .prob
            .equalities
            .get(idx)
            .map_or_else(|| format!("eq_{idx}"), |c| c.label.clone());
        eq_rows.push(HalfspaceConstraint {
            label,
            coeffs,
            rhs,
            strict: false,
        });
    }
    let mut ineq_rows = Vec::with_capacity(ineqs_q.len());
    for (idx, p) in ineqs_q.iter().enumerate() {
        let Some((coeffs, rhs)) = p.try_affine_row(n) else {
            return finalize_silence(SilenceArgs {
                ctx: dctx.ctx,
                change_qname: &dctx.prob.change_qname,
                canon: dctx.canon,
                cache_key: dctx.cache_key,
                backends: vec![BackendKind::RationalHalfspace],
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: "non-affine inequality polynomial rejected by rational halfspace solver"
                    .to_owned(),
                acts: Vec::new(),
                inputs_doc: dctx.inputs_doc.clone(),
            });
        };
        let (label, strict) = dctx.prob.inequalities_le_zero.get(idx).map_or_else(
            || (format!("ineq_{idx}"), false),
            |c| (c.label.clone(), c.strict),
        );
        ineq_rows.push(HalfspaceConstraint {
            label,
            coeffs,
            rhs,
            strict,
        });
    }

    match solve_rational_halfspace(
        n,
        &eq_rows,
        &ineq_rows,
        dctx.max_cands,
        &dctx.ctx.ir.limits,
        dctx.ctx.control,
    ) {
        Err(AlgebraError::Cancelled { signal, detail }) => finalize_interrupted(
            dctx.ctx,
            "solve",
            dctx.canon,
            signal,
            detail,
            vec![BackendKind::RationalHalfspace],
            dctx.inputs_doc.clone(),
        ),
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
            let acts = actions_for_undetermined(code, limit_info.as_ref(), &detail);
            finalize_silence(SilenceArgs {
                ctx: dctx.ctx,
                change_qname: &dctx.prob.change_qname,
                canon: dctx.canon,
                cache_key: dctx.cache_key,
                backends: vec![BackendKind::RationalHalfspace],
                code,
                limit_info,
                detail,
                acts,
                inputs_doc: dctx.inputs_doc.clone(),
            })
        }
        Ok(HalfspaceOutcome::Feasible {
            points,
            has_freedom,
            verified,
        }) => {
            let param_sets: Vec<_> = points
                .iter()
                .map(|p| rat_slice_to_param_map(dctx.var_order.vars(), p))
                .collect();
            let mut certs = BTreeMap::new();
            certs.insert(
                "rational_halfspace".to_owned(),
                WireJson::obj([
                    ("feasible", WireJson::Bool(true)),
                    ("has_freedom", WireJson::Bool(has_freedom)),
                    ("verified", WireJson::Bool(verified)),
                ]),
            );
            finalize_candidates_established(
                dctx,
                EstablishedArgs {
                    backends: vec![BackendKind::RationalHalfspace],
                    param_sets,
                    has_freedom,
                    certs,
                    findings: Vec::new(),
                    summary: format!(
                        "{}: rational halfspace repair feasible ({} candidate(s))",
                        dctx.prob.change_qname,
                        points.len()
                    ),
                },
            )
        }
        Ok(HalfspaceOutcome::Infeasible { certificate }) => {
            let mut certs = BTreeMap::new();
            let farkas_wire = WireJson::obj([
                (
                    "eq_multipliers",
                    WireJson::Arr(
                        certificate
                            .eq_multipliers
                            .iter()
                            .map(|(l, m)| {
                                WireJson::obj([
                                    ("constraint", WireJson::Str(l.clone())),
                                    ("multiplier", WireJson::Str(m.to_string())),
                                ])
                            })
                            .collect(),
                    ),
                ),
                (
                    "ineq_multipliers",
                    WireJson::Arr(
                        certificate
                            .ineq_multipliers
                            .iter()
                            .map(|(l, m)| {
                                WireJson::obj([
                                    ("constraint", WireJson::Str(l.clone())),
                                    ("multiplier", WireJson::Str(m.to_string())),
                                ])
                            })
                            .collect(),
                    ),
                ),
                ("rhs_sum", WireJson::Str(certificate.rhs_sum.to_string())),
                (
                    "iis_constraints",
                    WireJson::Arr(
                        certificate
                            .iis_labels
                            .iter()
                            .cloned()
                            .map(WireJson::Str)
                            .collect(),
                    ),
                ),
                ("verified", WireJson::Bool(certificate.verified)),
            ]);
            certs.insert("empty_witness".to_owned(), farkas_wire.clone());
            certs.insert("farkas_iis".to_owned(), farkas_wire.clone());
            let extra_findings = vec![Finding {
                id: "f_farkas".to_owned(),
                kind: FindingKind::Obstruction,
                severity: Severity::Blocking,
                code: FindingCode::Domain(archsig_ir::DomainFindingCode::FarkasHalfspaceInfeasible),
                title: format!(
                    "有理半空間制約は矛盾しています（IIS: {}）",
                    certificate.iis_labels.join(", ")
                ),
                detail: farkas_wire,
                locations: Vec::new(),
            }];
            finalize_refuted_with_diagnosis(
                dctx,
                RefutedDiagArgs {
                    backends: vec![BackendKind::RationalHalfspace],
                    eqs_q,
                    z_affine: None,
                    has_open_conditions: false,
                    has_ineq: true,
                    certs,
                    findings: extra_findings,
                    summary: format!(
                        "{}: no rational halfspace solution exists (Farkas verified={})",
                        dctx.prob.change_qname, certificate.verified
                    ),
                },
            )
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use archsig_ir::finding_detail::validate_finding_detail;

    #[test]
    fn algebra_err_and_guarded_unobserved_findings_validate_cleanly() {
        let ev_unobs = algebra_err_to_eval_err_in_snapshot(
            Some("v1"),
            AlgebraError::UnobservedDependency {
                slots: vec!["e1.x".to_owned()],
            },
        );
        assert!(matches!(
            ev_unobs,
            EvalError::Undetermined {
                code: UndeterminedCode::UnobservedDependency,
                ref missing_slots,
                ..
            } if missing_slots.contains(&SlotKey::new("v1", "e1", "x"))
        ));

        let ev_mod = algebra_err_to_eval_err(AlgebraError::InvalidPrimeModulus {
            modulus: 4u32.into(),
        });
        assert!(matches!(
            ev_mod,
            EvalError::Undetermined {
                code: UndeterminedCode::UnsupportedCoeffRing,
                ..
            }
        ));

        let f_guarded = make_undetermined_finding(
            "f_guarded",
            UndeterminedCode::GuardedOperationRequiresModelCheck,
            "guarded ops required",
            "guarded ops required",
            &[],
        );
        validate_finding_detail(&f_guarded).expect("guarded finding detail must pass schema");

        let f_unobs = make_undetermined_finding(
            "f_unobs",
            UndeterminedCode::UnobservedDependency,
            "unobserved slots required",
            "unobserved slots required",
            &[],
        );
        validate_finding_detail(&f_unobs).expect("unobserved finding detail must pass schema");

        let parsed = raw_slots_to_keys(
            Some("v_fallback"),
            ["v1.e1.x", "e2.y", "e3.m[a.b]", "v2.e4.m[k1.k2]"],
        );
        assert!(parsed.contains(&SlotKey::new("v1", "e1", "x")));
        assert!(parsed.contains(&SlotKey::new("v_fallback", "e2", "y")));
        assert!(parsed.contains(&SlotKey::with_map_key("v_fallback", "e3", "m", "a.b")));
        assert!(parsed.contains(&SlotKey::with_map_key("v2", "e4", "m", "k1.k2")));
    }
}
