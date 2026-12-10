//! Stage B-4 `plan-obs --interpretation`: 複数解釈族の頑健判定・Chevalley 四分類・追加観測最小集合・適応観測木。

use crate::plan_obs::PlanObsRequest;
use crate::plan_obs::interp_lower::{
    BuildFamilyInput, InterpLowerStop, build_interp_family_spec, infer_interp_coeff_domain,
    resolve_interp_targets,
};
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, EvalErrorHandleArgs, UndeterminedOutcomeArgs, eval_err_to_ir,
    finalize_compute_outcome, finalize_interrupted, finalize_undetermined_outcome,
    handle_eval_err_or_undet, handle_eval_error, map_shigure_verdict, run_shigure_guarded,
    run_shigure_validated, shigure_checks_to_ir, slot_keys_to_missing_slots,
};
use archsig_ir::model::FieldState;
use archsig_ir::provenance::provenance_to_location;
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, Finding, FindingCode, FindingKind, HumanGate,
    IrError, IrResult, NextAction, ProofScopeKind, ResponseEnvelope, Severity, SourceLocation,
    UndeterminedCode, Verdict, WireJson, resolve_named_decl,
};
use archsig_shigure::ir::change::PointDomain;
use archsig_shigure::ir::observation::{CheckedObservationTask, ObservationTaskSpec};
use archsig_shigure::ir::repair_obs::{AdaptiveSpec, CheckedRepairObsTask, RepairObsTaskSpec};
use archsig_shigure::ir::robustness::{
    CheckedChevalleyTask, CheckedRobustnessTask, ChevalleyTaskSpec, RobustnessTaskSpec,
};
use archsig_shigure::ir::term::CoeffDomain;
use archsig_shigure::solver::{
    solve_chevalley_task, solve_observation_task, solve_repair_obs_task, solve_robustness_task,
};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) fn run_plan_obs_interpretation(
    ctx: &CompileCtx<'_>,
    req: &PlanObsRequest,
    cache_key: &CommandCacheKey,
    canonical_args: &str,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let interp_id = req.interpretation.as_deref().ok_or_else(|| {
        IrError::usage(
            "missing_interpretation",
            "`plan-obs --interpretation` requires an interpretation ID",
        )
    })?;
    let interp = ctx
        .ir
        .candidate_family
        .interpretations
        .get(interp_id)
        .ok_or_else(|| {
            IrError::usage(
                "unknown_interpretation",
                format!("interpretation `{interp_id}` not found"),
            )
        })?;
    let change_decl = match &req.change {
        Some(c) => Some(resolve_named_decl(&ctx.ir.change_model.changes, c, "change")?.1),
        None => None,
    };
    let snap_id = req.snapshot.as_deref().unwrap_or(&interp.on_snapshot);
    let inputs_doc = WireJson::obj([
        ("interpretation", WireJson::Str(interp_id.to_owned())),
        ("snapshot", WireJson::Str(snap_id.to_owned())),
        ("adaptive", WireJson::Bool(req.adaptive)),
        (
            "change",
            req.change
                .as_ref()
                .map_or(WireJson::Null, |c| WireJson::Str(c.clone())),
        ),
    ]);

    if interp.branches.is_empty() {
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "plan-obs",
                canonical_args,
                code: UndeterminedCode::EmptyInterpretationFiber,
                detail: format!("interpretation `{interp_id}` has an empty fiber (0 branches)"),
                backends_used: vec![BackendKind::Robustness],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: true,
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
                limit_info: None,
            },
        );
    }

    let snap = ctx.ir.object_model.snapshots.get(snap_id).ok_or_else(|| {
        IrError::usage("unknown_snapshot", format!("snapshot `{snap_id}` missing"))
    })?;
    let mut interp_locs: Vec<SourceLocation> = Vec::new();
    for (_, p) in &interp.branch_origins {
        if let Some(loc) = provenance_to_location(p)
            && !interp_locs.contains(&loc)
        {
            interp_locs.push(loc);
        }
    }
    if interp_locs.is_empty()
        && let Some(loc) = provenance_to_location(&snap.provenance)
    {
        interp_locs.push(loc);
    }

    let target_invs = resolve_interp_targets(ctx.ir, req)?;
    if target_invs.is_empty()
        && let Some(res) =
            crate::plan_obs::spectral_monodromy::try_run_standalone_interpretation_monodromy(
                ctx,
                &crate::plan_obs::spectral_monodromy::StandaloneMonodromyArgs {
                    cache_key,
                    canonical_args,
                    interp_id,
                    interp,
                    snap,
                    inputs_doc: &inputs_doc,
                },
            )?
    {
        return Ok(res);
    }

    let coeff_domain = match infer_interp_coeff_domain(ctx.ir, snap, interp, &target_invs) {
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
                    backends_used: vec![BackendKind::Robustness],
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
    let point_domain = match &coeff_domain {
        CoeffDomain::Z => PointDomain::IntegerPoints,
        CoeffDomain::Q => PointDomain::RationalPoints,
        CoeffDomain::Fp(p) => PointDomain::FiniteFieldPoints(p.clone()),
    };
    let built = match build_interp_family_spec(&BuildFamilyInput {
        ir: ctx.ir,
        control: ctx.control,
        interp,
        snap_id,
        snap,
        domain: &coeff_domain,
        target_invs: &target_invs,
        change: change_decl,
    }) {
        Ok(b) => b,
        Err(InterpLowerStop::EmptyFiber(detail)) => {
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "plan-obs",
                    canonical_args,
                    code: UndeterminedCode::EmptyInterpretationFiber,
                    detail,
                    backends_used: vec![BackendKind::Robustness],
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    vacuously_true_empty_fiber: true,
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                    limit_info: None,
                },
            );
        }
        Err(InterpLowerStop::Undetermined {
            code,
            limit_info,
            missing_slots,
            detail,
        }) => {
            let slots = slot_keys_to_missing_slots(ctx.ir, snap_id, &missing_slots);
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "plan-obs",
                    canonical_args,
                    code,
                    detail,
                    backends_used: vec![BackendKind::Robustness],
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    vacuously_true_empty_fiber: code == UndeterminedCode::EmptyInterpretationFiber,
                    missing_slots: slots,
                    next_actions: Vec::new(),
                    inputs_doc,
                    limit_info,
                },
            );
        }
        Err(InterpLowerStop::Interrupted(err)) => {
            return handle_eval_error(
                ctx,
                EvalErrorHandleArgs {
                    command: "plan-obs",
                    canonical_args,
                    cache_key: Some(cache_key),
                    snap_id: Some(snap_id),
                    backends_used: vec![BackendKind::Robustness],
                    inputs_doc,
                },
                err,
            );
        }
    };

    if built.empty_fiber {
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "plan-obs",
                canonical_args,
                code: UndeterminedCode::EmptyInterpretationFiber,
                detail: format!("interpretation `{interp_id}` has an empty fiber"),
                backends_used: vec![BackendKind::Robustness],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: true,
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
                limit_info: None,
            },
        );
    }

    let family = built.family;
    let base_value = built.base_value;
    let obs_decls = built.obs_decls;
    let provenance = built.provenance;
    let is_polynomial_scheme = built.is_polynomial_scheme;
    let rob_point_domain =
        if is_polynomial_scheme && matches!(coeff_domain, CoeffDomain::Q | CoeffDomain::Z) {
            PointDomain::AlgebraicClosure
        } else {
            point_domain.clone()
        };

    let rob_spec = RobustnessTaskSpec {
        name: format!("robustness_{interp_id}"),
        family: family.clone(),
        point_domain: rob_point_domain.clone(),
        base_value: base_value.clone(),
        designated_candidate: None,
        check_universal_ring: false,
        fine_base_value: None,
        provenance: provenance.clone(),
    };
    let checked_rob =
        match run_shigure_validated(ctx.ir, ctx.control, "robustness_validation", || {
            CheckedRobustnessTask::validate(rob_spec)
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
                        detail: format!("robustness task validation failed: {detail}"),
                        backends_used: vec![BackendKind::Robustness],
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
                    vec![BackendKind::Robustness],
                    inputs_doc,
                    e,
                );
            }
        };

    let rob_out =
        match run_shigure_guarded(ctx.ir, ctx.control, || solve_robustness_task(&checked_rob)) {
            Ok(o) => o,
            Err(archsig_eval::EvalError::Interrupted { signal, detail }) => {
                return finalize_interrupted(
                    ctx,
                    "plan-obs",
                    canonical_args,
                    signal,
                    detail,
                    vec![BackendKind::Robustness],
                    inputs_doc,
                );
            }
            Err(e) => return Err(eval_err_to_ir(e)),
        };

    if let archsig_shigure::ir::result::Verdict::Undetermined(reason) = &rob_out.verdict {
        return crate::shigure_bridge::finalize_shigure_undetermined(
            ctx,
            crate::shigure_bridge::ShigureUndetArgs {
                command: "plan-obs",
                canonical_args,
                cache_key: Some(cache_key),
                snap_id: Some(snap_id),
                backends_used: vec![BackendKind::Robustness],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                extra_missing_slots: Vec::new(),
                extra_next_actions: Vec::new(),
                inputs_doc,
            },
            reason,
        );
    }

    if rob_out
        .robustness()
        .as_ref()
        .is_some_and(|r| !r.fiber_non_empty.non_empty)
    {
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "plan-obs",
                canonical_args,
                code: UndeterminedCode::EmptyInterpretationFiber,
                detail: format!(
                    "interpretation `{interp_id}` fiber over snapshot `{snap_id}` is empty"
                ),
                backends_used: vec![BackendKind::Robustness],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: true,
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
                limit_info: None,
            },
        );
    }

    let mut backends_used = vec![BackendKind::Robustness];
    let mut certificates = BTreeMap::new();
    let mut app_checks = shigure_checks_to_ir(&rob_out.applicability);
    if let Some(rd) = &rob_out.robustness() {
        certificates.insert("robustness".to_owned(), rd.to_json());
    }

    if matches!(coeff_domain, CoeffDomain::Q | CoeffDomain::Z) {
        let chev_spec = ChevalleyTaskSpec {
            name: format!("chevalley_{interp_id}"),
            family: family.clone(),
            point_domain: PointDomain::AlgebraicClosure,
            base_value: Some(base_value.clone()),
            designated_candidate: None,
            rational_fiber_probes: Vec::new(),
            check_global_regular_section: false,
            check_universal_ring: false,
            provenance: provenance.clone(),
        };
        let checked_chev =
            match run_shigure_validated(ctx.ir, ctx.control, "chevalley_validation", || {
                CheckedChevalleyTask::validate(chev_spec)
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
                            detail: format!("chevalley task validation failed: {detail}"),
                            backends_used,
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
                        backends_used,
                        inputs_doc,
                        e,
                    );
                }
            };
        let co = match run_shigure_guarded(ctx.ir, ctx.control, || {
            solve_chevalley_task(&checked_chev)
        }) {
            Ok(o) => o,
            Err(archsig_eval::EvalError::Interrupted { signal, detail }) => {
                return finalize_interrupted(
                    ctx,
                    "plan-obs",
                    canonical_args,
                    signal,
                    detail,
                    backends_used,
                    inputs_doc,
                );
            }
            Err(e) => return Err(eval_err_to_ir(e)),
        };
        backends_used.push(BackendKind::Chevalley);
        app_checks.extend(shigure_checks_to_ir(&co.applicability));
        if let archsig_shigure::ir::result::Verdict::Undetermined(reason) = &co.verdict {
            return crate::shigure_bridge::finalize_shigure_undetermined(
                ctx,
                crate::shigure_bridge::ShigureUndetArgs {
                    command: "plan-obs",
                    canonical_args,
                    cache_key: Some(cache_key),
                    snap_id: Some(snap_id),
                    backends_used,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    extra_missing_slots: Vec::new(),
                    extra_next_actions: Vec::new(),
                    inputs_doc,
                },
                reason,
            );
        }
        if let Some(cd) = &co.chevalley() {
            certificates.insert("chevalley".to_owned(), cd.to_json());
        }
    }

    let obs_spec = ObservationTaskSpec {
        name: format!("observations_{interp_id}"),
        family,
        point_domain: rob_point_domain.clone(),
        base_value,
        observations: obs_decls,
        law_readout: None,
        provenance: provenance.clone(),
    };
    let checked_obs =
        match run_shigure_validated(ctx.ir, ctx.control, "observation_validation", || {
            CheckedObservationTask::validate(obs_spec)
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
                        detail: format!("observation task validation failed: {detail}"),
                        backends_used,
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
                    backends_used,
                    inputs_doc,
                    e,
                );
            }
        };

    let obs_out =
        match run_shigure_guarded(ctx.ir, ctx.control, || solve_observation_task(&checked_obs)) {
            Ok(o) => o,
            Err(archsig_eval::EvalError::Interrupted { signal, detail }) => {
                return finalize_interrupted(
                    ctx,
                    "plan-obs",
                    canonical_args,
                    signal,
                    detail,
                    backends_used,
                    inputs_doc,
                );
            }
            Err(e) => return Err(eval_err_to_ir(e)),
        };

    let mut findings = Vec::new();
    let mut candidates = Vec::new();
    let mut next_actions = Vec::new();

    let skip_non_finite_obs = is_polynomial_scheme
        && !req.adaptive
        && matches!(
            &obs_out.verdict,
            archsig_shigure::ir::result::Verdict::Undetermined(
                archsig_shigure::ir::result::SilenceReason::FiniteEnumerationOutOfScope { .. }
            )
        );

    let obs_enumerated;
    if skip_non_finite_obs {
        obs_enumerated = false;
        findings.push(Finding {
            id: "plan-obs.interp.observations_non_finite".to_owned(),
            kind: FindingKind::VisibilityGap,
            severity: Severity::Info,
            code: FindingCode::Domain(archsig_ir::DomainFindingCode::ObservationsNonFiniteScheme),
            title: "finite observation enumeration skipped for positive-dimensional parametric scheme; exact symbolic robustness and Chevalley 4-region classification computed over algebraic closure".to_owned(),
            detail: WireJson::obj([(
                "point_domain",
                WireJson::Str("algebraic_closure".to_owned()),
            )]),
            locations: interp_locs.clone(),
        });
    } else {
        obs_enumerated = true;
        backends_used.push(BackendKind::Observations);
        app_checks.extend(shigure_checks_to_ir(&obs_out.applicability));

        if let Some(od) = &obs_out.observations() {
            certificates.insert("observations".to_owned(), od.to_json());
            for (i, pair) in od.distinguishing_pairs.iter().enumerate() {
                findings.push(Finding {
                    id: format!("plan-obs.interp.pair.{i}"),
                    kind: FindingKind::VisibilityGap,
                    severity: Severity::Warning,
                    code: FindingCode::Domain(
                        archsig_ir::DomainFindingCode::InterpretationBranchAmbiguity,
                    ),
                    title: format!(
                        "interpretation ambiguity pair #{i} (separating: {})",
                        pair.separating_observations.join(", ")
                    ),
                    detail: pair.to_json(),
                    locations: interp_locs.clone(),
                });
            }
            let mut seen_rec_obs: BTreeSet<(String, String)> = BTreeSet::new();
            let mut seen_view_obs: BTreeSet<String> = BTreeSet::new();
            for set in &od.minimal_sufficient_sets {
                candidates.push(CandidateEntry {
                    index: candidates.len(),
                    kind: "minimal_observation_set".to_owned(),
                    label: set.observations.join(", "),
                    cost: set.total_cost.clone(),
                    payload: set.to_json(),
                });
                for slot in &set.observations {
                    if let Some(rest) = slot.strip_prefix("view:") {
                        if let Some((view_qname, subj_id)) = rest.rsplit_once(':') {
                            let mut expanded = false;
                            if let (Some(view), Some(subj)) = (
                                ctx.ir.visibility_cover.views.get(view_qname),
                                snap.subjects.get(subj_id),
                            ) {
                                for (_tq, fname) in &view.support_fields {
                                    if subj.fields.get(fname).is_some_and(FieldState::is_missing) {
                                        expanded = true;
                                        if seen_rec_obs.insert((subj_id.to_owned(), fname.clone()))
                                        {
                                            let sugg_locs: Vec<SourceLocation> =
                                                provenance_to_location(&subj.provenance)
                                                    .into_iter()
                                                    .collect();
                                            next_actions.push(NextAction::RecordObservation {
                                                snapshot: snap_id.to_owned(),
                                                subject: subj_id.to_owned(),
                                                field: fname.clone(),
                                                suggested_locations: sugg_locs,
                                                reason: format!(
                                                    "record `{subj_id}.{fname}` supporting view `{view_qname}` to distinguish interpretation `{interp_id}` branches"
                                                ),
                                            });
                                        }
                                    }
                                }
                            }
                            if !expanded && seen_view_obs.insert(slot.clone()) {
                                next_actions.push(NextAction::AskHuman {
                                    gate: HumanGate::ConfirmObservation,
                                    options: vec![slot.clone()],
                                    reason: format!(
                                        "observe view `{view_qname}` on `{subj_id}` to distinguish interpretation `{interp_id}` branches"
                                    ),
                                });
                            }
                        } else if seen_view_obs.insert(slot.clone()) {
                            next_actions.push(NextAction::AskHuman {
                                gate: HumanGate::ConfirmObservation,
                                options: vec![slot.clone()],
                                reason: format!(
                                    "observe view `{slot}` to distinguish interpretation `{interp_id}` branches"
                                ),
                            });
                        }
                    } else {
                        for key in
                            crate::shigure_bridge::raw_slots_to_keys(Some(snap_id), [slot.as_str()])
                        {
                            let fld = key.display_field();
                            if !key.subject.is_empty()
                                && seen_rec_obs.insert((key.subject.clone(), fld.clone()))
                            {
                                let sugg_locs: Vec<SourceLocation> = snap
                                    .subjects
                                    .get(&key.subject)
                                    .and_then(|s| provenance_to_location(&s.provenance))
                                    .into_iter()
                                    .collect();
                                next_actions.push(NextAction::RecordObservation {
                                    snapshot: key.snapshot,
                                    subject: key.subject,
                                    field: fld,
                                    suggested_locations: sugg_locs,
                                    reason: format!(
                                        "distinguish interpretation `{interp_id}` branches via `{slot}`"
                                    ),
                                });
                            }
                        }
                    }
                }
            }
        }

        if let archsig_shigure::ir::result::Verdict::Undetermined(reason) = &obs_out.verdict {
            return crate::shigure_bridge::finalize_shigure_undetermined(
                ctx,
                crate::shigure_bridge::ShigureUndetArgs {
                    command: "plan-obs",
                    canonical_args,
                    cache_key: Some(cache_key),
                    snap_id: Some(snap_id),
                    backends_used,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    extra_missing_slots: Vec::new(),
                    extra_next_actions: next_actions,
                    inputs_doc,
                },
                reason,
            );
        }
    }

    let mut adaptive_refuted = false;
    let mut adaptive_verified = true;
    if req.adaptive {
        let rep_spec = RepairObsTaskSpec {
            name: format!("adaptive_{interp_id}"),
            coeff_domain,
            adaptive: Some(AdaptiveSpec::FromObservations(Box::new(checked_obs))),
            conservation: None,
            integer_sufficiency: None,
            overwrite_pareto: None,
            provenance,
            undeclared_unobserved_slots: Vec::new(),
        };
        let checked_rep = match run_shigure_validated(
            ctx.ir,
            ctx.control,
            "adaptive_repair_obs_validation",
            || CheckedRepairObsTask::validate(rep_spec),
        ) {
            Ok(c) => c,
            Err(archsig_eval::EvalError::Invalid(detail)) => {
                return finalize_undetermined_outcome(
                    ctx,
                    Some(cache_key),
                    UndeterminedOutcomeArgs {
                        command: "plan-obs",
                        canonical_args,
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        detail: format!("adaptive repair_obs validation failed: {detail}"),
                        backends_used,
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
                    backends_used,
                    inputs_doc,
                    e,
                );
            }
        };
        let ro = match run_shigure_guarded(ctx.ir, ctx.control, || {
            solve_repair_obs_task(&checked_rep)
        }) {
            Ok(o) => o,
            Err(archsig_eval::EvalError::Interrupted { signal, detail }) => {
                return finalize_interrupted(
                    ctx,
                    "plan-obs",
                    canonical_args,
                    signal,
                    detail,
                    backends_used,
                    inputs_doc,
                );
            }
            Err(e) => return Err(eval_err_to_ir(e)),
        };
        backends_used.push(BackendKind::RepairObs);
        app_checks.extend(shigure_checks_to_ir(&ro.applicability));
        if let archsig_shigure::ir::result::Verdict::Undetermined(reason) = &ro.verdict {
            return crate::shigure_bridge::finalize_shigure_undetermined(
                ctx,
                crate::shigure_bridge::ShigureUndetArgs {
                    command: "plan-obs",
                    canonical_args,
                    cache_key: Some(cache_key),
                    snap_id: Some(snap_id),
                    backends_used,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    extra_missing_slots: Vec::new(),
                    extra_next_actions: next_actions,
                    inputs_doc,
                },
                reason,
            );
        }
        if matches!(ro.verdict, archsig_shigure::ir::result::Verdict::Refuted) {
            adaptive_refuted = true;
        }
        if let Some(rd) = &ro.repair_obs() {
            certificates.insert("repair_obs".to_owned(), rd.to_json());
            if let Some(ad) = &rd.adaptive
                && (!ad.distinguishable || !ad.tree_verified)
            {
                adaptive_refuted = true;
                adaptive_verified = false;
                findings.push(Finding {
                    id: "plan-obs.adaptive.unverified".to_owned(),
                    kind: FindingKind::Counterexample,
                    severity: Severity::Blocking,
                    code: FindingCode::Domain(archsig_ir::DomainFindingCode::AdaptiveTreeRefuted),
                    title: format!(
                        "adaptive observation tree invalid (distinguishable={}, tree_verified={})",
                        ad.distinguishable, ad.tree_verified
                    ),
                    detail: ad.to_json(),
                    locations: interp_locs.clone(),
                });
            }
        }
    }

    let obs_suff = !obs_enumerated || obs_out.observations().is_none_or(|od| od.sufficient);
    let verdict = if adaptive_refuted || !obs_suff {
        Verdict::Refuted
    } else {
        map_shigure_verdict(&rob_out.verdict)
    };
    let reeval_ok = adaptive_verified && obs_suff && verdict == Verdict::Established;
    let is_algebraic_closure = rob_point_domain == PointDomain::AlgebraicClosure;
    let caveat = if is_algebraic_closure {
        "symbolic robustness and Chevalley 4-region classification over algebraic closure (distinct from Q/Z rational/integer point existence)".to_owned()
    } else {
        "fiber robustness, Chevalley stratification, and observation sufficiency".to_owned()
    };

    if verdict == Verdict::Refuted {
        if !findings.iter().any(|f| f.severity == Severity::Blocking) {
            findings.push(Finding {
                id: format!("plan_obs.interp.refuted.{interp_id}"),
                kind: FindingKind::Counterexample,
                severity: Severity::Blocking,
                code: FindingCode::Domain(
                    archsig_ir::DomainFindingCode::InterpretationRobustnessRefuted,
                ),
                title: format!(
                    "interpretation `{interp_id}` failed robustness or observation sufficiency"
                ),
                detail: archsig_ir::finding_detail::composite_certificate_detail(
                    format!(
                        "interpretation `{interp_id}` failed robustness or observation sufficiency"
                    ),
                    certificates.get("robustness").cloned(),
                ),
                locations: interp_locs,
            });
        }
        if next_actions.is_empty() {
            next_actions.push(NextAction::AskHuman {
                gate: HumanGate::AdoptRequiredLaw,
                options: vec![
                    "add_view_observation".to_owned(),
                    "narrow_branches".to_owned(),
                ],
                reason: "candidate observations are insufficient to distinguish branches"
                    .to_owned(),
            });
        }
    }

    if let Err(err) = crate::plan_obs::spectral_monodromy::append_interpretation_spectral_monodromy(
        ctx,
        interp,
        snap,
        &mut backends_used,
        &mut findings,
        &mut certificates,
    ) {
        return handle_eval_error(
            ctx,
            EvalErrorHandleArgs {
                command: "plan-obs",
                canonical_args,
                cache_key: Some(cache_key),
                snap_id: Some(snap_id),
                backends_used,
                inputs_doc,
            },
            err,
        );
    }

    finalize_compute_outcome(
        ctx,
        Some(cache_key),
        ComputeOutcomeArgs {
            command: "plan-obs",
            canonical_args,
            verdict,
            interrupt_kind: None,
            summary: format!(
                "plan-obs --interpretation {interp_id}: {} ({} minimal set(s))",
                verdict.as_str(),
                candidates.len()
            ),
            findings,
            candidates,
            missing_slots: Vec::new(),
            next_actions,
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used,
            applicability_satisfied: true,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: reeval_ok,
            caveat,
            applicability_checks: app_checks,
            certificates,
            reevaluation_doc: WireJson::obj([
                ("adaptive_verified", WireJson::Bool(adaptive_verified)),
                ("observations_sufficient", WireJson::Bool(obs_suff)),
                ("observations_enumerated", WireJson::Bool(obs_enumerated)),
                ("algebraic_closure", WireJson::Bool(is_algebraic_closure)),
                ("checked", WireJson::Bool(reeval_ok)),
            ]),
            inputs_doc,
        },
    )
}
