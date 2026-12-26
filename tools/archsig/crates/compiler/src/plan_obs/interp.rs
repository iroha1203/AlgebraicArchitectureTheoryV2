//! Stage B-4 `plan-obs --interpretation`: 複数解釈族の頑健判定・Chevalley 四分類・追加観測最小集合・適応観測木。

use crate::plan_obs::PlanObsRequest;
use crate::plan_obs::interp_lower::{
    BuildFamilyInput, BuiltInterpFamily, InterpLowerStop, build_interp_family_spec,
    infer_interp_coeff_domain, resolve_interp_targets,
};
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, EvalErrorHandleArgs, UndeterminedOutcomeArgs, eval_err_to_ir,
    finalize_compute_outcome, finalize_interrupted, finalize_undetermined_outcome,
    handle_eval_err_or_undet, handle_eval_error, map_shigure_verdict, run_shigure_guarded,
    run_shigure_validated, shigure_checks_to_ir, slot_keys_to_missing_slots,
};
use archsig_ir::model::{FieldState, IrInterpretation, IrSnapshot};
use archsig_ir::provenance::provenance_to_location;
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    ApplicabilityCheck, BackendKind, CandidateEntry, EvidenceDoc, Finding, FindingCode,
    FindingKind, HumanGate, IrError, IrResult, MissingSlot, NextAction, ProofScopeKind,
    ResourceLimitInfo, ResponseEnvelope, Severity, SourceLocation, UndeterminedCode, Verdict,
    WireJson, resolve_named_decl,
};
use archsig_shigure::ir::change::PointDomain;
use archsig_shigure::ir::observation::{CheckedObservationTask, ObservationTaskSpec};
use archsig_shigure::ir::repair_obs::{AdaptiveSpec, CheckedRepairObsTask, RepairObsTaskSpec};
use archsig_shigure::ir::result::family_robustness::ObservationOutcomeDetail;
use archsig_shigure::ir::result::{SilenceReason, SolverOutcome};
use archsig_shigure::ir::robustness::{
    CheckedChevalleyTask, CheckedRobustnessTask, ChevalleyTaskSpec, RobustnessTaskSpec,
};
use archsig_shigure::ir::term::CoeffDomain;
use archsig_shigure::solver::{
    solve_chevalley_task, solve_observation_task, solve_observation_task_dedup,
    solve_repair_obs_task_with_max_strata, solve_robustness_task,
};
use std::collections::{BTreeMap, BTreeSet};

type EarlyReturn = IrResult<(ResponseEnvelope, EvidenceDoc)>;
type StageResult<T> = Result<T, Box<EarlyReturn>>;

#[inline]
fn stage_err<T>(e: EarlyReturn) -> StageResult<T> {
    Err(Box::new(e))
}

struct InterpOutcomeCtx<'a> {
    compile: &'a CompileCtx<'a>,
    cache_key: &'a CommandCacheKey,
    canonical_args: &'a str,
    interp_id: &'a str,
    snap_id: &'a str,
    inputs_doc: WireJson,
}

impl<'a> InterpOutcomeCtx<'a> {
    fn cloned(&self) -> Self {
        Self {
            compile: self.compile,
            cache_key: self.cache_key,
            canonical_args: self.canonical_args,
            interp_id: self.interp_id,
            snap_id: self.snap_id,
            inputs_doc: self.inputs_doc.clone(),
        }
    }

    fn undetermined(
        self,
        code: UndeterminedCode,
        detail: String,
        backends_used: Vec<BackendKind>,
        vacuously_true_empty_fiber: bool,
        missing_slots: Vec<MissingSlot>,
        limit_info: Option<ResourceLimitInfo>,
    ) -> EarlyReturn {
        finalize_undetermined_outcome(
            self.compile,
            Some(self.cache_key),
            UndeterminedOutcomeArgs {
                command: "plan-obs",
                canonical_args: self.canonical_args,
                code,
                detail,
                backends_used,
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber,
                missing_slots,
                next_actions: Vec::new(),
                inputs_doc: self.inputs_doc,
                limit_info,
            },
        )
    }

    fn shigure_undetermined(
        self,
        backends_used: Vec<BackendKind>,
        extra_next_actions: Vec<NextAction>,
        reason: &SilenceReason,
    ) -> EarlyReturn {
        crate::shigure_bridge::finalize_shigure_undetermined(
            self.compile,
            crate::shigure_bridge::ShigureUndetArgs {
                command: "plan-obs",
                canonical_args: self.canonical_args,
                cache_key: Some(self.cache_key),
                snap_id: Some(self.snap_id),
                backends_used,
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                extra_missing_slots: Vec::new(),
                extra_next_actions,
                inputs_doc: self.inputs_doc,
            },
            reason,
        )
    }

    fn interrupted(
        self,
        backends_used: Vec<BackendKind>,
        signal: archsig_common::control::Signal,
        detail: String,
    ) -> EarlyReturn {
        finalize_interrupted(
            self.compile,
            "plan-obs",
            self.canonical_args,
            signal,
            detail,
            backends_used,
            self.inputs_doc,
        )
    }

    fn eval_error(
        self,
        backends_used: Vec<BackendKind>,
        err: archsig_eval::EvalError,
    ) -> EarlyReturn {
        handle_eval_error(
            self.compile,
            EvalErrorHandleArgs {
                command: "plan-obs",
                canonical_args: self.canonical_args,
                cache_key: Some(self.cache_key),
                snap_id: Some(self.snap_id),
                backends_used,
                inputs_doc: self.inputs_doc,
            },
            err,
        )
    }

    fn eval_err_or_undet(
        self,
        backends_used: Vec<BackendKind>,
        err: archsig_eval::EvalError,
    ) -> EarlyReturn {
        handle_eval_err_or_undet(
            self.compile,
            "plan-obs",
            self.canonical_args,
            backends_used,
            self.inputs_doc,
            err,
        )
    }
}

fn validate_shigure_task<T, F>(
    ectx: &InterpOutcomeCtx<'_>,
    label: &str,
    err_prefix: &str,
    backends_used: &[BackendKind],
    f: F,
) -> StageResult<T>
where
    F: FnOnce() -> Result<T, archsig_shigure::ir::validate::ValidationError>,
{
    match run_shigure_validated(ectx.compile.ir, ectx.compile.control, label, f) {
        Ok(task) => Ok(task),
        Err(archsig_eval::EvalError::Invalid(detail)) => stage_err(ectx.cloned().undetermined(
            UndeterminedCode::ApplicabilityConditionNotMet,
            format!("{err_prefix}: {detail}"),
            backends_used.to_vec(),
            false,
            Vec::new(),
            None,
        )),
        Err(err) => stage_err(ectx.cloned().eval_err_or_undet(backends_used.to_vec(), err)),
    }
}

fn execute_shigure_task<F>(
    ectx: &InterpOutcomeCtx<'_>,
    backends_used: &[BackendKind],
    f: F,
) -> StageResult<SolverOutcome>
where
    F: FnOnce() -> SolverOutcome,
{
    match run_shigure_guarded(ectx.compile.ir, ectx.compile.control, f) {
        Ok(outcome) => Ok(outcome),
        Err(archsig_eval::EvalError::Interrupted { signal, detail }) => stage_err(
            ectx.cloned()
                .interrupted(backends_used.to_vec(), signal, detail),
        ),
        Err(err) => stage_err(Err(eval_err_to_ir(err))),
    }
}

struct PreparedInterp<'a> {
    ectx: InterpOutcomeCtx<'a>,
    interp: &'a IrInterpretation,
    snap: &'a IrSnapshot,
    interp_locs: Vec<SourceLocation>,
    coeff_domain: CoeffDomain,
    rob_point_domain: PointDomain,
    built: BuiltInterpFamily,
}

fn prepare_interp_inputs<'a>(
    ctx: &'a CompileCtx<'a>,
    req: &'a PlanObsRequest,
    cache_key: &'a CommandCacheKey,
    canonical_args: &'a str,
) -> StageResult<PreparedInterp<'a>> {
    let interp_id = req.interpretation.as_deref().ok_or_else(|| {
        IrError::usage(
            "missing_interpretation",
            "`plan-obs --interpretation` requires an interpretation ID",
        )
    });
    let interp_id = match interp_id {
        Ok(id) => id,
        Err(e) => return stage_err(Err(e)),
    };
    let interp = match ctx.ir.candidate_family.interpretations.get(interp_id) {
        Some(i) => i,
        None => {
            return stage_err(Err(IrError::usage(
                "unknown_interpretation",
                format!("interpretation `{interp_id}` not found"),
            )));
        }
    };
    let change_decl = match &req.change {
        Some(c) => match resolve_named_decl(&ctx.ir.change_model.changes, c, "change") {
            Ok((_, d)) => Some(d),
            Err(e) => return stage_err(Err(e)),
        },
        None => None,
    };
    let snap_id = req.snapshot.as_deref().unwrap_or(&interp.on_snapshot);
    let mut input_pairs = vec![
        ("interpretation", WireJson::Str(interp_id.to_owned())),
        ("snapshot", WireJson::Str(snap_id.to_owned())),
        ("adaptive", WireJson::Bool(req.adaptive)),
        (
            "change",
            req.change
                .as_ref()
                .map_or(WireJson::Null, |c| WireJson::Str(c.clone())),
        ),
    ];
    if !req.targets.is_empty() {
        input_pairs.push((
            "targets",
            WireJson::Arr(req.targets.iter().cloned().map(WireJson::Str).collect()),
        ));
    }
    let inputs_doc = WireJson::obj(input_pairs);
    let ectx = InterpOutcomeCtx {
        compile: ctx,
        cache_key,
        canonical_args,
        interp_id,
        snap_id,
        inputs_doc,
    };

    if interp.branches.is_empty() {
        return stage_err(ectx.undetermined(
            UndeterminedCode::EmptyInterpretationFiber,
            format!("interpretation `{interp_id}` has an empty fiber (0 branches)"),
            vec![BackendKind::Robustness],
            true,
            Vec::new(),
            None,
        ));
    }

    let snap = match ctx.ir.object_model.snapshots.get(snap_id) {
        Some(s) => s,
        None => {
            return stage_err(Err(IrError::usage(
                "unknown_snapshot",
                format!("snapshot `{snap_id}` missing"),
            )));
        }
    };
    let mut interp_locs = Vec::new();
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

    let target_invs = match resolve_interp_targets(ctx.ir, snap, interp, change_decl, req) {
        Ok(t) => t,
        Err(e) => return stage_err(Err(e)),
    };
    if target_invs.is_empty() {
        match crate::plan_obs::spectral_monodromy::try_run_standalone_interpretation_monodromy(
            ctx,
            &crate::plan_obs::spectral_monodromy::StandaloneMonodromyArgs {
                cache_key,
                canonical_args,
                interp_id,
                interp,
                snap,
                inputs_doc: &ectx.inputs_doc,
            },
        ) {
            Ok(Some(res)) => return stage_err(Ok(res)),
            Ok(None) => {}
            Err(e) => return stage_err(Err(e)),
        }
    }

    let coeff_domain = match infer_interp_coeff_domain(ctx.ir, snap, interp, &target_invs) {
        Ok(d) => d,
        Err(detail) => {
            return stage_err(ectx.undetermined(
                UndeterminedCode::UnsupportedCoeffRing,
                detail,
                vec![BackendKind::Robustness],
                false,
                Vec::new(),
                None,
            ));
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
            return stage_err(ectx.undetermined(
                UndeterminedCode::EmptyInterpretationFiber,
                detail,
                vec![BackendKind::Robustness],
                true,
                Vec::new(),
                None,
            ));
        }
        Err(InterpLowerStop::Undetermined {
            code,
            limit_info,
            missing_slots,
            detail,
        }) => {
            let slots = slot_keys_to_missing_slots(ctx.ir, snap_id, &missing_slots);
            return stage_err(ectx.undetermined(
                code,
                detail,
                vec![BackendKind::Robustness],
                code == UndeterminedCode::EmptyInterpretationFiber,
                slots,
                limit_info,
            ));
        }
        Err(InterpLowerStop::Interrupted(err)) => {
            return stage_err(ectx.eval_error(vec![BackendKind::Robustness], err));
        }
    };

    if built.empty_fiber {
        return stage_err(ectx.undetermined(
            UndeterminedCode::EmptyInterpretationFiber,
            format!("interpretation `{interp_id}` has an empty fiber"),
            vec![BackendKind::Robustness],
            true,
            Vec::new(),
            None,
        ));
    }

    let rob_point_domain =
        if built.is_polynomial_scheme && matches!(coeff_domain, CoeffDomain::Q | CoeffDomain::Z) {
            PointDomain::AlgebraicClosure
        } else {
            point_domain
        };

    Ok(PreparedInterp {
        ectx,
        interp,
        snap,
        interp_locs,
        coeff_domain,
        rob_point_domain,
        built,
    })
}

struct RobustnessStageOut {
    rob_out: SolverOutcome,
    backends_used: Vec<BackendKind>,
    certificates: BTreeMap<String, WireJson>,
    app_checks: Vec<ApplicabilityCheck>,
}

fn run_robustness_and_chevalley_stage(
    prep: &PreparedInterp<'_>,
) -> StageResult<RobustnessStageOut> {
    let ectx = &prep.ectx;
    let initial_backends = [BackendKind::Robustness];
    let rob_spec = RobustnessTaskSpec {
        name: format!("robustness_{}", ectx.interp_id),
        family: prep.built.family.clone(),
        point_domain: prep.rob_point_domain.clone(),
        base_value: prep.built.base_value.clone(),
        designated_candidate: None,
        check_universal_ring: false,
        fine_base_value: None,
        provenance: prep.built.provenance.clone(),
    };
    let checked_rob = validate_shigure_task(
        ectx,
        "robustness_validation",
        "robustness task validation failed",
        &initial_backends,
        || CheckedRobustnessTask::validate(rob_spec),
    )?;
    let rob_out = execute_shigure_task(ectx, &initial_backends, || {
        solve_robustness_task(&checked_rob)
    })?;

    if let archsig_shigure::ir::result::Verdict::Undetermined(reason) = &rob_out.verdict {
        return stage_err(ectx.cloned().shigure_undetermined(
            initial_backends.to_vec(),
            Vec::new(),
            reason,
        ));
    }
    if rob_out
        .robustness()
        .as_ref()
        .is_some_and(|r| !r.fiber_non_empty.non_empty)
    {
        return stage_err(ectx.cloned().undetermined(
            UndeterminedCode::EmptyInterpretationFiber,
            format!(
                "interpretation `{}` fiber over snapshot `{}` is empty",
                ectx.interp_id, ectx.snap_id
            ),
            initial_backends.to_vec(),
            true,
            Vec::new(),
            None,
        ));
    }

    let mut backends_used = vec![BackendKind::Robustness];
    let mut certificates = BTreeMap::new();
    let mut app_checks = shigure_checks_to_ir(&rob_out.applicability);
    if let Some(rd) = &rob_out.robustness() {
        certificates.insert("robustness".to_owned(), rd.to_json());
    }

    if matches!(prep.coeff_domain, CoeffDomain::Q | CoeffDomain::Z) {
        let chev_spec = ChevalleyTaskSpec {
            name: format!("chevalley_{}", ectx.interp_id),
            family: prep.built.family.clone(),
            point_domain: PointDomain::AlgebraicClosure,
            base_value: Some(prep.built.base_value.clone()),
            designated_candidate: None,
            rational_fiber_probes: Vec::new(),
            check_global_regular_section: false,
            check_universal_ring: false,
            provenance: prep.built.provenance.clone(),
        };
        let checked_chev = validate_shigure_task(
            ectx,
            "chevalley_validation",
            "chevalley task validation failed",
            &backends_used,
            || CheckedChevalleyTask::validate(chev_spec),
        )?;
        let co =
            execute_shigure_task(ectx, &backends_used, || solve_chevalley_task(&checked_chev))?;
        backends_used.push(BackendKind::Chevalley);
        app_checks.extend(shigure_checks_to_ir(&co.applicability));
        if let archsig_shigure::ir::result::Verdict::Undetermined(reason) = &co.verdict {
            return stage_err(ectx.cloned().shigure_undetermined(
                backends_used,
                Vec::new(),
                reason,
            ));
        }
        if let Some(cd) = &co.chevalley() {
            certificates.insert("chevalley".to_owned(), cd.to_json());
        }
    }

    Ok(RobustnessStageOut {
        rob_out,
        backends_used,
        certificates,
        app_checks,
    })
}

fn collect_observation_outputs(
    prep: &PreparedInterp<'_>,
    od: &ObservationOutcomeDetail,
    findings: &mut Vec<Finding>,
    candidates: &mut Vec<CandidateEntry>,
    next_actions: &mut Vec<NextAction>,
) {
    let ectx = &prep.ectx;
    for (i, pair) in od.distinguishing_pairs.iter().enumerate() {
        findings.push(Finding {
            id: format!("plan-obs.interp.pair.{i}"),
            kind: FindingKind::VisibilityGap,
            severity: Severity::Warning,
            code: FindingCode::Domain(archsig_ir::DomainFindingCode::InterpretationBranchAmbiguity),
            title: format!(
                "interpretation ambiguity pair #{i} (separating: {})",
                pair.separating_observations.join(", ")
            ),
            detail: pair.to_json(),
            locations: prep.interp_locs.clone(),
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
            collect_slot_next_actions(
                ectx,
                prep.snap,
                slot,
                &mut seen_rec_obs,
                &mut seen_view_obs,
                next_actions,
            );
        }
    }
}

fn collect_slot_next_actions(
    ectx: &InterpOutcomeCtx<'_>,
    snap: &IrSnapshot,
    slot: &str,
    seen_rec_obs: &mut BTreeSet<(String, String)>,
    seen_view_obs: &mut BTreeSet<String>,
    next_actions: &mut Vec<NextAction>,
) {
    if let Some(rest) = slot.strip_prefix("view:") {
        if let Some((view_qname, subj_id)) = rest.rsplit_once(':') {
            let mut expanded = false;
            if let (Some(view), Some(subj)) = (
                ectx.compile.ir.visibility_cover.views.get(view_qname),
                snap.subjects.get(subj_id),
            ) {
                for (_tq, fname) in &view.support_fields {
                    if subj.fields.get(fname).is_some_and(FieldState::is_missing) {
                        expanded = true;
                        if seen_rec_obs.insert((subj_id.to_owned(), fname.clone())) {
                            let sugg_locs: Vec<SourceLocation> =
                                provenance_to_location(&subj.provenance)
                                    .into_iter()
                                    .collect();
                            next_actions.push(NextAction::RecordObservation {
                                snapshot: ectx.snap_id.to_owned(),
                                subject: subj_id.to_owned(),
                                field: fname.clone(),
                                suggested_locations: sugg_locs,
                                reason: format!(
                                    "record `{subj_id}.{fname}` supporting view `{view_qname}` to distinguish interpretation `{}` branches",
                                    ectx.interp_id
                                ),
                            });
                        }
                    }
                }
            }
            if !expanded && seen_view_obs.insert(slot.to_owned()) {
                next_actions.push(NextAction::AskHuman {
                    gate: HumanGate::ConfirmObservation,
                    options: vec![slot.to_owned()],
                    reason: format!(
                        "observe view `{view_qname}` on `{subj_id}` to distinguish interpretation `{}` branches",
                        ectx.interp_id
                    ),
                });
            }
        } else if seen_view_obs.insert(slot.to_owned()) {
            next_actions.push(NextAction::AskHuman {
                gate: HumanGate::ConfirmObservation,
                options: vec![slot.to_owned()],
                reason: format!(
                    "observe view `{slot}` to distinguish interpretation `{}` branches",
                    ectx.interp_id
                ),
            });
        }
        return;
    }

    for key in crate::shigure_bridge::raw_slots_to_keys(Some(ectx.snap_id), [slot]) {
        let fld = key.display_field();
        if !key.subject.is_empty() && seen_rec_obs.insert((key.subject.clone(), fld.clone())) {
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
                    "distinguish interpretation `{}` branches via `{slot}`",
                    ectx.interp_id
                ),
            });
        }
    }
}

struct ObsStageOut {
    checked_obs: CheckedObservationTask,
    obs_out: SolverOutcome,
    obs_enumerated: bool,
    findings: Vec<Finding>,
    candidates: Vec<CandidateEntry>,
    next_actions: Vec<NextAction>,
}

fn run_observation_stage(
    prep: &PreparedInterp<'_>,
    req: &PlanObsRequest,
    backends_used: &mut Vec<BackendKind>,
    certificates: &mut BTreeMap<String, WireJson>,
    app_checks: &mut Vec<ApplicabilityCheck>,
) -> StageResult<ObsStageOut> {
    let ectx = &prep.ectx;
    let obs_spec = ObservationTaskSpec {
        name: format!("observations_{}", ectx.interp_id),
        family: prep.built.family.clone(),
        point_domain: prep.rob_point_domain.clone(),
        base_value: prep.built.base_value.clone(),
        observations: prep.built.obs_decls.clone(),
        law_readout: None,
        provenance: prep.built.provenance.clone(),
    };
    let checked_obs = validate_shigure_task(
        ectx,
        "observation_validation",
        "observation task validation failed",
        backends_used,
        || CheckedObservationTask::validate(obs_spec),
    )?;
    let obs_out = execute_shigure_task(ectx, backends_used, || {
        if req.adaptive {
            solve_observation_task_dedup(&checked_obs)
        } else {
            solve_observation_task(&checked_obs)
        }
    })?;

    let mut findings = Vec::new();
    let mut candidates = Vec::new();
    let mut next_actions = Vec::new();
    let skip_non_finite_obs = prep.built.is_polynomial_scheme
        && !req.adaptive
        && matches!(
            &obs_out.verdict,
            archsig_shigure::ir::result::Verdict::Undetermined(
                SilenceReason::FiniteEnumerationOutOfScope { .. }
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
            locations: prep.interp_locs.clone(),
        });
    } else {
        obs_enumerated = true;
        backends_used.push(BackendKind::Observations);
        app_checks.extend(shigure_checks_to_ir(&obs_out.applicability));
        if let Some(od) = &obs_out.observations() {
            certificates.insert("observations".to_owned(), od.to_json());
            collect_observation_outputs(
                prep,
                od,
                &mut findings,
                &mut candidates,
                &mut next_actions,
            );
        }
        if let archsig_shigure::ir::result::Verdict::Undetermined(reason) = &obs_out.verdict {
            return stage_err(ectx.cloned().shigure_undetermined(
                backends_used.clone(),
                next_actions,
                reason,
            ));
        }
    }

    Ok(ObsStageOut {
        checked_obs,
        obs_out,
        obs_enumerated,
        findings,
        candidates,
        next_actions,
    })
}

struct AdaptiveStageOut {
    refuted: bool,
    verified: bool,
    decidable: bool,
    first_query: Option<String>,
    adaptive_cost: Option<String>,
    static_cost: Option<String>,
}

fn run_adaptive_stage(
    prep: &PreparedInterp<'_>,
    req: &PlanObsRequest,
    checked_obs: CheckedObservationTask,
    rob_stage: &mut RobustnessStageOut,
    findings: &mut Vec<Finding>,
    candidates: &mut Vec<CandidateEntry>,
    next_actions: &mut Vec<NextAction>,
) -> StageResult<AdaptiveStageOut> {
    let ectx = &prep.ectx;
    let pre_obs_common = matches!(
        rob_stage.rob_out.verdict,
        archsig_shigure::ir::result::Verdict::Established
    );
    let rep_spec = RepairObsTaskSpec {
        name: format!("adaptive_{}", ectx.interp_id),
        coeff_domain: prep.coeff_domain.clone(),
        adaptive: Some(AdaptiveSpec::FromObservations(Box::new(checked_obs))),
        conservation: None,
        integer_sufficiency: None,
        overwrite_pareto: None,
        provenance: prep.built.provenance.clone(),
        undeclared_unobserved_slots: Vec::new(),
    };
    let checked_rep = validate_shigure_task(
        ectx,
        "adaptive_repair_obs_validation",
        "adaptive repair_obs validation failed",
        &rob_stage.backends_used,
        || CheckedRepairObsTask::validate(rep_spec),
    )?;
    let ro = execute_shigure_task(ectx, &rob_stage.backends_used, || {
        solve_repair_obs_task_with_max_strata(&checked_rep, req.max_strata)
    })?;
    rob_stage.backends_used.push(BackendKind::RepairObs);
    rob_stage
        .app_checks
        .extend(shigure_checks_to_ir(&ro.applicability));
    if let archsig_shigure::ir::result::Verdict::Undetermined(reason) = &ro.verdict {
        return stage_err(ectx.cloned().shigure_undetermined(
            rob_stage.backends_used.clone(),
            next_actions.clone(),
            reason,
        ));
    }

    let mut adaptive_refuted = matches!(ro.verdict, archsig_shigure::ir::result::Verdict::Refuted);
    let mut adaptive_verified = true;
    let mut adaptive_decidable = false;
    let mut first_query: Option<String> = None;
    let mut adaptive_cost: Option<String> = None;
    let mut static_cost: Option<String> = None;

    if let Some(rd) = &ro.repair_obs() {
        rob_stage
            .certificates
            .insert("repair_obs".to_owned(), rd.to_json());
        if let Some(ad) = &rd.adaptive {
            adaptive_decidable = ad.distinguishable && ad.tree_verified;
            adaptive_cost = ad.adaptive_optimal_cost.clone();
            static_cost = ad.static_optimal_cost.clone();
            if let Some(archsig_shigure::ir::AdaptiveTreeNode::Branch { query_id, .. }) = &ad.tree {
                first_query = Some(query_id.clone());
            }

            let summary_payload = WireJson::obj([
                (
                    "pre_observation_common_solution",
                    WireJson::Bool(pre_obs_common),
                ),
                (
                    "adaptive_tree_decidable",
                    WireJson::Bool(adaptive_decidable),
                ),
                (
                    "adaptive_optimal_cost",
                    adaptive_cost
                        .as_ref()
                        .map_or(WireJson::Null, |c| WireJson::Str(c.clone())),
                ),
                (
                    "static_optimal_cost",
                    static_cost
                        .as_ref()
                        .map_or(WireJson::Null, |c| WireJson::Str(c.clone())),
                ),
                (
                    "first_query",
                    first_query
                        .as_ref()
                        .map_or(WireJson::Null, |q| WireJson::Str(q.clone())),
                ),
                ("query_count", WireJson::Nat(ad.query_count as u64)),
                (
                    "deduplicated_query_count",
                    WireJson::Nat(ad.deduplicated_query_count as u64),
                ),
                (
                    "equivalent_query_groups",
                    WireJson::Arr(
                        ad.equivalent_query_groups
                            .iter()
                            .map(|g| g.to_json())
                            .collect(),
                    ),
                ),
                (
                    "pruned_constant_queries",
                    WireJson::Arr(
                        ad.pruned_constant_queries
                            .iter()
                            .cloned()
                            .map(WireJson::Str)
                            .collect(),
                    ),
                ),
                (
                    "pruned_dp_equivalent_queries",
                    WireJson::Nat(ad.pruned_dp_equivalent_queries as u64),
                ),
                (
                    "tree",
                    ad.tree.as_ref().map_or(WireJson::Null, |t| t.to_json()),
                ),
            ]);
            rob_stage
                .certificates
                .insert("adaptive_summary".to_owned(), summary_payload.clone());

            if ad.tree.is_some() {
                let ac_str = adaptive_cost.as_deref().unwrap_or("0");
                let sc_str = static_cost.as_deref().unwrap_or("0");
                let label = match &first_query {
                    Some(q) => format!(
                        "first_query={q}, adaptive_cost={ac_str} vs static_cost={sc_str} (pre_obs_common={pre_obs_common}, adaptive_decidable={adaptive_decidable})"
                    ),
                    None => format!(
                        "no query needed, adaptive_cost={ac_str} vs static_cost={sc_str} (pre_obs_common={pre_obs_common}, adaptive_decidable={adaptive_decidable})"
                    ),
                };
                candidates.push(CandidateEntry {
                    index: candidates.len(),
                    kind: "adaptive_decision_tree".to_owned(),
                    label,
                    cost: adaptive_cost.clone(),
                    payload: summary_payload,
                });
            }

            if let Some(fq) = &first_query {
                let mut first_actions = Vec::new();
                let mut seen_rec_obs: BTreeSet<(String, String)> = BTreeSet::new();
                let mut seen_view_obs: BTreeSet<String> = BTreeSet::new();
                collect_slot_next_actions(
                    ectx,
                    prep.snap,
                    fq,
                    &mut seen_rec_obs,
                    &mut seen_view_obs,
                    &mut first_actions,
                );
                if !first_actions.is_empty() {
                    let mut reordered = first_actions;
                    for act in next_actions.drain(..) {
                        if !reordered.contains(&act) {
                            reordered.push(act);
                        }
                    }
                    *next_actions = reordered;
                }
            }

            if !ad.distinguishable || !ad.tree_verified {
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
                    locations: prep.interp_locs.clone(),
                });
            }
        }
    }
    Ok(AdaptiveStageOut {
        refuted: adaptive_refuted,
        verified: adaptive_verified,
        decidable: adaptive_decidable,
        first_query,
        adaptive_cost,
        static_cost,
    })
}

pub(crate) fn run_plan_obs_interpretation(
    ctx: &CompileCtx<'_>,
    req: &PlanObsRequest,
    cache_key: &CommandCacheKey,
    canonical_args: &str,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    if req.goal.is_some() || !req.observations.is_empty() || !req.exposes.is_empty() {
        return crate::plan_obs::observe::run_plan_obs_interp_goal_or_observe(
            ctx,
            req,
            cache_key,
            canonical_args,
        );
    }
    let prep = match prepare_interp_inputs(ctx, req, cache_key, canonical_args) {
        Ok(p) => p,
        Err(early) => return *early,
    };
    let mut rob_stage = match run_robustness_and_chevalley_stage(&prep) {
        Ok(r) => r,
        Err(early) => return *early,
    };
    let mut obs_stage = match run_observation_stage(
        &prep,
        req,
        &mut rob_stage.backends_used,
        &mut rob_stage.certificates,
        &mut rob_stage.app_checks,
    ) {
        Ok(o) => o,
        Err(early) => return *early,
    };

    let pre_obs_common = matches!(
        rob_stage.rob_out.verdict,
        archsig_shigure::ir::result::Verdict::Established
    );
    let adaptive_out = if req.adaptive {
        match run_adaptive_stage(
            &prep,
            req,
            obs_stage.checked_obs,
            &mut rob_stage,
            &mut obs_stage.findings,
            &mut obs_stage.candidates,
            &mut obs_stage.next_actions,
        ) {
            Ok(out) => Some(out),
            Err(early) => return *early,
        }
    } else {
        None
    };
    let adaptive_refuted = adaptive_out.as_ref().is_some_and(|a| a.refuted);
    let adaptive_verified = adaptive_out.as_ref().is_none_or(|a| a.verified);
    let adaptive_decidable = adaptive_out.as_ref().is_some_and(|a| a.decidable);

    let obs_suff = !obs_stage.obs_enumerated
        || obs_stage
            .obs_out
            .observations()
            .is_none_or(|od| od.sufficient);
    let verdict = if adaptive_refuted || !obs_suff {
        Verdict::Refuted
    } else {
        map_shigure_verdict(&rob_stage.rob_out.verdict)
    };
    let reeval_ok = adaptive_verified && obs_suff && verdict == Verdict::Established;
    let is_algebraic_closure = prep.rob_point_domain == PointDomain::AlgebraicClosure;
    let caveat = if is_algebraic_closure {
        "symbolic robustness and Chevalley 4-region classification over algebraic closure (distinct from Q/Z rational/integer point existence)".to_owned()
    } else {
        "fiber robustness, Chevalley stratification, and observation sufficiency".to_owned()
    };

    let ectx = prep.ectx;
    if verdict == Verdict::Refuted {
        if !obs_stage
            .findings
            .iter()
            .any(|f| f.severity == Severity::Blocking)
        {
            let title = if req.adaptive && !pre_obs_common && adaptive_decidable {
                format!(
                    "interpretation `{}` has no pre-observation common solution (pre_observation_common_solution=false), while adaptive decision tree decides all branches (adaptive_tree_decidable=true)",
                    ectx.interp_id
                )
            } else {
                format!(
                    "interpretation `{}` failed robustness or observation sufficiency",
                    ectx.interp_id
                )
            };
            obs_stage.findings.push(Finding {
                id: format!("plan_obs.interp.refuted.{}", ectx.interp_id),
                kind: FindingKind::Counterexample,
                severity: Severity::Blocking,
                code: FindingCode::Domain(
                    archsig_ir::DomainFindingCode::InterpretationRobustnessRefuted,
                ),
                title: title.clone(),
                detail: archsig_ir::finding_detail::composite_certificate_detail(
                    title,
                    rob_stage.certificates.get("robustness").cloned(),
                ),
                locations: prep.interp_locs,
            });
        }
        if obs_stage.next_actions.is_empty() {
            obs_stage.next_actions.push(NextAction::AskHuman {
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
        prep.interp,
        prep.snap,
        &mut rob_stage.backends_used,
        &mut obs_stage.findings,
        &mut rob_stage.certificates,
    ) {
        return ectx.eval_error(rob_stage.backends_used, err);
    }

    let summary = if let Some(ad) = &adaptive_out {
        let cost_note = match (&ad.adaptive_cost, &ad.static_cost) {
            (Some(ac), Some(sc)) => format!(", adaptive_cost={ac} vs static_cost={sc}"),
            _ => String::new(),
        };
        let first_note = ad
            .first_query
            .as_deref()
            .map_or_else(String::new, |q| format!(", first_query={q}"));
        format!(
            "plan-obs --interpretation {}: {} (pre_observation_common_solution={pre_obs_common}, adaptive_tree_decidable={}{cost_note}{first_note}; {} candidate(s))",
            ectx.interp_id,
            verdict.as_str(),
            ad.decidable,
            obs_stage.candidates.len()
        )
    } else {
        format!(
            "plan-obs --interpretation {}: {} ({} minimal set(s))",
            ectx.interp_id,
            verdict.as_str(),
            obs_stage.candidates.len()
        )
    };

    finalize_compute_outcome(
        ctx,
        Some(cache_key),
        ComputeOutcomeArgs {
            command: "plan-obs",
            canonical_args,
            verdict,
            interrupt_kind: None,
            summary,
            findings: obs_stage.findings,
            candidates: obs_stage.candidates,
            missing_slots: Vec::new(),
            next_actions: obs_stage.next_actions,
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: rob_stage.backends_used,
            applicability_satisfied: true,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: reeval_ok,
            caveat,
            applicability_checks: rob_stage.app_checks,
            certificates: rob_stage.certificates,
            reevaluation_doc: WireJson::obj([
                (
                    "pre_observation_common_solution",
                    WireJson::Bool(pre_obs_common),
                ),
                (
                    "adaptive_tree_decidable",
                    if req.adaptive {
                        WireJson::Bool(adaptive_decidable)
                    } else {
                        WireJson::Null
                    },
                ),
                ("adaptive_verified", WireJson::Bool(adaptive_verified)),
                ("observations_sufficient", WireJson::Bool(obs_suff)),
                (
                    "observations_enumerated",
                    WireJson::Bool(obs_stage.obs_enumerated),
                ),
                ("algebraic_closure", WireJson::Bool(is_algebraic_closure)),
                ("checked", WireJson::Bool(reeval_ok)),
            ]),
            inputs_doc: ectx.inputs_doc,
        },
    )
}
