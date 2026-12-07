//! Stage B-4 パス 5 `plan-obs`: 欠測観測・複数解釈・ブラックボックス実現の追加観測計画（`computations.md §2.5`）。

use crate::plan_obs_hankel::run_plan_obs_hankel;
use crate::plan_obs_interp::run_plan_obs_interpretation;
use crate::plan_obs_interp_lower::resolve_entity_type_name;
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, EvalErrorHandleArgs, UndeterminedOutcomeArgs, eval_err_to_ir,
    finalize_compute_outcome, finalize_undetermined_outcome, handle_eval_error, make_cache_key,
    slot_keys_to_missing_slots,
};
use crate::triage::resolve_named_decl;
use archsig_eval::expr::{EvalCtx, eval_expr};
use archsig_eval::observe::FiberCheckStatus;
use archsig_eval::value_ops::EvalTrace;
use archsig_eval::{
    EvalVal, InvariantStatus, SlotKey, VerifyEvalOptions, check_fiber_sufficiency,
    evaluate_invariants, format_ir_value, plan_needed_observations, resolve_target_snapshot,
};
use archsig_ir::model::{FieldState, IrValue};
use archsig_ir::store::{HandleRef, load_cached_response, load_evidence, load_handle_checked};
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, Finding, FindingKind, HumanGate, IrError, IrResult,
    MissingSlot, NextAction, ProofScopeKind, ResponseEnvelope, Severity, UndeterminedCode, Verdict,
    WireJson,
};
use archsig_lang::ast::law::ExposeClause;
use std::collections::{BTreeMap, BTreeSet};

/// `archsig plan-obs` 実行モード。
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PlanObsMode {
    FromHandle,
    Needed,
    Interpretation,
    FromTrace,
    CheckFibers,
}

impl PlanObsMode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::FromHandle => "from_handle",
            Self::Needed => "needed",
            Self::Interpretation => "interpretation",
            Self::FromTrace => "from_trace",
            Self::CheckFibers => "check_fibers",
        }
    }
}

/// `archsig plan-obs` 実行要求。
#[derive(Clone, Debug)]
pub struct PlanObsRequest {
    pub mode: PlanObsMode,
    pub from_handle: Option<String>,
    pub snapshot: Option<String>,
    pub targets: Vec<String>,
    pub interpretation: Option<String>,
    pub change: Option<String>,
    pub adaptive: bool,
    pub trace: Option<String>,
    pub max_state_dims: BTreeMap<String, usize>,
    pub default_max_state_dim: Option<usize>,
    pub compare: Option<String>,
    pub check_minimality: bool,
    pub exposes: Vec<String>,
}

impl Default for PlanObsRequest {
    fn default() -> Self {
        Self {
            mode: PlanObsMode::Needed,
            from_handle: None,
            snapshot: None,
            targets: Vec::new(),
            interpretation: None,
            change: None,
            adaptive: false,
            trace: None,
            max_state_dims: BTreeMap::new(),
            default_max_state_dim: None,
            compare: None,
            check_minimality: false,
            exposes: Vec::new(),
        }
    }
}

impl PlanObsRequest {
    pub fn canonical_args(&self, resolved_snap: Option<&str>) -> String {
        let opt_str = |v: &Option<String>| -> WireJson {
            v.as_ref()
                .map_or(WireJson::Null, |s| WireJson::Str(s.clone()))
        };
        WireJson::obj([
            ("mode", WireJson::Str(self.mode.as_str().to_owned())),
            ("from", opt_str(&self.from_handle)),
            (
                "snapshot",
                resolved_snap.map_or(opt_str(&self.snapshot), |s| WireJson::Str(s.to_owned())),
            ),
            (
                "targets",
                WireJson::Arr(self.targets.iter().cloned().map(WireJson::Str).collect()),
            ),
            ("interpretation", opt_str(&self.interpretation)),
            ("change", opt_str(&self.change)),
            ("adaptive", WireJson::Bool(self.adaptive)),
            ("trace", opt_str(&self.trace)),
            (
                "max_state_dims",
                WireJson::Obj(
                    self.max_state_dims
                        .iter()
                        .map(|(k, v)| (k.clone(), WireJson::Nat(*v as u64)))
                        .collect(),
                ),
            ),
            (
                "default_max_state_dim",
                self.default_max_state_dim
                    .map_or(WireJson::Null, |n| WireJson::Nat(n as u64)),
            ),
            ("compare", opt_str(&self.compare)),
            ("check_minimality", WireJson::Bool(self.check_minimality)),
            (
                "exposes",
                WireJson::Arr(self.exposes.iter().cloned().map(WireJson::Str).collect()),
            ),
        ])
        .to_canonical_json_line()
    }
}

/// `archsig plan-obs` コンパイル＆実行エントリポイント。
pub fn compile_and_run_plan_obs(
    ctx: &CompileCtx<'_>,
    req: &PlanObsRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    for t in &req.targets {
        resolve_named_decl(&ctx.ir.constraint_system.invariants, t, "target")?;
    }
    for e in &req.exposes {
        resolve_named_decl(&ctx.ir.visibility_cover.exposes, e, "expose")?;
    }
    if let Some(c) = &req.change {
        resolve_named_decl(&ctx.ir.change_model.changes, c, "change")?;
    }

    let resolved_snap = match req.mode {
        PlanObsMode::Needed | PlanObsMode::CheckFibers => {
            Some(resolve_target_snapshot(ctx.ir, req.snapshot.as_deref()).map_err(eval_err_to_ir)?)
        }
        PlanObsMode::FromHandle | PlanObsMode::Interpretation | PlanObsMode::FromTrace => {
            req.snapshot.clone()
        }
    };

    let canonical_args = req.canonical_args(resolved_snap.as_deref());
    let cache_key = make_cache_key(ctx, "plan-obs", &canonical_args);
    if !ctx.no_cache
        && let Some(sd) = ctx.state_dir
        && let Some(env) = load_cached_response(sd, &cache_key)?
        && let Some(h) = &env.handle
    {
        let ev = load_evidence(sd, h)?;
        return Ok((env, ev));
    }

    match req.mode {
        PlanObsMode::FromHandle => run_plan_obs_from_handle(ctx, req, &cache_key, &canonical_args),
        PlanObsMode::Needed => run_plan_obs_needed(
            ctx,
            resolved_snap.as_deref(),
            req,
            &cache_key,
            &canonical_args,
        ),
        PlanObsMode::CheckFibers => run_plan_obs_check_fibers(
            ctx,
            resolved_snap.as_deref(),
            req,
            &cache_key,
            &canonical_args,
        ),
        PlanObsMode::Interpretation => {
            run_plan_obs_interpretation(ctx, req, &cache_key, &canonical_args)
        }
        PlanObsMode::FromTrace => run_plan_obs_hankel(ctx, req, &cache_key, &canonical_args),
    }
}

fn run_plan_obs_from_handle(
    ctx: &CompileCtx<'_>,
    req: &PlanObsRequest,
    cache_key: &archsig_ir::store::CommandCacheKey,
    canonical_args: &str,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let raw_handle = req.from_handle.as_deref().ok_or_else(|| {
        IrError::usage("missing_handle", "`plan-obs --from` requires a handle ID")
    })?;
    let sd = ctx.state_dir.ok_or_else(|| {
        IrError::usage(
            "missing_state_dir",
            "`plan-obs --from` requires a state directory containing handles",
        )
    })?;
    let href = HandleRef::parse(raw_handle)?;
    let loaded = load_handle_checked(sd, &href, &ctx.ir.ir_digest)?;

    let mut slot_keys: BTreeSet<SlotKey> = loaded
        .stored
        .envelope
        .missing_slots
        .iter()
        .map(|ms| (ms.snapshot.clone(), ms.subject.clone(), ms.field.clone()))
        .collect();
    let snap_from_handle = loaded
        .stored
        .envelope
        .missing_slots
        .first()
        .map(|s| s.snapshot.clone())
        .or_else(|| req.snapshot.clone());

    if slot_keys.is_empty()
        && let Some(snap_id) = &snap_from_handle
        && let Some(snap) = ctx.ir.object_model.snapshots.get(snap_id)
    {
        for (subj_id, subj) in &snap.subjects {
            for (fname, fstate) in &subj.fields {
                if matches!(fstate, FieldState::Missing { .. }) {
                    slot_keys.insert((snap_id.clone(), subj_id.clone(), fname.clone()));
                }
            }
        }
    }

    let inputs_doc = WireJson::obj([
        ("from", WireJson::Str(href.handle.clone())),
        (
            "snapshot",
            snap_from_handle
                .as_ref()
                .map_or(WireJson::Null, |s| WireJson::Str(s.clone())),
        ),
    ]);
    let outcome = match plan_needed_observations(
        ctx.ir,
        snap_from_handle.as_deref(),
        &slot_keys,
        &req.targets,
        Some(ctx.control),
    ) {
        Ok(o) => o,
        Err(e) => {
            return handle_eval_error(
                ctx,
                EvalErrorHandleArgs {
                    command: "plan-obs",
                    canonical_args,
                    cache_key: Some(cache_key),
                    snap_id: snap_from_handle.as_deref(),
                    backends_used: vec![BackendKind::Needed, BackendKind::Observe],
                    inputs_doc,
                },
                e,
            );
        }
    };

    finalize_needed_outcome(
        ctx,
        cache_key,
        canonical_args,
        Some(raw_handle),
        &outcome,
        WireJson::obj([
            ("from", WireJson::Str(href.handle)),
            ("snapshot", WireJson::Str(outcome.snapshot_id.clone())),
        ]),
    )
}

fn run_plan_obs_needed(
    ctx: &CompileCtx<'_>,
    snap_opt: Option<&str>,
    req: &PlanObsRequest,
    cache_key: &archsig_ir::store::CommandCacheKey,
    canonical_args: &str,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let snap_id = resolve_target_snapshot(ctx.ir, snap_opt).map_err(eval_err_to_ir)?;
    let snap = ctx.ir.object_model.snapshots.get(&snap_id).ok_or_else(|| {
        IrError::usage("unknown_snapshot", format!("snapshot `{snap_id}` missing"))
    })?;

    let target_fields: BTreeSet<(String, String)> = req
        .targets
        .iter()
        .filter_map(|t| resolve_named_decl(&ctx.ir.constraint_system.invariants, t, "target").ok())
        .flat_map(|(_, inv)| inv.support_fields.iter().cloned())
        .collect();

    let mut slot_keys = BTreeSet::new();
    for (subj_id, subj) in &snap.subjects {
        for (fname, fstate) in &subj.fields {
            if !matches!(fstate, FieldState::Missing { .. }) {
                continue;
            }
            let relevant = target_fields.is_empty()
                || target_fields.iter().any(|(ent, fld)| {
                    fld == fname
                        && (ent == &subj.type_qname
                            || subj.type_qname.ends_with(&format!(".{ent}")))
                });
            if relevant {
                slot_keys.insert((snap_id.clone(), subj_id.clone(), fname.clone()));
            }
        }
    }

    let inputs_doc = WireJson::obj([("snapshot", WireJson::Str(snap_id.clone()))]);
    let outcome = match plan_needed_observations(
        ctx.ir,
        Some(&snap_id),
        &slot_keys,
        &req.targets,
        Some(ctx.control),
    ) {
        Ok(o) => o,
        Err(e) => {
            return handle_eval_error(
                ctx,
                EvalErrorHandleArgs {
                    command: "plan-obs",
                    canonical_args,
                    cache_key: Some(cache_key),
                    snap_id: Some(&snap_id),
                    backends_used: vec![BackendKind::Needed, BackendKind::Observe],
                    inputs_doc,
                },
                e,
            );
        }
    };

    finalize_needed_outcome(
        ctx,
        cache_key,
        canonical_args,
        None,
        &outcome,
        WireJson::obj([("snapshot", WireJson::Str(snap_id))]),
    )
}

fn finalize_needed_outcome(
    ctx: &CompileCtx<'_>,
    cache_key: &archsig_ir::store::CommandCacheKey,
    canonical_args: &str,
    from_handle: Option<&str>,
    outcome: &archsig_eval::observe::NeededObsOutcome,
    inputs_doc: WireJson,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let missing_slots: Vec<MissingSlot> = outcome
        .missing_slots
        .iter()
        .map(|s| MissingSlot {
            snapshot: s.snapshot.clone(),
            subject: s.subject.clone(),
            field: s.field.clone(),
            field_type: archsig_eval::slot_key_to_ir_type(
                ctx.ir,
                &(s.snapshot.clone(), s.subject.clone(), s.field.clone()),
            ),
            suggested_locations: s.suggested_locations.clone(),
        })
        .collect();

    let next_actions: Vec<NextAction> = outcome
        .missing_slots
        .iter()
        .map(|s| NextAction::RecordObservation {
            snapshot: s.snapshot.clone(),
            subject: s.subject.clone(),
            field: s.field.clone(),
            suggested_locations: s.suggested_locations.clone(),
            reason: format!(
                "observe missing slot `{}.{}` (cost {})",
                s.subject,
                s.field,
                s.observe_cost.to_display_string()
            ),
        })
        .collect();

    let candidates: Vec<CandidateEntry> = outcome
        .missing_slots
        .iter()
        .enumerate()
        .map(|(i, s)| CandidateEntry {
            index: i,
            kind: "needed_observation".to_owned(),
            label: format!("{}.{}.{}", s.snapshot, s.subject, s.field),
            cost: Some(s.observe_cost.to_display_string()),
            payload: WireJson::obj([
                ("snapshot", WireJson::Str(s.snapshot.clone())),
                ("subject", WireJson::Str(s.subject.clone())),
                ("field", WireJson::Str(s.field.clone())),
                (
                    "observe_cost",
                    WireJson::Str(s.observe_cost.to_display_string()),
                ),
            ]),
        })
        .collect();

    let mut certificates = BTreeMap::new();
    certificates.insert(
        "needed_observations".to_owned(),
        WireJson::obj([
            ("snapshot", WireJson::Str(outcome.snapshot_id.clone())),
            (
                "minimal_for_feasibility",
                WireJson::Arr(
                    outcome
                        .minimal_for_feasibility
                        .iter()
                        .map(|(sn, su, fl)| WireJson::Str(format!("{sn}.{su}.{fl}")))
                        .collect(),
                ),
            ),
            (
                "minimal_for_assignment",
                WireJson::Arr(
                    outcome
                        .minimal_for_assignment
                        .iter()
                        .map(|(sn, su, fl)| WireJson::Str(format!("{sn}.{su}.{fl}")))
                        .collect(),
                ),
            ),
        ]),
    );

    let summary = match from_handle {
        Some(h) => format!(
            "plan-obs --from {h}: {} needed observation(s) on `{}`",
            missing_slots.len(),
            outcome.snapshot_id
        ),
        None => format!(
            "plan-obs ({}): {} needed observation(s)",
            outcome.snapshot_id,
            missing_slots.len()
        ),
    };

    finalize_compute_outcome(
        ctx,
        Some(cache_key),
        ComputeOutcomeArgs {
            command: "plan-obs",
            canonical_args,
            verdict: Verdict::Established,
            interrupt_kind: None,
            summary,
            findings: Vec::new(),
            candidates,
            missing_slots,
            next_actions,
            scope_kind: ProofScopeKind::PartialEvaluation,
            backends_used: vec![BackendKind::Needed, BackendKind::Observe],
            applicability_satisfied: true,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: true,
            caveat: "cost-ordered missing observation schedule for partial evaluation".to_owned(),
            applicability_checks: Vec::new(),
            certificates,
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
            inputs_doc,
        },
    )
}

fn run_plan_obs_check_fibers(
    ctx: &CompileCtx<'_>,
    snap_opt: Option<&str>,
    req: &PlanObsRequest,
    cache_key: &archsig_ir::store::CommandCacheKey,
    canonical_args: &str,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    if req.targets.is_empty() {
        return Err(IrError::usage(
            "missing_target",
            "`plan-obs --check-fibers` requires at least one `--target <invariant>`",
        ));
    }
    let init_inputs_doc = WireJson::obj([
        (
            "snapshot",
            snap_opt.map_or(WireJson::Null, |s| WireJson::Str(s.to_owned())),
        ),
        (
            "targets",
            WireJson::Arr(req.targets.iter().cloned().map(WireJson::Str).collect()),
        ),
        (
            "exposes",
            WireJson::Arr(req.exposes.iter().cloned().map(WireJson::Str).collect()),
        ),
    ]);

    let mut findings = Vec::new();
    let mut target_certs = Vec::new();
    let mut resolved_snap_id = snap_opt.unwrap_or_default().to_owned();
    let mut observers_out = req.exposes.clone();
    let mut total_checked = 0usize;

    for target in &req.targets {
        let outcome = match check_fiber_sufficiency(
            ctx.ir,
            snap_opt,
            &req.exposes,
            target,
            Some(ctx.control),
        ) {
            Ok(o) => o,
            Err(e) => {
                return handle_eval_error(
                    ctx,
                    EvalErrorHandleArgs {
                        command: "plan-obs",
                        canonical_args,
                        cache_key: Some(cache_key),
                        snap_id: snap_opt,
                        backends_used: vec![BackendKind::CheckFibers],
                        inputs_doc: init_inputs_doc,
                    },
                    e,
                );
            }
        };
        resolved_snap_id = outcome.snapshot_id.clone();
        observers_out = outcome.observers.clone();
        let sufficient = matches!(outcome.status, FiberCheckStatus::Established { .. });
        match &outcome.status {
            FiberCheckStatus::Established { checked_subjects } => {
                total_checked += checked_subjects;
            }
            FiberCheckStatus::Refuted { counterexamples } => {
                for (i, cx) in counterexamples.iter().enumerate() {
                    let obs_map = cx
                        .expose_values
                        .iter()
                        .map(|(k, vals)| {
                            (
                                k.clone(),
                                WireJson::Arr(
                                    vals.iter()
                                        .map(|v| WireJson::Str(format_ir_value(v)))
                                        .collect(),
                                ),
                            )
                        })
                        .collect();
                    findings.push(Finding {
                        id: format!("plan-obs.check-fibers.{}.{i}", outcome.target_qname),
                        kind: FindingKind::VisibilityGap,
                        severity: Severity::Blocking,
                        code: "fiber_separation_counterexample".to_owned(),
                        title: format!(
                            "subjects `{}` (pass) and `{}` (fail) on `{}` agree on exposed observers",
                            cx.true_subject, cx.false_subject, outcome.target_qname
                        ),
                        detail: WireJson::obj([
                            ("target", WireJson::Str(outcome.target_qname.clone())),
                            ("true_subject", WireJson::Str(cx.true_subject.clone())),
                            ("false_subject", WireJson::Str(cx.false_subject.clone())),
                            ("expose_values", WireJson::Obj(obs_map)),
                        ]),
                        locations: cx.locations.clone(),
                    });
                }
            }
        }
        target_certs.push(WireJson::obj([
            ("target", WireJson::Str(outcome.target_qname)),
            ("sufficient", WireJson::Bool(sufficient)),
        ]));
    }

    let verdict = if findings.is_empty() {
        Verdict::Established
    } else {
        Verdict::Refuted
    };
    let next_actions = if verdict == Verdict::Refuted {
        vec![NextAction::AskHuman {
            gate: HumanGate::AdoptRequiredLaw,
            options: vec![
                "expose_missing_field".to_owned(),
                "strengthen_expose".to_owned(),
            ],
            reason: "exposed interface does not separate satisfying vs violating subjects"
                .to_owned(),
        }]
    } else {
        Vec::new()
    };
    let summary = if verdict == Verdict::Established {
        format!(
            "plan-obs --check-fibers ({}): sufficient across {} target(s), {total_checked} subject check(s)",
            req.targets.join(", "),
            req.targets.len()
        )
    } else {
        format!(
            "plan-obs --check-fibers ({}): {} visibility gap counterexample(s)",
            req.targets.join(", "),
            findings.len()
        )
    };

    let mut certificates = BTreeMap::new();
    let inputs_doc = WireJson::obj([
        ("snapshot", WireJson::Str(resolved_snap_id.clone())),
        (
            "targets",
            WireJson::Arr(req.targets.iter().cloned().map(WireJson::Str).collect()),
        ),
        (
            "exposes",
            WireJson::Arr(observers_out.iter().cloned().map(WireJson::Str).collect()),
        ),
    ]);

    if findings.is_empty()
        && let Some(early) = collect_check_fibers_undetermined(
            ctx,
            req,
            cache_key,
            canonical_args,
            &resolved_snap_id,
            total_checked,
            &inputs_doc,
        )?
    {
        return Ok(early);
    }

    certificates.insert(
        "check_fibers".to_owned(),
        WireJson::obj([
            ("snapshot", WireJson::Str(resolved_snap_id)),
            ("targets", WireJson::Arr(target_certs)),
            (
                "observers",
                WireJson::Arr(observers_out.into_iter().map(WireJson::Str).collect()),
            ),
            (
                "sufficient",
                WireJson::Bool(verdict == Verdict::Established),
            ),
        ]),
    );

    finalize_compute_outcome(
        ctx,
        Some(cache_key),
        ComputeOutcomeArgs {
            command: "plan-obs",
            canonical_args,
            verdict,
            interrupt_kind: None,
            summary,
            findings,
            candidates: Vec::new(),
            missing_slots: Vec::new(),
            next_actions,
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: vec![BackendKind::CheckFibers],
            applicability_satisfied: true,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: true,
            caveat: "fiber equality vs target invariant separation check".to_owned(),
            applicability_checks: Vec::new(),
            certificates,
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
            inputs_doc,
        },
    )
}

fn collect_check_fibers_undetermined(
    ctx: &CompileCtx<'_>,
    req: &PlanObsRequest,
    cache_key: &archsig_ir::store::CommandCacheKey,
    canonical_args: &str,
    snap_id: &str,
    total_checked: usize,
    inputs_doc: &WireJson,
) -> IrResult<Option<(ResponseEnvelope, EvidenceDoc)>> {
    let snap = ctx.ir.object_model.snapshots.get(snap_id).ok_or_else(|| {
        IrError::usage("unknown_snapshot", format!("snapshot `{snap_id}` missing"))
    })?;
    let mut missing_slot_keys: BTreeSet<SlotKey> = BTreeSet::new();
    let mut non_unobs_undet: Option<(UndeterminedCode, String)> = None;

    for target in &req.targets {
        let (_, inv) = resolve_named_decl(&ctx.ir.constraint_system.invariants, target, "target")?;
        let Some((param_name, param_ty)) = inv.entity_params.first() else {
            continue;
        };
        let target_tq = resolve_entity_type_name(param_ty);
        for (sid, subj) in &snap.subjects {
            if !target_tq.is_some_and(|tq| {
                subj.type_qname == tq || subj.type_qname.ends_with(&format!(".{tq}"))
            }) {
                continue;
            }
            let bindings =
                BTreeMap::from([(param_name.clone(), (snap_id.to_owned(), sid.clone()))]);
            let outcomes = match evaluate_invariants(
                ctx.ir,
                &VerifyEvalOptions {
                    snapshot: Some(snap_id.to_owned()),
                    targets: vec![inv.qname.clone()],
                    bindings,
                    overlay: None,
                },
                Some(ctx.control),
            ) {
                Ok(o) => o,
                Err(e) => {
                    return handle_eval_error(
                        ctx,
                        EvalErrorHandleArgs {
                            command: "plan-obs",
                            canonical_args,
                            cache_key: Some(cache_key),
                            snap_id: Some(snap_id),
                            backends_used: vec![BackendKind::CheckFibers],
                            inputs_doc: inputs_doc.clone(),
                        },
                        e,
                    )
                    .map(Some);
                }
            };
            if let Some(first) = outcomes.first()
                && let InvariantStatus::Undetermined {
                    code,
                    missing_slots,
                    detail,
                    ..
                } = &first.status
            {
                if !missing_slots.is_empty() || *code == UndeterminedCode::UnobservedDependency {
                    missing_slot_keys.extend(missing_slots.iter().cloned());
                } else if non_unobs_undet.is_none() {
                    non_unobs_undet = Some((*code, detail.clone()));
                }
                continue;
            }
            collect_observer_missing_for_subject(
                ctx,
                snap_id,
                snap,
                sid,
                &req.exposes,
                &mut missing_slot_keys,
            )?;
        }
    }

    if !missing_slot_keys.is_empty() {
        let missing = slot_keys_to_missing_slots(ctx.ir, snap_id, &missing_slot_keys);
        let actions: Vec<NextAction> = missing
            .iter()
            .map(|m| NextAction::RecordObservation {
                snapshot: m.snapshot.clone(),
                subject: m.subject.clone(),
                field: m.field.clone(),
                suggested_locations: m.suggested_locations.clone(),
                reason: format!(
                    "observe missing slot `{}.{}` required for `--check-fibers`",
                    m.subject, m.field
                ),
            })
            .collect();
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "plan-obs",
                canonical_args,
                code: UndeterminedCode::UnobservedDependency,
                detail: "target invariant or exposed observers depend on unobserved snapshot slots"
                    .to_owned(),
                backends_used: vec![BackendKind::CheckFibers],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: false,
                missing_slots: missing,
                next_actions: actions,
                inputs_doc: inputs_doc.clone(),
            },
        )
        .map(Some);
    }
    if let Some((code, detail)) = non_unobs_undet {
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "plan-obs",
                canonical_args,
                code,
                detail,
                backends_used: vec![BackendKind::CheckFibers],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: false,
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc: inputs_doc.clone(),
            },
        )
        .map(Some);
    }
    if total_checked == 0 {
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "plan-obs",
                canonical_args,
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: "no applicable subjects were evaluated for `--check-fibers`".to_owned(),
                backends_used: vec![BackendKind::CheckFibers],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: false,
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc: inputs_doc.clone(),
            },
        )
        .map(Some);
    }
    Ok(None)
}

fn collect_observer_missing_for_subject(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    snap: &archsig_ir::model::IrSnapshot,
    sid: &str,
    observers: &[String],
    out_missing: &mut BTreeSet<SlotKey>,
) -> IrResult<()> {
    for obs_name in observers {
        let mut trace = EvalTrace::default();
        if let Ok((_, ex)) =
            resolve_named_decl(&ctx.ir.visibility_cover.exposes, obs_name, "expose")
        {
            let Some((pname, _)) = ex.params.first() else {
                continue;
            };
            let ev_ctx = EvalCtx {
                ir: ctx.ir,
                snapshot_id: snap_id,
                overlay: None,
                post_overlay: None,
                module_name: &ex.module,
                using_schemas: &snap.using_schemas,
                control: Some(ctx.control),
            };
            let env = BTreeMap::from([(
                pname.clone(),
                EvalVal::Known(IrValue::SubjectRef {
                    snapshot: snap_id.to_owned(),
                    subject: sid.to_owned(),
                }),
            )]);
            for cl in &ex.raw_ast.clauses {
                if let ExposeClause::Reads { exprs, .. } = cl {
                    for e in exprs {
                        if let EvalVal::Unknown { missing_slots } =
                            eval_expr(&ev_ctx, e, &env, &mut trace, 0).map_err(eval_err_to_ir)?
                        {
                            out_missing.extend(missing_slots);
                        }
                    }
                }
            }
        } else if let Ok((_, v)) =
            resolve_named_decl(&ctx.ir.visibility_cover.views, obs_name, "view")
            && let Some((pname, _)) = v.params.first()
        {
            let ev_ctx = EvalCtx {
                ir: ctx.ir,
                snapshot_id: snap_id,
                overlay: None,
                post_overlay: None,
                module_name: &v.module,
                using_schemas: &snap.using_schemas,
                control: Some(ctx.control),
            };
            let env = BTreeMap::from([(
                pname.clone(),
                EvalVal::Known(IrValue::SubjectRef {
                    snapshot: snap_id.to_owned(),
                    subject: sid.to_owned(),
                }),
            )]);
            if let EvalVal::Unknown { missing_slots } =
                eval_expr(&ev_ctx, &v.raw_ast.body, &env, &mut trace, 0).map_err(eval_err_to_ir)?
            {
                out_missing.extend(missing_slots);
            }
        }
    }
    Ok(())
}
