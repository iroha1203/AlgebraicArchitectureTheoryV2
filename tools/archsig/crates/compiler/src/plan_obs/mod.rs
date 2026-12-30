//! Stage B-4 パス 5 `plan-obs`: 欠測観測・複数解釈・ブラックボックス実現の追加観測計画（`computations.md §2.5`）。

pub(crate) mod coverage;
pub(crate) mod fibers;
pub(crate) mod goal;
pub(crate) mod hankel;
pub(crate) mod hankel_handle;
pub(crate) mod hankel_law;
pub(crate) mod hankel_test_cases;
pub(crate) mod interp;
pub(crate) mod interp_candidates;
pub(crate) mod interp_lower;
pub(crate) mod interp_scheme;
pub(crate) mod observe;
pub(crate) mod op_graph;
pub(crate) mod spectral_monodromy;
pub(crate) mod test_cases;

use crate::plan_obs::coverage::run_plan_obs_coverage;
use crate::plan_obs::fibers::run_plan_obs_check_fibers;
use crate::plan_obs::hankel::run_plan_obs_hankel;
use crate::plan_obs::interp::run_plan_obs_interpretation;
use crate::plan_obs::op_graph::run_plan_obs_op_graph;
use crate::plan_obs::test_cases::run_plan_obs_test_cases;
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, EvalErrorHandleArgs, eval_err_to_ir, finalize_compute_outcome,
    finalize_interrupted, handle_eval_error, make_cache_key, try_load_cached_compute,
};
use archsig_eval::{SlotKey, plan_needed_observations, resolve_target_snapshot};
use archsig_ir::model::FieldState;
use archsig_ir::store::{HandleRef, LoadedHandle, load_handle_checked};
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, IrError, IrResult, MissingSlot, NextAction,
    ProofScopeKind, ResponseEnvelope, Verdict, WireJson, WireJsonExt, resolve_named_decl,
};
use std::collections::{BTreeMap, BTreeSet};

/// `archsig plan-obs` 実行モード。
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PlanObsMode {
    FromHandle,
    #[default]
    Needed,
    Interpretation,
    FromTrace,
    CheckFibers,
    TestCases,
    Coverage,
    OpGraph,
}

impl PlanObsMode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::FromHandle => "from_handle",
            Self::Needed => "needed",
            Self::Interpretation => "interpretation",
            Self::FromTrace => "from_trace",
            Self::CheckFibers => "check_fibers",
            Self::TestCases => "test_cases",
            Self::Coverage => "coverage",
            Self::OpGraph => "op_graph",
        }
    }
}

/// `archsig plan-obs --goal` の目標粒度（B1）。
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PlanObsGoal {
    Detect,
    Decide,
    Repair,
    Identify,
}

impl PlanObsGoal {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Detect => "detect",
            Self::Decide => "decide",
            Self::Repair => "repair",
            Self::Identify => "identify",
        }
    }

    pub fn parse(raw: &str) -> IrResult<Self> {
        match raw.trim() {
            "detect" => Ok(Self::Detect),
            "decide" => Ok(Self::Decide),
            "repair" => Ok(Self::Repair),
            "identify" => Ok(Self::Identify),
            other => Err(IrError::usage(
                "invalid_flag_value",
                format!(
                    "unsupported `--goal` value `{other}`; expected one of `detect`, `decide`, `repair`, `identify`"
                ),
            )),
        }
    }
}

/// `archsig plan-obs` 実行要求。
#[derive(Clone, Debug, Default)]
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
    pub goal: Option<PlanObsGoal>,
    pub observations: Vec<(String, String)>,
    pub max_strata: Option<usize>,
    pub predict_words: Vec<String>,
    pub law_module: Option<String>,
    pub from_diff: Option<String>,
    pub from_tla: Option<String>,
    pub on_handle: Option<String>,
}

impl PlanObsRequest {
    pub fn canonical_args(&self, resolved_snap: Option<&str>) -> String {
        let opt_str = |v: &Option<String>| -> WireJson {
            v.as_ref()
                .map_or(WireJson::Null, |s| WireJson::Str(s.clone()))
        };
        let mut pairs = vec![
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
        ];
        if let Some(goal) = self.goal {
            pairs.push(("goal", WireJson::Str(goal.as_str().to_owned())));
        }
        if !self.observations.is_empty() {
            pairs.push((
                "observations",
                WireJson::Arr(
                    self.observations
                        .iter()
                        .map(|(k, v)| WireJson::Str(format!("{k}={v}")))
                        .collect(),
                ),
            ));
        }
        if let Some(ms) = self.max_strata {
            pairs.push(("max_strata", WireJson::Nat(ms as u64)));
        }
        if !self.predict_words.is_empty() {
            pairs.push((
                "predict_words",
                WireJson::Arr(
                    self.predict_words
                        .iter()
                        .cloned()
                        .map(WireJson::Str)
                        .collect(),
                ),
            ));
        }
        if let Some(lm) = &self.law_module {
            pairs.push(("law_module", WireJson::Str(lm.clone())));
        }
        if let Some(fd) = &self.from_diff {
            pairs.push(("from_diff", WireJson::Str(fd.clone())));
        }
        if let Some(ft) = &self.from_tla {
            pairs.push(("from_tla", WireJson::Str(ft.clone())));
        }
        if let Some(oh) = &self.on_handle {
            pairs.push(("on_handle", WireJson::Str(oh.clone())));
        }
        WireJson::obj(pairs).to_canonical_json_line()
    }
}

/// `archsig plan-obs` コンパイル＆実行エントリポイント。
pub fn compile_and_run_plan_obs(
    ctx: &CompileCtx<'_>,
    req: &PlanObsRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let limits = if let Some(ms) = req.max_strata {
        let mut l = ctx.ir.limits.clone();
        l.max_constructible_strata = ms;
        l.max_combined_strata = ms;
        l
    } else {
        ctx.ir.limits.clone()
    };
    archsig_shigure::control::run_with_context(&limits, ctx.control, || {
        compile_and_run_plan_obs_inner(ctx, req)
    })
}

fn compile_and_run_plan_obs_inner(
    ctx: &CompileCtx<'_>,
    req: &PlanObsRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    for t in &req.targets {
        resolve_named_decl(&ctx.ir.constraint_system.invariants, t, "target")?;
    }
    for e in &req.exposes {
        if let Err(err) = resolve_named_decl(&ctx.ir.visibility_cover.exposes, e, "expose") {
            let allow_view_or_slot = matches!(
                req.mode,
                PlanObsMode::CheckFibers
                    | PlanObsMode::Interpretation
                    | PlanObsMode::FromHandle
                    | PlanObsMode::Coverage
            );
            if !allow_view_or_slot || err.code == "ambiguous_expose" {
                return Err(err);
            }
            if let Err(verr) = resolve_named_decl(&ctx.ir.visibility_cover.views, e, "view") {
                if verr.code == "ambiguous_view"
                    || !matches!(
                        req.mode,
                        PlanObsMode::Interpretation
                            | PlanObsMode::FromHandle
                            | PlanObsMode::Coverage
                    )
                {
                    return Err(verr);
                }
                if !e.contains('.') {
                    return Err(verr);
                }
            }
        }
    }
    if let Some(c) = &req.change {
        resolve_named_decl(&ctx.ir.change_model.changes, c, "change")?;
    }

    let resolved_snap = match req.mode {
        PlanObsMode::Needed | PlanObsMode::CheckFibers => {
            Some(resolve_target_snapshot(ctx.ir, req.snapshot.as_deref()).map_err(eval_err_to_ir)?)
        }
        PlanObsMode::FromHandle
        | PlanObsMode::Interpretation
        | PlanObsMode::FromTrace
        | PlanObsMode::TestCases
        | PlanObsMode::Coverage
        | PlanObsMode::OpGraph => req.snapshot.clone(),
    };

    let mut preloaded_realization = None;
    let mut preloaded_diff: Option<crate::shigure_bridge::LoadedDiffImpact> = None;
    let preloaded_handle = match req.mode {
        PlanObsMode::FromHandle => {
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
            Some((href, loaded))
        }
        PlanObsMode::Interpretation => {
            let interp_id = req.interpretation.as_deref().ok_or_else(|| {
                IrError::usage(
                    "missing_interpretation",
                    "`plan-obs --interpretation` requires an interpretation ID",
                )
            })?;
            if !ctx
                .ir
                .candidate_family
                .interpretations
                .contains_key(interp_id)
            {
                return Err(IrError::usage(
                    "unknown_interpretation",
                    format!("interpretation `{interp_id}` not found"),
                ));
            }
            None
        }
        PlanObsMode::FromTrace => {
            let trace_id = req.trace.as_deref().ok_or_else(|| {
                IrError::usage(
                    "missing_trace",
                    "`plan-obs --from-trace` requires a trace ID",
                )
            })?;
            if !ctx.ir.operation_system.traces.contains_key(trace_id) {
                return Err(IrError::usage(
                    "unknown_trace",
                    format!("trace `{trace_id}` not found"),
                ));
            }
            None
        }
        PlanObsMode::TestCases => {
            // キャッシュ照会より前に先行ハンドル（`--from-diff` / `--from-tla` / `--on`）の検証・陳腐化検査を必ず通過させる
            if let Some(raw_diff) = req.from_diff.as_deref() {
                let sd = ctx.state_dir.ok_or_else(|| {
                    IrError::usage(
                        "missing_state_dir",
                        "`plan-obs --test-cases --from-diff` requires a persistent state directory",
                    )
                })?;
                preloaded_diff = Some(crate::shigure_bridge::load_and_validate_diff_handle(
                    sd,
                    raw_diff,
                    &ctx.ir.ir_digest,
                    true,
                )?);
            } else if let Some(raw_tla) = req.from_tla.as_deref() {
                let sd = ctx.state_dir.ok_or_else(|| {
                    IrError::usage(
                        "missing_state_dir",
                        "`plan-obs --test-cases --from-tla` requires a state directory",
                    )
                })?;
                let href = HandleRef::parse(raw_tla)?;
                let _ = load_handle_checked(sd, &href, &ctx.ir.ir_digest)?;
            }
            if let Some(raw_on) = req.on_handle.as_deref() {
                let sd = ctx.state_dir.ok_or_else(|| {
                    IrError::usage(
                        "missing_state_dir",
                        "`plan-obs --test-cases --on` requires a state directory",
                    )
                })?;
                let (href, loaded, mr_opt) =
                    archsig_ir::load_minimal_realization_opt(sd, raw_on, &ctx.ir.ir_digest)?;
                if let Some(mr) = mr_opt {
                    preloaded_realization = Some((href.handle.clone(), mr));
                    None
                } else {
                    Some((href, loaded))
                }
            } else {
                None
            }
        }
        PlanObsMode::Coverage => {
            if let Some(interp_id) = req.interpretation.as_deref()
                && !ctx
                    .ir
                    .candidate_family
                    .interpretations
                    .contains_key(interp_id)
            {
                return Err(IrError::usage(
                    "unknown_interpretation",
                    format!("interpretation `{interp_id}` not found"),
                ));
            }
            None
        }
        PlanObsMode::Needed | PlanObsMode::CheckFibers | PlanObsMode::OpGraph => None,
    };

    let canonical_args = req.canonical_args(resolved_snap.as_deref());
    let cache_key = make_cache_key(ctx, "plan-obs", &canonical_args);
    if let Some(hit) = try_load_cached_compute(ctx, &cache_key)? {
        return Ok(hit);
    }

    match req.mode {
        PlanObsMode::FromHandle => {
            let (href, loaded) = preloaded_handle.ok_or_else(|| {
                IrError::internal(
                    "missing_handle",
                    "preloaded handle missing for plan-obs --from",
                )
            })?;
            run_plan_obs_from_handle(ctx, req, &href, &loaded, &cache_key, &canonical_args)
        }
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
        PlanObsMode::TestCases => {
            if let Some((hid, mr)) = preloaded_realization {
                return crate::plan_obs::hankel_test_cases::run_plan_obs_test_cases_on_realization(
                    ctx,
                    &mr,
                    &hid,
                    req,
                    &cache_key,
                    &canonical_args,
                );
            }
            if let Some((href, loaded)) = preloaded_handle {
                let ov = archsig_ir::extract_overlay_from_handle(&loaded, &href)?;
                let target_snap = req.snapshot.as_deref().or(ov.snapshot_id.as_deref());
                let sid = resolve_target_snapshot(ctx.ir, target_snap).map_err(eval_err_to_ir)?;
                crate::plan_obs::hankel_handle::validate_overlay_for_target_snapshot(
                    ctx.ir,
                    &sid,
                    &ov,
                    &href.handle,
                )?;
                let synth_ir =
                    crate::plan_obs::hankel_handle::apply_overlay_to_ir(ctx.ir, &sid, &ov);
                let mut sub_ctx = *ctx;
                sub_ctx.ir = &synth_ir;
                let mut sub_req = req.clone();
                sub_req.snapshot = Some(sid);
                return run_plan_obs_test_cases(
                    &sub_ctx,
                    &sub_req,
                    &cache_key,
                    &canonical_args,
                    preloaded_diff,
                );
            }
            run_plan_obs_test_cases(ctx, req, &cache_key, &canonical_args, preloaded_diff)
        }
        PlanObsMode::Coverage => run_plan_obs_coverage(ctx, req, &cache_key, &canonical_args),
        PlanObsMode::OpGraph => run_plan_obs_op_graph(ctx, &canonical_args, &cache_key, req),
    }
}

fn load_solve_handle_change(
    ctx: &CompileCtx<'_>,
    loaded: &LoadedHandle,
    href: &HandleRef,
) -> Option<String> {
    if loaded.stored.command != "solve" {
        return None;
    }
    let sd = ctx.state_dir?;
    let ev = archsig_ir::store::load_evidence(sd, &href.handle).ok()?;
    let ch = ev
        .inputs
        .as_obj("evidence.inputs")
        .ok()?
        .get("change")?
        .as_str("evidence.inputs.change")
        .ok()?;
    ctx.ir
        .change_model
        .changes
        .contains_key(ch)
        .then(|| ch.to_owned())
}

fn collect_needed_target_fields(
    ctx: &CompileCtx<'_>,
    targets: &[String],
    effective_change: Option<&str>,
) -> IrResult<BTreeSet<(String, String)>> {
    let mut fields = BTreeSet::new();
    for t in targets {
        let (_, inv) = resolve_named_decl(&ctx.ir.constraint_system.invariants, t, "target")?;
        fields.extend(inv.support_fields.iter().cloned());
    }
    if !fields.is_empty()
        && let Some(ch_name) = effective_change
        && let Ok((_, ch)) = resolve_named_decl(&ctx.ir.change_model.changes, ch_name, "change")
    {
        fields.extend(ch.target_fields.iter().cloned());
    }
    Ok(fields)
}

fn run_plan_obs_from_handle(
    ctx: &CompileCtx<'_>,
    req: &PlanObsRequest,
    href: &HandleRef,
    loaded: &LoadedHandle,
    cache_key: &archsig_ir::store::CommandCacheKey,
    canonical_args: &str,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    if let Some(res) = crate::plan_obs::observe::try_run_plan_obs_from_interp_handle(
        ctx,
        req,
        href,
        loaded,
        cache_key,
        canonical_args,
    )? {
        return Ok(res);
    }
    let effective_change = req
        .change
        .clone()
        .or_else(|| load_solve_handle_change(ctx, loaded, href));
    let target_fields =
        collect_needed_target_fields(ctx, &req.targets, effective_change.as_deref())?;

    let mut slot_keys: BTreeSet<SlotKey> = loaded
        .stored
        .envelope
        .missing_slots
        .iter()
        .map(|ms| SlotKey::from_display_field(&ms.snapshot, &ms.subject, &ms.field))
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
        slot_keys = collect_snapshot_missing_slot_keys(snap_id, snap, &BTreeSet::new());
    }

    if !target_fields.is_empty() {
        slot_keys.retain(|sk| {
            ctx.ir
                .object_model
                .snapshots
                .get(&sk.snapshot)
                .and_then(|s| s.subjects.get(&sk.subject))
                .is_some_and(|subj| {
                    target_fields.iter().any(|(ent, fld)| {
                        *fld == sk.field
                            && (ent == &subj.type_qname
                                || subj.type_qname.ends_with(&format!(".{ent}")))
                    })
                })
        });
    }

    let mut input_pairs = vec![
        ("from", WireJson::Str(href.handle.clone())),
        (
            "snapshot",
            snap_from_handle
                .as_ref()
                .map_or(WireJson::Null, |s| WireJson::Str(s.clone())),
        ),
    ];
    if let Some(ch) = &effective_change {
        input_pairs.push(("change", WireJson::Str(ch.clone())));
    }
    let inputs_doc = WireJson::obj(input_pairs);
    let outcome = match plan_needed_observations(
        ctx.ir,
        snap_from_handle.as_deref(),
        &slot_keys,
        &[],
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

    let mut final_inputs = vec![
        ("from", WireJson::Str(href.handle.clone())),
        ("snapshot", WireJson::Str(outcome.snapshot_id.clone())),
    ];
    if let Some(ch) = &effective_change {
        final_inputs.push(("change", WireJson::Str(ch.clone())));
    }
    finalize_needed_outcome(
        ctx,
        NeededOutcomeArgs {
            cache_key,
            canonical_args,
            from_handle: req.from_handle.as_deref(),
            req,
            effective_change: effective_change.as_deref(),
            outcome: &outcome,
            inputs_doc: WireJson::obj(final_inputs),
        },
    )
}

fn collect_snapshot_missing_slot_keys(
    snap_id: &str,
    snap: &archsig_ir::model::IrSnapshot,
    target_fields: &BTreeSet<(String, String)>,
) -> BTreeSet<SlotKey> {
    let mut slot_keys = BTreeSet::new();
    let is_relevant = |subj: &archsig_ir::model::IrSubject, fname: &str| -> bool {
        target_fields.is_empty()
            || target_fields.iter().any(|(ent, fld)| {
                fld == fname
                    && (ent == &subj.type_qname || subj.type_qname.ends_with(&format!(".{ent}")))
            })
    };
    for (subj_id, subj) in &snap.subjects {
        for (fname, fstate) in &subj.fields {
            if matches!(fstate, FieldState::Missing { .. }) && is_relevant(subj, fname) {
                slot_keys.insert(SlotKey::new(snap_id, subj_id, fname));
            }
        }
        for (fname, mkeys) in &subj.missing_map_keys {
            if !is_relevant(subj, fname) {
                continue;
            }
            for mk in mkeys {
                slot_keys.insert(SlotKey::with_map_key(snap_id, subj_id, fname, mk));
            }
        }
    }
    slot_keys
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

    let target_fields = collect_needed_target_fields(ctx, &req.targets, req.change.as_deref())?;

    let slot_keys = collect_snapshot_missing_slot_keys(&snap_id, snap, &target_fields);

    let mut input_pairs = vec![("snapshot", WireJson::Str(snap_id.clone()))];
    if let Some(ch) = &req.change {
        input_pairs.push(("change", WireJson::Str(ch.clone())));
    }
    let inputs_doc = WireJson::obj(input_pairs.clone());
    let outcome = match plan_needed_observations(
        ctx.ir,
        Some(&snap_id),
        &slot_keys,
        &[],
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
        NeededOutcomeArgs {
            cache_key,
            canonical_args,
            from_handle: None,
            req,
            effective_change: req.change.as_deref(),
            outcome: &outcome,
            inputs_doc: WireJson::obj(input_pairs),
        },
    )
}

struct NeededOutcomeArgs<'a> {
    cache_key: &'a archsig_ir::store::CommandCacheKey,
    canonical_args: &'a str,
    from_handle: Option<&'a str>,
    req: &'a PlanObsRequest,
    effective_change: Option<&'a str>,
    outcome: &'a archsig_eval::observe::NeededObsOutcome,
    inputs_doc: WireJson,
}

fn finalize_needed_outcome(
    ctx: &CompileCtx<'_>,
    args: NeededOutcomeArgs<'_>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let NeededOutcomeArgs {
        cache_key,
        canonical_args,
        from_handle,
        req,
        effective_change,
        outcome,
        inputs_doc,
    } = args;
    let missing_slots: Vec<MissingSlot> = outcome
        .missing_slots
        .iter()
        .map(|s| MissingSlot {
            snapshot: s.snapshot.clone(),
            subject: s.subject.clone(),
            field: s.field.clone(),
            field_type: archsig_eval::slot_key_to_ir_type(
                ctx.ir,
                &SlotKey::from_display_field(&s.snapshot, &s.subject, &s.field),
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
                        .map(|sk| {
                            WireJson::Str(format!(
                                "{}.{}.{}",
                                sk.snapshot,
                                sk.subject,
                                sk.display_field()
                            ))
                        })
                        .collect(),
                ),
            ),
            (
                "minimal_for_assignment",
                WireJson::Arr(
                    outcome
                        .minimal_for_assignment
                        .iter()
                        .map(|sk| {
                            WireJson::Str(format!(
                                "{}.{}.{}",
                                sk.snapshot,
                                sk.subject,
                                sk.display_field()
                            ))
                        })
                        .collect(),
                ),
            ),
        ]),
    );

    let slot_key_set: BTreeSet<SlotKey> = outcome
        .missing_slots
        .iter()
        .map(|s| SlotKey::from_display_field(&s.snapshot, &s.subject, &s.field))
        .collect();
    let qh_exec = if let Some(ch) = effective_change {
        let ch_qname = resolve_named_decl(&ctx.ir.change_model.changes, ch, "change")?.0;
        crate::partial_quantifier::analyze_repair_quantifier_hierarchy(
            ctx,
            &outcome.snapshot_id,
            ch_qname,
            &req.targets,
            &BTreeMap::new(),
            &slot_key_set,
        )?
    } else {
        crate::partial_quantifier::analyze_verify_quantifier_hierarchy(
            ctx,
            &outcome.snapshot_id,
            &req.targets,
            &slot_key_set,
        )?
    };
    let qh_report = match qh_exec {
        crate::partial_quantifier::QuantifierReportOutcome::Ready(r) => Some(*r),
        crate::partial_quantifier::QuantifierReportOutcome::Unavailable => None,
        crate::partial_quantifier::QuantifierReportOutcome::Interrupted(signal, det) => {
            return finalize_interrupted(
                ctx,
                "plan-obs",
                canonical_args,
                signal,
                det,
                vec![
                    BackendKind::Needed,
                    BackendKind::Observe,
                    BackendKind::Partial,
                ],
                inputs_doc,
            );
        }
    };

    let mut backends_used = vec![BackendKind::Needed, BackendKind::Observe];
    let mut applicability_checks = Vec::new();
    let mut applicability_satisfied = true;
    if let Some(qh) = qh_report {
        certificates.insert("quantifier_hierarchy".to_owned(), qh.to_wire_json());
        backends_used.push(BackendKind::Partial);
        applicability_satisfied = qh.checks.iter().all(|c| c.passed);
        applicability_checks = qh.checks;
    }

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
            backends_used,
            applicability_satisfied,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: true,
            caveat: "cost-ordered missing observation schedule for partial evaluation".to_owned(),
            applicability_checks,
            certificates,
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
            inputs_doc,
        },
    )
}
