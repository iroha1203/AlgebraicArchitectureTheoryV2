//! Stage B-2 パス 2 `solve` 全 7 経路ディスパッチャおよび経路 1（有限修復核）。

pub(crate) mod algebraic;
pub(crate) mod algebraic_advanced;
pub(crate) mod algebraic_finalize;
pub(crate) mod ariadne_cache;
pub(crate) mod ariadne_finalize;
pub(crate) mod ariadne_solve;
pub(crate) mod bounded_int;
pub(crate) mod coalgebra_lower;
pub(crate) mod coalgebra_solve;
pub(crate) mod coalgebra_specialize;
pub(crate) mod diagnose;
pub(crate) mod each_violating;
pub(crate) mod finite_repair;
pub(crate) mod finite_repair_decomp;
pub(crate) mod finite_repair_decomp_graph;
pub(crate) mod finite_repair_helpers;
pub(crate) mod future_req;
pub(crate) mod future_req_lower;
pub(crate) mod lower;
pub(crate) mod lower_expr;
pub(crate) mod optimize;
pub(crate) mod optimize_lower;
pub(crate) mod optimize_math;
pub(crate) mod optimize_verify;
pub(crate) mod part7_groupoid;
pub(crate) mod refuted_hints;
pub(crate) mod restore;
pub(crate) mod reuse;
pub(crate) mod syzygy_diag;
pub(crate) mod tor1_diag;
pub(crate) mod tower_diag;
pub(crate) mod why_not;
pub(crate) mod why_not_alg;
pub(crate) mod why_not_alg_solve;
pub(crate) mod why_not_reeval;

use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, actions_for_undetermined, eval_err_to_ir,
    finalize_compute_outcome, finalize_interrupted, make_cache_key, make_resource_limit_finding,
    try_load_cached_compute,
};
use crate::solve::algebraic::run_solve_algebraic;
use crate::solve::finite_repair::{
    FiniteRepairOptions, FiniteRepairSolution, FiniteRepairStatus, format_repair_assignments,
    format_repair_scope, resolve_change_decl, solve_finite_repair_with_options,
};
use crate::solve::future_req::run_solve_future_req;
use crate::solve::lower::{EntityTupleError, resolve_entity_tuples};
use crate::solve::optimize::run_solve_optimize;
use archsig_eval::{EvalError, SlotKey, resolve_target_snapshot, slot_key_to_ir_type};
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    ApplicabilityCheck, BackendKind, CandidateEntry, EvidenceDoc, Finding, FindingCode,
    FindingKind, HumanGate, IrChange, IrError, IrResult, IrValue, MissingSlot, NextAction,
    ProofScopeKind, ResourceLimitInfo, ResponseEnvelope, Severity, UndeterminedCode, Verdict,
    WireJson, WireJsonExt, encode_ir_value, provenance_to_location,
};
use archsig_lang::check::schema::ResolvedType;
use std::collections::{BTreeMap, BTreeSet};

/// `--why-not` で検査する単一割当（`subject.field = value | missing`）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WhyNotAssignment {
    pub subject: String,
    pub field: String,
    pub value: Option<IrValue>,
    pub raw_repr: String,
}

/// `archsig solve` 実行モード（排他 4 モード）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SolveMode {
    Standard {
        diagnose: bool,
        rational_relax: bool,
        max_candidates: Option<usize>,
    },
    Optimize {
        axes: Vec<String>,
        max_candidates: Option<usize>,
    },
    FutureReq {
        target: String,
        extra_targets: Vec<String>,
        req_dirs: BTreeMap<String, String>,
        compare_laws: Vec<String>,
        rational_relax: bool,
    },
    WhyNot {
        assignments: Vec<WhyNotAssignment>,
    },
}

impl Default for SolveMode {
    fn default() -> Self {
        Self::Standard {
            diagnose: false,
            rational_relax: false,
            max_candidates: None,
        }
    }
}

/// フラットなフラグ群から [`SolveRequest`] への変換前入力（CLI や `TryFrom` 検証用）。
#[derive(Clone, Debug, Default)]
pub struct SolveRequestInput {
    pub change: String,
    pub from_handle: Option<String>,
    pub on_handle: Option<String>,
    pub allow_scope: Option<Vec<String>>,
    pub freeze_slots: Vec<String>,
    pub snapshot: Option<String>,
    pub law_module: Option<String>,
    pub targets: Vec<String>,
    pub bindings: BTreeMap<String, (String, String)>,
    pub diagnose: bool,
    pub optimize: Vec<String>,
    pub future_req: Option<String>,
    pub extra_future_reqs: Vec<String>,
    pub req_dirs: BTreeMap<String, String>,
    pub compare_laws: Vec<String>,
    pub rational_relax: bool,
    pub max_candidates: Option<usize>,
    pub why_not: Vec<WhyNotAssignment>,
    pub each_violating: bool,
}

/// `archsig solve` 実行要求。
#[derive(Clone, Debug, Default)]
pub struct SolveRequest {
    pub change: String,
    pub from_handle: Option<String>,
    pub on_handle: Option<String>,
    pub allow_scope: Option<Vec<String>>,
    pub freeze_slots: Vec<String>,
    pub snapshot: Option<String>,
    pub law_module: Option<String>,
    pub targets: Vec<String>,
    pub bindings: BTreeMap<String, (String, String)>,
    pub each_violating: bool,
    pub mode: SolveMode,
}

impl TryFrom<SolveRequestInput> for SolveRequest {
    type Error = IrError;

    fn try_from(input: SolveRequestInput) -> Result<Self, Self::Error> {
        if input.from_handle.is_some() && input.on_handle.is_some() {
            return Err(IrError::usage(
                "conflicting_flags",
                "cannot combine `--from <handle>` and `--on <handle>` on `archsig solve`",
            ));
        }
        if (input.allow_scope.is_some() || !input.freeze_slots.is_empty())
            && input.from_handle.is_none()
        {
            return Err(IrError::usage(
                "missing_flag",
                "`--allow-scope` and `--freeze` require `--from <handle>`",
            ));
        }
        if input.allow_scope.is_some() && !input.freeze_slots.is_empty() {
            return Err(IrError::usage(
                "conflicting_flags",
                "cannot combine `--allow-scope` and `--freeze`",
            ));
        }
        if input.from_handle.is_some()
            && (input.diagnose || input.rational_relax || !input.why_not.is_empty())
        {
            return Err(IrError::usage(
                "conflicting_flags",
                "`--from` cannot be combined with `--diagnose`, `--rational-relax`, or `--why-not`",
            ));
        }
        if input.from_handle.is_some()
            && !input.optimize.is_empty()
            && !(input.optimize.len() == 1 && input.optimize[0] == "scope")
        {
            return Err(IrError::usage(
                "conflicting_flags",
                "`--from` only supports `--optimize scope` (not `--optimize cost` or multi-axis optimization)",
            ));
        }
        if !input.why_not.is_empty()
            && (input.diagnose
                || !input.optimize.is_empty()
                || input.future_req.is_some()
                || input.rational_relax
                || input.max_candidates.is_some())
        {
            return Err(IrError::usage(
                "conflicting_flags",
                "`--why-not` cannot be combined with `--diagnose`, `--optimize`, `--future-req`, `--rational-relax`, or `--max-candidates`",
            ));
        }
        if (input.future_req.is_some()
            || !input.req_dirs.is_empty()
            || !input.compare_laws.is_empty())
            && (input.diagnose || !input.optimize.is_empty() || input.max_candidates.is_some())
        {
            return Err(IrError::usage(
                "conflicting_flags",
                "cannot combine `--future-req` / `--req-dir` / `--compare-law` with `--diagnose`, `--optimize`, or `--max-candidates`",
            ));
        }
        if !input.optimize.is_empty() && input.rational_relax {
            return Err(IrError::usage(
                "conflicting_flags",
                "cannot combine `--optimize` and `--rational-relax`",
            ));
        }
        if input.future_req.is_none()
            && input.from_handle.is_none()
            && (!input.req_dirs.is_empty() || !input.compare_laws.is_empty())
        {
            return Err(IrError::usage(
                "missing_flag",
                "`--req-dir` and `--compare-law` require `--future-req` (or `--from <handle>`)",
            ));
        }
        let mode = if !input.why_not.is_empty() {
            SolveMode::WhyNot {
                assignments: input.why_not,
            }
        } else if let Some(target) = input.future_req {
            SolveMode::FutureReq {
                target,
                extra_targets: input.extra_future_reqs,
                req_dirs: input.req_dirs,
                compare_laws: input.compare_laws,
                rational_relax: input.rational_relax,
            }
        } else if input.from_handle.is_some()
            && (!input.req_dirs.is_empty() || !input.compare_laws.is_empty())
        {
            SolveMode::FutureReq {
                target: String::new(),
                extra_targets: Vec::new(),
                req_dirs: input.req_dirs,
                compare_laws: input.compare_laws,
                rational_relax: input.rational_relax,
            }
        } else if !input.optimize.is_empty() {
            SolveMode::Optimize {
                axes: input.optimize,
                max_candidates: input.max_candidates,
            }
        } else {
            SolveMode::Standard {
                diagnose: input.diagnose,
                rational_relax: input.rational_relax,
                max_candidates: input.max_candidates,
            }
        };
        let req = Self {
            change: input.change,
            from_handle: input.from_handle,
            on_handle: input.on_handle,
            allow_scope: input.allow_scope,
            freeze_slots: input.freeze_slots,
            snapshot: input.snapshot,
            law_module: input.law_module,
            targets: input.targets,
            bindings: input.bindings,
            each_violating: input.each_violating,
            mode,
        };
        validate_solve_flags(&req)?;
        Ok(req)
    }
}

impl SolveRequest {
    pub(crate) fn is_diagnose(&self) -> bool {
        matches!(self.mode, SolveMode::Standard { diagnose: true, .. })
    }

    pub(crate) fn max_candidates(&self) -> Option<usize> {
        match &self.mode {
            SolveMode::Standard { max_candidates, .. }
            | SolveMode::Optimize { max_candidates, .. } => *max_candidates,
            SolveMode::FutureReq { .. } | SolveMode::WhyNot { .. } => None,
        }
    }

    pub fn canonical_args(&self, snap_id: &str, change_qname: &str) -> String {
        let (
            diagnose,
            optimize,
            future_req,
            extra_future_reqs,
            req_dirs,
            compare_laws,
            rational_relax,
            max_candidates,
            why_not,
        ) = match &self.mode {
            SolveMode::Standard {
                diagnose,
                rational_relax,
                max_candidates,
            } => (
                *diagnose,
                &[][..],
                None,
                &[][..],
                None,
                &[][..],
                *rational_relax,
                *max_candidates,
                &[][..],
            ),
            SolveMode::Optimize {
                axes,
                max_candidates,
            } => (
                false,
                axes.as_slice(),
                None,
                &[][..],
                None,
                &[][..],
                false,
                *max_candidates,
                &[][..],
            ),
            SolveMode::FutureReq {
                target,
                extra_targets,
                req_dirs,
                compare_laws,
                rational_relax,
            } => (
                false,
                &[][..],
                Some(target.as_str()),
                extra_targets.as_slice(),
                Some(req_dirs),
                compare_laws.as_slice(),
                *rational_relax,
                None,
                &[][..],
            ),
            SolveMode::WhyNot { assignments } => (
                false,
                &[][..],
                None,
                &[][..],
                None,
                &[][..],
                false,
                None,
                assignments.as_slice(),
            ),
        };
        let mut pairs = vec![
            ("change", WireJson::Str(change_qname.to_owned())),
            ("snapshot", WireJson::Str(snap_id.to_owned())),
            (
                "targets",
                WireJson::Arr(self.targets.iter().cloned().map(WireJson::Str).collect()),
            ),
            (
                "bindings",
                WireJson::Obj(
                    self.bindings
                        .iter()
                        .map(|(k, (s, sub))| (k.clone(), WireJson::Str(format!("@{s}/{sub}"))))
                        .collect(),
                ),
            ),
            ("diagnose", WireJson::Bool(diagnose)),
            (
                "optimize",
                WireJson::Arr(optimize.iter().cloned().map(WireJson::Str).collect()),
            ),
            (
                "future_req",
                future_req.map_or(WireJson::Null, |v| WireJson::Str(v.to_owned())),
            ),
        ];
        if !extra_future_reqs.is_empty() {
            pairs.push((
                "extra_future_reqs",
                WireJson::Arr(
                    extra_future_reqs
                        .iter()
                        .cloned()
                        .map(WireJson::Str)
                        .collect(),
                ),
            ));
        }
        pairs.extend([
            (
                "req_dirs",
                WireJson::Obj(
                    req_dirs
                        .into_iter()
                        .flatten()
                        .map(|(k, v)| (k.clone(), WireJson::Str(v.clone())))
                        .collect(),
                ),
            ),
            (
                "compare_laws",
                WireJson::Arr(compare_laws.iter().cloned().map(WireJson::Str).collect()),
            ),
            ("rational_relax", WireJson::Bool(rational_relax)),
            (
                "max_candidates",
                max_candidates.map_or(WireJson::Null, |n| WireJson::Nat(n as u64)),
            ),
        ]);
        if let Some(lm) = &self.law_module {
            pairs.push(("law_module", WireJson::Str(lm.clone())));
        }
        if let Some(fh) = &self.from_handle {
            pairs.push(("from_handle", WireJson::Str(fh.clone())));
        }
        if let Some(oh) = &self.on_handle {
            pairs.push(("on_handle", WireJson::Str(oh.clone())));
        }
        if let Some(al) = &self.allow_scope {
            pairs.push((
                "allow_scope",
                WireJson::Arr(al.iter().cloned().map(WireJson::Str).collect()),
            ));
        }
        if !self.freeze_slots.is_empty() {
            pairs.push((
                "freeze_slots",
                WireJson::Arr(
                    self.freeze_slots
                        .iter()
                        .cloned()
                        .map(WireJson::Str)
                        .collect(),
                ),
            ));
        }
        if !why_not.is_empty() {
            pairs.push((
                "why_not",
                WireJson::Arr(
                    why_not
                        .iter()
                        .map(|a| WireJson::Str(a.raw_repr.clone()))
                        .collect(),
                ),
            ));
        }
        if self.each_violating {
            pairs.push(("each_violating", WireJson::Bool(true)));
        }
        WireJson::obj(pairs).to_canonical_json_line()
    }
}

/// 統一 IR から `solve` 全 7 経路を自動選択・実行し、封筒＋監査証跡を返す。
pub fn compile_and_run_solve(
    ctx: &CompileCtx<'_>,
    req: &SolveRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    compile_and_run_solve_with_jobs(ctx, req, 1)
}

/// `--jobs` ワーカー数を指定して `solve` を実行する（`--each-violating` の決定論並列修復対応）。
pub fn compile_and_run_solve_with_jobs(
    ctx: &CompileCtx<'_>,
    req: &SolveRequest,
    jobs: usize,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    archsig_shigure::control::run_with_context(&ctx.ir.limits, ctx.control, || {
        compile_and_run_solve_inner(ctx, req, jobs.max(1))
    })
}

fn compile_and_run_solve_inner(
    ctx: &CompileCtx<'_>,
    req: &SolveRequest,
    jobs: usize,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    validate_solve_flags(req)?;
    if req.from_handle.is_some() {
        return reuse::run_solve_from_handle(ctx, req);
    }
    if let Some(raw_on) = req.on_handle.as_deref() {
        let sd = ctx.state_dir.ok_or_else(|| {
            IrError::usage(
                "missing_state_dir",
                "`solve --on <handle>` requires a persistent state directory",
            )
        })?;
        let (href, loaded, mr_opt) =
            archsig_ir::load_minimal_realization_opt(sd, raw_on, &ctx.ir.ir_digest)?;
        let (snap_id, ov, mr_meta) = if let Some(mr) = mr_opt {
            let sid =
                resolve_target_snapshot(ctx.ir, req.snapshot.as_deref()).map_err(eval_err_to_ir)?;
            let ov = crate::plan_obs::hankel_handle::build_overlay_from_minimal_realization(
                ctx.ir,
                &sid,
                &mr,
                &href.handle,
            )?;
            let meta = WireJson::obj([
                ("handle", WireJson::Str(href.handle.clone())),
                ("trace_id", WireJson::Str(mr.trace_id)),
                ("coeff_domain", WireJson::Str(mr.coeff_domain)),
                ("verified", WireJson::Bool(mr.verified)),
            ]);
            (sid, ov, Some(meta))
        } else {
            let ov = archsig_ir::extract_overlay_from_handle(&loaded, &href)?;
            let eff_snap = req.snapshot.as_deref().or(ov.snapshot_id.as_deref());
            let sid = resolve_target_snapshot(ctx.ir, eff_snap).map_err(eval_err_to_ir)?;
            crate::plan_obs::hankel_handle::validate_overlay_for_target_snapshot(
                ctx.ir, &sid, &ov, raw_on,
            )?;
            (sid, ov, None)
        };
        let synth_ir = crate::plan_obs::hankel_handle::apply_overlay_to_ir(ctx.ir, &snap_id, &ov);
        let mut sub_ctx = *ctx;
        sub_ctx.ir = &synth_ir;
        let mut sub_req = req.clone();
        sub_req.snapshot = Some(snap_id);
        let (env, mut ev) = compile_and_run_solve_no_reuse(&sub_ctx, &sub_req, jobs)?;
        if let Some(meta) = mr_meta
            && env.verdict != Verdict::Interrupted
            && !ev.certificates.contains_key("minimal_realization_source")
        {
            ev.certificates
                .insert("minimal_realization_source".to_owned(), meta);
            if let Some(hid) = env.handle.as_deref() {
                archsig_ir::save_evidence_opts(sd, hid, &ev, ctx.no_fsync)?;
                let ev_digest = archsig_ir::store::compute_evidence_digest(&ev)?;
                archsig_ir::store::save_handle_with_evidence_digest_opts(
                    sd,
                    &archsig_ir::StoredHandle {
                        handle: hid.to_owned(),
                        command: env.command.clone(),
                        ir_digest: ev.ir_digest.clone(),
                        envelope: env.clone(),
                    },
                    Some(&ev_digest),
                    ctx.no_fsync,
                )?;
            }
        }
        return Ok((env, ev));
    }
    compile_and_run_solve_no_reuse(ctx, req, jobs)
}

pub(crate) fn compile_and_run_solve_no_reuse(
    ctx: &CompileCtx<'_>,
    req: &SolveRequest,
    jobs: usize,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let mut eff_req = req.clone();
    if let Some(lm) = eff_req.law_module.clone() {
        crate::shigure_bridge::validate_law_module_exists(ctx.ir, &lm)?;
        if !eff_req.change.contains('.')
            && ctx
                .ir
                .change_model
                .changes
                .contains_key(&format!("{lm}.{}", eff_req.change))
        {
            eff_req.change = format!("{lm}.{}", eff_req.change);
        }
        if matches!(eff_req.mode, SolveMode::FutureReq { .. }) {
            if !eff_req.targets.is_empty() {
                eff_req.targets = crate::shigure_bridge::resolve_law_module_targets(
                    ctx.ir,
                    &lm,
                    &eff_req.targets,
                )?;
            }
        } else {
            eff_req.targets =
                crate::shigure_bridge::resolve_law_module_targets(ctx.ir, &lm, &eff_req.targets)?;
        }
    }
    let req = &eff_req;

    let snap_id =
        resolve_target_snapshot(ctx.ir, req.snapshot.as_deref()).map_err(eval_err_to_ir)?;
    let ch = resolve_change_decl(ctx.ir, &req.change).map_err(eval_err_to_ir)?;
    let ch_qname = ch.qname.clone();

    let canon = req.canonical_args(&snap_id, &ch_qname);
    let cache_key = make_cache_key(ctx, "solve", &canon);
    if let Some(hit) = try_load_cached_compute(ctx, &cache_key)? {
        return Ok(hit);
    }

    let mut any_partial_freeze = false;
    let frozen_ir = if !req.freeze_slots.is_empty()
        && matches!(req.mode, SolveMode::Standard { .. })
    {
        let freeze_set: std::collections::BTreeSet<&str> =
            req.freeze_slots.iter().map(String::as_str).collect();
        let mut cloned_ir = ctx.ir.clone();
        if let Some(snap) = cloned_ir.object_model.snapshots.get(&snap_id).cloned()
            && let Some(mut_ch) = cloned_ir.change_model.changes.get_mut(&ch_qname)
        {
            let mut kept_allows = Vec::with_capacity(mut_ch.allows.len());
            for rule in mut_ch.allows.drain(..) {
                let matching_sids: Vec<&String> = snap
                    .subjects
                    .iter()
                    .filter(|(_, s)| {
                        crate::inv_support::entity_matches_qname(&s.type_qname, &rule.type_field.0)
                    })
                    .map(|(id, _)| id)
                    .collect();
                let frozen_count = matching_sids
                    .iter()
                    .filter(|sid| {
                        let key = format!("{sid}.{}", rule.type_field.1);
                        freeze_set.contains(key.as_str())
                    })
                    .count();
                let all_frozen = !matching_sids.is_empty() && frozen_count == matching_sids.len();
                if frozen_count > 0 && !all_frozen {
                    any_partial_freeze = true;
                }
                if !all_frozen {
                    kept_allows.push(rule);
                }
            }
            mut_ch.allows = kept_allows;
        }
        Some(cloned_ir)
    } else {
        None
    };
    let mut eff_ctx = *ctx;
    if let Some(ref fir) = frozen_ir {
        eff_ctx.ir = fir;
    }
    let eff_ch = &eff_ctx.ir.change_model.changes[&ch_qname];

    match &req.mode {
        SolveMode::WhyNot { .. } => {
            return why_not::run_solve_why_not(
                &eff_ctx,
                &snap_id,
                eff_ch,
                &canon,
                Some(&cache_key),
                req,
            );
        }
        SolveMode::FutureReq { .. } => {
            return run_solve_future_req(&eff_ctx, &snap_id, eff_ch, &canon, Some(&cache_key), req);
        }
        SolveMode::Optimize { .. } => {
            return run_solve_optimize(&eff_ctx, &snap_id, eff_ch, &canon, Some(&cache_key), req);
        }
        SolveMode::Standard { .. } => {
            if req.each_violating {
                return each_violating::run_solve_each_violating(
                    &eff_ctx,
                    &snap_id,
                    eff_ch,
                    &canon,
                    Some(&cache_key),
                    req,
                    jobs,
                );
            }
        }
    }
    if needs_algebraic_solver(eff_ch) {
        return run_solve_algebraic(&eff_ctx, &snap_id, eff_ch, &canon, Some(&cache_key), req);
    }
    if any_partial_freeze {
        return crate::shigure_bridge::finalize_undetermined_outcome(
            &eff_ctx,
            Some(&cache_key),
            crate::shigure_bridge::UndeterminedOutcomeArgs {
                command: "solve",
                canonical_args: &canon,
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: "partial per-subject `--freeze` on discrete finite repair is out of scope"
                    .to_owned(),
                backends_used: vec![BackendKind::BasicEval],
                scope_kind: ProofScopeKind::PartialEvaluation,
                vacuously_true_empty_fiber: false,
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc: WireJson::obj([
                    ("change", WireJson::Str(ch_qname)),
                    ("snapshot", WireJson::Str(snap_id)),
                ]),
                limit_info: None,
            },
        );
    }
    let ctx = &eff_ctx;
    let ch = eff_ch;

    run_finite_repair_path(ctx, &snap_id, ch, &canon, Some(&cache_key), req)
}

fn validate_solve_flags(req: &SolveRequest) -> IrResult<()> {
    if req.change.trim().is_empty() && req.from_handle.is_none() {
        return Err(IrError::usage(
            "missing_flag",
            "`solve` requires `--change <name>` (or `--from <handle>`)",
        ));
    }
    if (req.allow_scope.is_some() || !req.freeze_slots.is_empty()) && req.from_handle.is_none() {
        return Err(IrError::usage(
            "missing_flag",
            "`--allow-scope` and `--freeze` require `--from <handle>`",
        ));
    }
    if req.allow_scope.is_some() && !req.freeze_slots.is_empty() {
        return Err(IrError::usage(
            "conflicting_flags",
            "cannot combine `--allow-scope` and `--freeze`",
        ));
    }
    if req.from_handle.is_some() {
        match &req.mode {
            SolveMode::Standard { diagnose: true, .. }
            | SolveMode::Standard {
                rational_relax: true,
                ..
            }
            | SolveMode::WhyNot { .. } => {
                return Err(IrError::usage(
                    "conflicting_flags",
                    "`--from` cannot be combined with `--diagnose`, `--rational-relax`, or `--why-not`",
                ));
            }
            SolveMode::Optimize { axes, .. }
                if !(axes.len() == 1 && axes.first().map(String::as_str) == Some("scope")) =>
            {
                return Err(IrError::usage(
                    "conflicting_flags",
                    "`--from` only supports `--optimize scope` (not `--optimize cost` or multi-axis optimization)",
                ));
            }
            SolveMode::Standard { .. }
            | SolveMode::Optimize { .. }
            | SolveMode::FutureReq { .. } => {}
        }
    }
    if req.each_violating {
        let mode_conflict = !matches!(
            req.mode,
            SolveMode::Standard {
                diagnose: false,
                rational_relax: false,
                ..
            }
        );
        if mode_conflict
            || req.from_handle.is_some()
            || req.on_handle.is_some()
            || !req.bindings.is_empty()
        {
            return Err(IrError::usage(
                "conflicting_flags",
                "`--each-violating` on `archsig solve` cannot be combined with `--bind`, `--from`, `--on`, `--diagnose`, `--rational-relax`, `--optimize`, `--future-req`, or `--why-not`",
            ));
        }
    }
    if req.max_candidates() == Some(0) {
        return Err(IrError::usage(
            "invalid_flag_value",
            "`--max-candidates` must be >= 1",
        ));
    }
    if let SolveMode::Optimize { axes, .. } = &req.mode {
        if axes.is_empty() {
            return Err(IrError::usage(
                "missing_flag",
                "`--optimize` requires `scope` or `cost`",
            ));
        }
        let mut seen_opt = std::collections::BTreeSet::new();
        for kw in axes {
            if kw != "scope" && kw != "cost" {
                return Err(IrError::usage(
                    "invalid_flag_value",
                    format!("unsupported `--optimize` axis `{kw}`; expected `scope` or `cost`"),
                ));
            }
            if !seen_opt.insert(kw.as_str()) {
                return Err(IrError::usage(
                    "invalid_flag_value",
                    format!("duplicate `--optimize` axis `{kw}`"),
                ));
            }
        }
    }
    if let SolveMode::WhyNot { assignments } = &req.mode
        && assignments.is_empty()
    {
        return Err(IrError::usage(
            "missing_flag",
            "`--why-not` requires at least one assignment",
        ));
    }
    Ok(())
}

fn needs_algebraic_solver(ch: &IrChange) -> bool {
    let has_num_search = ch
        .params
        .iter()
        .any(|(_, ty)| matches!(ty, ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_)));
    has_num_search || !ch.invertible_exprs.is_empty()
}

fn run_finite_repair_path(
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
    // `--bind` の事前整合検査
    if !req.bindings.is_empty() {
        let snap = &ctx.ir.object_model.snapshots[snap_id];
        let ent_params: Vec<(String, ResolvedType)> = ch
            .params
            .iter()
            .filter(|(_, t)| {
                matches!(
                    t,
                    ResolvedType::Entity(_)
                        | ResolvedType::Ref(_)
                        | ResolvedType::Owned { .. }
                        | ResolvedType::Arrow(_)
                )
            })
            .cloned()
            .collect();
        match resolve_entity_tuples(
            snap_id,
            snap,
            &ent_params,
            &req.bindings,
            ctx.ir.limits.max_enum_points,
        ) {
            Ok(_) => {}
            Err(EntityTupleError::Usage(e)) => return Err(e),
            Err(EntityTupleError::LimitExceeded { max_pts, actual }) => {
                return finalize_finite_undetermined(FiniteUndetArgs {
                    ctx,
                    snap_id,
                    canon,
                    cache_key,
                    change_qname: &ch.qname,
                    targets: &req.targets,
                    bindings: &req.bindings,
                    code: UndeterminedCode::ResourceLimitExceeded,
                    limit_info: Some(archsig_ir::ResourceLimitInfo::new(
                        "max_enum_points",
                        max_pts as u64,
                        actual as u64,
                    )),
                    detail: format!(
                        "entity tuple count {actual} exceeds max_enum_points={max_pts}"
                    ),
                    missing_slots: &BTreeSet::new(),
                    inputs_doc: inputs_doc.clone(),
                });
            }
        }
    }

    let outcome = match solve_finite_repair_with_options(
        ctx.ir,
        &ch.qname,
        Some(snap_id),
        &req.targets,
        &req.bindings,
        FiniteRepairOptions {
            max_candidates: req.max_candidates(),
            base_overlay: None,
            law_module: req.law_module.as_deref(),
            require_complete: false,
        },
        Some(ctx.control),
    ) {
        Ok(o) => o,
        Err(EvalError::Interrupted { signal, detail }) => {
            return finalize_interrupted(
                ctx,
                "solve",
                canon,
                signal,
                detail,
                vec![BackendKind::FiniteRepair],
                inputs_doc.clone(),
            );
        }
        Err(EvalError::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
            ..
        }) => {
            return finalize_finite_undetermined(FiniteUndetArgs {
                ctx,
                snap_id,
                canon,
                cache_key,
                change_qname: &ch.qname,
                targets: &req.targets,
                bindings: &req.bindings,
                code,
                limit_info,
                detail,
                missing_slots: &missing_slots,
                inputs_doc: inputs_doc.clone(),
            });
        }
        Err(e) => return Err(eval_err_to_ir(e)),
    };

    match outcome.status {
        FiniteRepairStatus::Established {
            solutions,
            minimal_scopes,
            unique,
        } => {
            let cap = req.max_candidates().unwrap_or(solutions.len());
            let candidates: Vec<CandidateEntry> = solutions
                .iter()
                .take(cap)
                .enumerate()
                .map(|(idx, s)| finite_solution_to_candidate(idx, s))
                .collect();
            let all_ok = solutions.iter().all(|s| s.reevaluation_verified);
            let min_scope_wires: Vec<WireJson> = minimal_scopes
                .iter()
                .map(|sc| WireJson::Str(format_repair_scope(sc)))
                .collect();
            let mut certs = BTreeMap::new();
            certs.insert(
                "finite_repair".to_owned(),
                WireJson::obj([
                    ("unique", WireJson::Bool(unique)),
                    ("total_solutions", WireJson::Nat(solutions.len() as u64)),
                    ("minimal_scopes", WireJson::Arr(min_scope_wires)),
                ]),
            );
            let fcr_cert =
                match crate::solve::part7_groupoid::build_finite_carrier_reconstruction_cert(
                    ctx, &solutions,
                ) {
                    Ok(c) => c,
                    Err(archsig_eval::EvalError::Interrupted { signal, detail }) => {
                        return finalize_interrupted(
                            ctx,
                            "solve",
                            canon,
                            signal,
                            detail,
                            vec![BackendKind::FiniteRepair],
                            inputs_doc,
                        );
                    }
                    Err(e) => return Err(crate::shigure_bridge::eval_err_to_ir(e)),
                };
            certs.insert("finite_carrier_reconstruction".to_owned(), fcr_cert);
            let next_actions = if solutions.len() > 1 {
                vec![NextAction::AskHuman {
                    gate: HumanGate::ChooseAmongSolutions,
                    options: (0..candidates.len()).map(|i| format!("#{i}")).collect(),
                    reason: format!(
                        "{} finite repair candidates satisfy all targets; choose one",
                        solutions.len()
                    ),
                }]
            } else {
                Vec::new()
            };
            let first_label = candidates
                .first()
                .map(|c| format!("; #0: {}", c.label))
                .unwrap_or_default();
            finalize_compute_outcome(
                ctx,
                cache_key,
                ComputeOutcomeArgs {
                    command: "solve",
                    canonical_args: canon,
                    verdict: Verdict::Established,
                    interrupt_kind: None,
                    summary: format!(
                        "{}: found {} finite repair candidate(s) (unique={unique}, {} minimal scope(s)){first_label}",
                        ch.qname,
                        solutions.len(),
                        minimal_scopes.len()
                    ),
                    findings: Vec::new(),
                    candidates,
                    missing_slots: Vec::new(),
                    next_actions,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    backends_used: vec![BackendKind::FiniteRepair],
                    applicability_satisfied: true,
                    bounded: false,
                    vacuously_true_empty_fiber: false,
                    reevaluation_verified: all_ok,
                    caveat:
                        "exact finite-domain enumeration with independent invariant reevaluation"
                            .to_owned(),
                    applicability_checks: vec![ApplicabilityCheck {
                        name: "finite_domain_repair".to_owned(),
                        passed: true,
                        detail: format!("evaluated {} candidate solutions", solutions.len()),
                    }],
                    certificates: certs,
                    reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(all_ok))]),
                    inputs_doc: inputs_doc.clone(),
                },
            )
        }
        FiniteRepairStatus::Refuted { detail } => {
            let mut findings = vec![Finding {
                id: "f_fin_ref".to_owned(),
                kind: FindingKind::Obstruction,
                severity: Severity::Blocking,
                code: FindingCode::Domain(archsig_ir::DomainFindingCode::FiniteRepairUnsatisfiable),
                title: format!("`{}` の有限修復候補は存在しません", ch.qname),
                detail: WireJson::obj([("detail", WireJson::Str(detail.clone()))]),
                locations: Vec::new(),
            }];
            let mut ref_certs = BTreeMap::new();
            ref_certs.insert(
                "finite_repair".to_owned(),
                WireJson::obj([("unsatisfiable", WireJson::Bool(true))]),
            );
            ref_certs.insert(
                "finite_carrier_reconstruction".to_owned(),
                WireJson::obj([
                    (
                        "theorem",
                        WireJson::Str("SHIGURE_Thm_23.2_Finite".to_owned()),
                    ),
                    ("solvable", WireJson::Bool(false)),
                    ("all_candidates_eliminated", WireJson::Bool(true)),
                    ("refutation_witness", WireJson::Str(detail.clone())),
                    ("verified", WireJson::Bool(true)),
                ]),
            );
            match crate::solve::refuted_hints::collect_goal_pre_state_warnings(
                ctx.ir,
                ctx.control,
                snap_id,
                ch,
                &req.bindings,
                None,
            ) {
                Ok(warns) => findings.extend(warns),
                Err((sig, idetail)) => {
                    return finalize_interrupted(
                        ctx,
                        "solve",
                        canon,
                        sig,
                        idetail,
                        vec![BackendKind::BasicEval],
                        WireJson::obj([
                            ("change", WireJson::Str(ch.qname.clone())),
                            ("snapshot", WireJson::Str(snap_id.to_owned())),
                        ]),
                    );
                }
            }
            let mut next_actions = Vec::new();
            if let Ok((active_invs, _)) = crate::solve::lower::resolve_active_targets(
                ctx.ir,
                ch,
                &req.targets,
                req.law_module.as_deref(),
            ) {
                let active_names: Vec<String> =
                    active_invs.into_iter().map(|i| i.qname.clone()).collect();
                match crate::solve::refuted_hints::analyze_out_of_scope_subject_violations(
                    ctx,
                    snap_id,
                    ch,
                    req,
                    &active_names,
                    &ref_certs,
                ) {
                    Ok(Some((oos_finding, oos_actions))) => {
                        findings.push(oos_finding);
                        next_actions.extend(oos_actions);
                    }
                    Ok(None) => {}
                    Err((sig, idetail)) => {
                        return finalize_interrupted(
                            ctx,
                            "solve",
                            canon,
                            sig,
                            idetail,
                            vec![BackendKind::BasicEval],
                            WireJson::obj([
                                ("change", WireJson::Str(ch.qname.clone())),
                                ("snapshot", WireJson::Str(snap_id.to_owned())),
                            ]),
                        );
                    }
                }
            }
            next_actions.push(NextAction::AskHuman {
                gate: HumanGate::ReviewConstraintsOrScope,
                options: vec!["expand_allow_scope".to_owned(), "relax_goal".to_owned()],
                reason: "no finite assignment within `allow` scope satisfies all constraints"
                    .to_owned(),
            });
            finalize_compute_outcome(
                ctx,
                cache_key,
                ComputeOutcomeArgs {
                    command: "solve",
                    canonical_args: canon,
                    verdict: Verdict::Refuted,
                    interrupt_kind: None,
                    summary: detail,
                    findings,
                    candidates: Vec::new(),
                    missing_slots: Vec::new(),
                    next_actions,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    backends_used: vec![BackendKind::FiniteRepair],
                    applicability_satisfied: true,
                    bounded: false,
                    vacuously_true_empty_fiber: false,
                    reevaluation_verified: true,
                    caveat: "exhaustive finite search proved no valid assignment exists".to_owned(),
                    applicability_checks: Vec::new(),
                    certificates: ref_certs,
                    reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
                    inputs_doc: inputs_doc.clone(),
                },
            )
        }
        FiniteRepairStatus::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
        } => finalize_finite_undetermined(FiniteUndetArgs {
            ctx,
            snap_id,
            canon,
            cache_key,
            change_qname: &ch.qname,
            targets: &req.targets,
            bindings: &req.bindings,
            code,
            limit_info,
            detail,
            missing_slots: &missing_slots,
            inputs_doc,
        }),
    }
}

struct FiniteUndetArgs<'a> {
    ctx: &'a CompileCtx<'a>,
    snap_id: &'a str,
    canon: &'a str,
    cache_key: Option<&'a CommandCacheKey>,
    change_qname: &'a str,
    targets: &'a [String],
    bindings: &'a BTreeMap<String, (String, String)>,
    code: UndeterminedCode,
    limit_info: Option<ResourceLimitInfo>,
    detail: String,
    missing_slots: &'a std::collections::BTreeSet<SlotKey>,
    inputs_doc: WireJson,
}

fn finalize_finite_undetermined(
    args: FiniteUndetArgs<'_>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let FiniteUndetArgs {
        ctx,
        snap_id,
        canon,
        cache_key,
        change_qname,
        targets,
        bindings,
        code,
        limit_info,
        detail,
        missing_slots,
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

    let qh_report = if code == UndeterminedCode::UnobservedDependency && !missing_slots.is_empty() {
        match crate::partial_quantifier::analyze_repair_quantifier_hierarchy(
            ctx,
            snap_id,
            change_qname,
            targets,
            bindings,
            missing_slots,
        )? {
            crate::partial_quantifier::QuantifierReportOutcome::Ready(r) => Some(*r),
            crate::partial_quantifier::QuantifierReportOutcome::Unavailable => None,
            crate::partial_quantifier::QuantifierReportOutcome::Interrupted(signal, det) => {
                return finalize_interrupted(
                    ctx,
                    "solve",
                    canon,
                    signal,
                    det,
                    vec![BackendKind::FiniteRepair, BackendKind::Partial],
                    inputs_doc.clone(),
                );
            }
        }
    } else {
        None
    };

    if let Some(qh) = &qh_report {
        if qh.detail.q_holds
            && let Some(sol) = &qh.common_unique_solution
        {
            let candidate = finite_solution_to_candidate(0, sol);
            let mut certs = BTreeMap::new();
            certs.insert("quantifier_hierarchy".to_owned(), qh.to_wire_json());
            certs.insert(
                "finite_repair".to_owned(),
                WireJson::obj([
                    ("unique", WireJson::Bool(true)),
                    ("total_solutions", WireJson::Nat(1)),
                    (
                        "minimal_scopes",
                        WireJson::Arr(vec![WireJson::Str(format_repair_scope(&sol.changed_scope))]),
                    ),
                ]),
            );
            return finalize_compute_outcome(
                ctx,
                cache_key,
                ComputeOutcomeArgs {
                    command: "solve",
                    canonical_args: canon,
                    verdict: Verdict::Established,
                    interrupt_kind: None,
                    summary: format!(
                        "{change_qname}: unique repair satisfies all {} completion(s) (Q=true); #0: {}",
                        qh.completion_count, candidate.label
                    ),
                    findings: Vec::new(),
                    candidates: vec![candidate],
                    missing_slots: mslots,
                    next_actions: Vec::new(),
                    scope_kind: ProofScopeKind::PartialEvaluation,
                    backends_used: vec![BackendKind::FiniteRepair, BackendKind::Partial],
                    applicability_satisfied: qh.checks.iter().all(|c| c.passed),
                    bounded: false,
                    vacuously_true_empty_fiber: false,
                    reevaluation_verified: sol.reevaluation_verified,
                    caveat:
                        "unique candidate satisfies all completions (quantifier hierarchy Q holds)"
                            .to_owned(),
                    applicability_checks: qh.checks.clone(),
                    certificates: certs,
                    reevaluation_doc: WireJson::obj([(
                        "checked",
                        WireJson::Bool(sol.reevaluation_verified),
                    )]),
                    inputs_doc: inputs_doc.clone(),
                },
            );
        }

        if qh.all_infeasible {
            let ref_detail = format!(
                "`{change_qname}` has no valid finite repair across all {} completion(s) (E=false)",
                qh.completion_count
            );
            let finding = Finding {
                id: "f_fin_ref".to_owned(),
                kind: FindingKind::Obstruction,
                severity: Severity::Blocking,
                code: FindingCode::Domain(archsig_ir::DomainFindingCode::FiniteRepairUnsatisfiable),
                title: format!("`{change_qname}` の有限修復候補は存在しません"),
                detail: WireJson::obj([("detail", WireJson::Str(ref_detail.clone()))]),
                locations: Vec::new(),
            };
            let mut certs = BTreeMap::new();
            certs.insert("quantifier_hierarchy".to_owned(), qh.to_wire_json());
            certs.insert(
                "finite_repair".to_owned(),
                WireJson::obj([("unsatisfiable", WireJson::Bool(true))]),
            );
            return finalize_compute_outcome(
                ctx,
                cache_key,
                ComputeOutcomeArgs {
                    command: "solve",
                    canonical_args: canon,
                    verdict: Verdict::Refuted,
                    interrupt_kind: None,
                    summary: ref_detail,
                    findings: vec![finding],
                    candidates: Vec::new(),
                    missing_slots: mslots,
                    next_actions: vec![NextAction::AskHuman {
                        gate: HumanGate::ReviewConstraintsOrScope,
                        options: vec!["expand_allow_scope".to_owned(), "relax_goal".to_owned()],
                        reason: "no finite assignment satisfies all constraints in any completion"
                            .to_owned(),
                    }],
                    scope_kind: ProofScopeKind::PartialEvaluation,
                    backends_used: vec![BackendKind::FiniteRepair, BackendKind::Partial],
                    applicability_satisfied: qh.checks.iter().all(|c| c.passed),
                    bounded: false,
                    vacuously_true_empty_fiber: false,
                    reevaluation_verified: true,
                    caveat: "exhaustive completion search proved no valid repair exists".to_owned(),
                    applicability_checks: qh.checks.clone(),
                    certificates: certs,
                    reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
                    inputs_doc: inputs_doc.clone(),
                },
            );
        }
    }

    let mut acts = Vec::new();
    match code {
        UndeterminedCode::UnobservedDependency => {
            let reason = match &qh_report {
                Some(qh)
                    if !qh.detail.required_slot_sets.is_empty()
                        && !qh.detail.required_slot_sets[0].is_empty() =>
                {
                    format!(
                        "unobserved slots block definitive solve verdict (minimal distinguishing set: [{}])",
                        qh.detail.required_slot_sets[0].join(", ")
                    )
                }
                _ => "unobserved slots block definitive solve verdict".to_owned(),
            };
            acts.push(NextAction::RunCommand {
                command: "archsig plan-obs --from <handle>".to_owned(),
                reason,
            });
            if let Some(qh) = &qh_report
                && let Some(first_set) = qh.detail.required_slot_sets.first()
            {
                for m in &mslots {
                    let lbl = format!("{}.{}.{}", m.snapshot, m.subject, m.field);
                    if first_set.contains(&lbl) {
                        acts.push(NextAction::RecordObservation {
                            snapshot: m.snapshot.clone(),
                            subject: m.subject.clone(),
                            field: m.field.clone(),
                            suggested_locations: m.suggested_locations.clone(),
                            reason: "minimal distinguishing slot in quantifier hierarchy"
                                .to_owned(),
                        });
                    }
                }
            }
        }
        UndeterminedCode::ResourceLimitExceeded => {
            acts.extend(actions_for_undetermined(
                UndeterminedCode::ResourceLimitExceeded,
                limit_info.as_ref(),
                &detail,
            ));
        }
        _ => {}
    }

    let mut certs = BTreeMap::new();
    let mut backends_used = vec![BackendKind::FiniteRepair];
    let mut applicability_checks = Vec::new();
    let mut applicability_ok = code == UndeterminedCode::UnobservedDependency;
    if let Some(qh) = qh_report {
        certs.insert("quantifier_hierarchy".to_owned(), qh.to_wire_json());
        backends_used.push(BackendKind::Partial);
        applicability_ok &= qh.checks.iter().all(|c| c.passed);
        applicability_checks = qh.checks;
    }

    let finding = if code == UndeterminedCode::ResourceLimitExceeded
        && let Some(info) = &limit_info
    {
        make_resource_limit_finding("f_fin_undet", detail.clone(), detail.clone(), info)
    } else if code == UndeterminedCode::GuardedOperationRequiresModelCheck {
        crate::shigure_bridge::make_guarded_undetermined_finding(
            "f_fin_undet",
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
            id: "f_fin_undet".to_owned(),
            kind: FindingKind::UndeterminedReason,
            severity: Severity::Blocking,
            code: FindingCode::Undetermined(code),
            title: detail.clone(),
            detail: archsig_ir::finding_detail::undetermined_detail_with_extras(
                code,
                detail.clone(),
                &extras,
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
            missing_slots: mslots,
            next_actions: acts,
            scope_kind: ProofScopeKind::PartialEvaluation,
            backends_used,
            applicability_satisfied: applicability_ok,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: false,
            caveat: "finite repair could not conclude definitively".to_owned(),
            applicability_checks,
            certificates: certs,
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
            inputs_doc,
        },
    )
}

fn finite_solution_to_candidate(idx: usize, s: &FiniteRepairSolution) -> CandidateEntry {
    let assign_json: Vec<WireJson> = s
        .assignments
        .iter()
        .map(|((subj, field), val)| {
            WireJson::obj([
                ("subject", WireJson::Str(subj.clone())),
                ("field", WireJson::Str(field.clone())),
                ("value", encode_ir_value(val)),
            ])
        })
        .collect();
    let scope_json: Vec<WireJson> = s
        .changed_scope
        .iter()
        .map(|(subj, field)| WireJson::Str(format!("{subj}.{field}")))
        .collect();
    CandidateEntry {
        index: idx,
        kind: "repair".to_owned(),
        label: if s.assignments.is_empty() {
            "noop".to_owned()
        } else {
            format_repair_assignments(&s.assignments)
        },
        cost: Some(s.total_cost.to_display_string()),
        payload: WireJson::obj([
            ("snapshot", WireJson::Str(s.snapshot_id.clone())),
            ("assignments", WireJson::Arr(assign_json)),
            ("changed_scope", WireJson::Arr(scope_json)),
            (
                "total_cost",
                WireJson::Str(s.total_cost.to_display_string()),
            ),
            (
                "reevaluation_verified",
                WireJson::Bool(s.reevaluation_verified),
            ),
        ]),
    }
}
