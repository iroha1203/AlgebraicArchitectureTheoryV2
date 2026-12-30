//! Stage B-2 パス 2 `solve` 全 7 経路ディスパッチャおよび経路 1（有限修復核）。

pub(crate) mod algebraic;
pub(crate) mod algebraic_advanced;
pub(crate) mod algebraic_finalize;
pub(crate) mod ariadne_cache;
pub(crate) mod ariadne_finalize;
pub(crate) mod ariadne_solve;
pub(crate) mod bounded_int;
pub(crate) mod bounded_int_solver;
pub(crate) mod coalgebra_lower;
pub(crate) mod coalgebra_solve;
pub(crate) mod coalgebra_specialize;
pub(crate) mod diagnose;
pub(crate) mod each_violating;
pub(crate) mod finite_repair;
pub(crate) mod finite_repair_decomp;
pub(crate) mod finite_repair_decomp_graph;
pub(crate) mod finite_repair_helpers;
pub(crate) mod finite_repair_run;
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

use crate::shigure_bridge::{CompileCtx, eval_err_to_ir, make_cache_key, try_load_cached_compute};
use crate::solve::algebraic::run_solve_algebraic;
use crate::solve::finite_repair::resolve_change_decl;
use crate::solve::finite_repair_run::run_finite_repair_path;
use crate::solve::future_req::run_solve_future_req;
use crate::solve::optimize::run_solve_optimize;
use archsig_eval::resolve_target_snapshot;
use archsig_ir::{
    BackendKind, EvidenceDoc, IrChange, IrError, IrResult, IrValue, ProofScopeKind,
    ResponseEnvelope, UndeterminedCode, Verdict, WireJson, WireJsonExt,
};
use archsig_lang::check::schema::ResolvedType;
use std::collections::BTreeMap;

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
