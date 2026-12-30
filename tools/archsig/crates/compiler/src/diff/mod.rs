//! Stage B-4 パス 6 `diff`: 実ファイル変更の影響範囲（`--impact`）とスナップショット／候補適用前後比較・SNF 再利用（Finding 6・7 対応）。

pub(crate) mod revision;
pub(crate) mod revision_lower;

use crate::diff::revision::{DiffEvalSummary, DiffRevisionArgs, run_diff_revision};
use crate::inv_support::DepAnalysisMode;
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, EvalErrorHandleArgs, finalize_compute_outcome,
    handle_eval_error, make_cache_key, try_load_cached_compute,
};
use archsig_eval::{
    EvalError, InvariantEvalOutcome, InvariantStatus, SlotKey, VerifyEvalOptions,
    evaluate_invariants, format_ir_value, resolve_target_snapshot,
};
use archsig_ir::model::{FieldState, IrDeclKind, IrNode, IrSnapshot};
use archsig_ir::provenance::provenance_to_location;
use archsig_ir::store::{HandleRef, load_handle_checked};
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, Finding, FindingCode, FindingKind, IrError, IrResult,
    NextAction, ProofScopeKind, ResourceLimitInfo, ResponseEnvelope, Severity, SnapshotOverlay,
    SourceLocation, UndeterminedCode, Verdict, WireJson, WireJsonExt, extract_overlay_from_handle,
    resolve_named_decl,
};
use archsig_lang::lock::{AnchorStatus, LockCheckReport};
use std::collections::{BTreeMap, BTreeSet};

/// `archsig diff` 実行モード。
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DiffMode {
    Impact,
    Snapshots,
}

impl DiffMode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Impact => "impact",
            Self::Snapshots => "snapshots",
        }
    }
}

/// `archsig diff` 実行要求。
#[derive(Clone, Debug)]
pub struct DiffRequest {
    pub mode: DiffMode,
    pub changed_anchors: Vec<String>,
    pub base_snapshot: Option<String>,
    pub target_snapshot: Option<String>,
    pub on_handle: Option<String>,
    pub targets: Vec<String>,
    pub force_snf_reuse: bool,
}

impl Default for DiffRequest {
    fn default() -> Self {
        Self {
            mode: DiffMode::Snapshots,
            changed_anchors: Vec::new(),
            base_snapshot: None,
            target_snapshot: None,
            on_handle: None,
            targets: Vec::new(),
            force_snf_reuse: false,
        }
    }
}

fn split_anchor_range(trimmed: &str) -> (&str, Option<&str>) {
    match trimmed.rsplit_once(':') {
        Some((p, r))
            if r == "file"
                || (!r.is_empty() && r.bytes().all(|b| b.is_ascii_digit()))
                || r.split_once('-').is_some_and(|(a, b)| {
                    !a.is_empty()
                        && !b.is_empty()
                        && a.bytes().all(|x| x.is_ascii_digit())
                        && b.bytes().all(|x| x.is_ascii_digit())
                }) =>
        {
            (p, Some(r))
        }
        _ => (trimmed, None),
    }
}

fn normalize_changed_anchor(raw: &str) -> String {
    let trimmed = raw.trim();
    let (path_raw, range_opt) = split_anchor_range(trimmed);
    let unified = path_raw.replace('\\', "/");
    let mut segs: Vec<&str> = Vec::new();
    for seg in unified.split('/') {
        match seg {
            "" | "." => {}
            other => segs.push(other),
        }
    }
    let norm_path = if segs.is_empty() {
        unified
    } else {
        segs.join("/")
    };
    match range_opt {
        Some("file") => format!("{norm_path}:file"),
        Some(r) if !r.contains('-') => format!("{norm_path}:{r}-{r}"),
        Some(r) => format!("{norm_path}:{r}"),
        None => norm_path,
    }
}

impl DiffRequest {
    pub fn canonical_args(&self, resolved_base: Option<&str>) -> String {
        let opt_str = |v: &Option<String>| -> WireJson {
            v.as_ref()
                .map_or(WireJson::Null, |s| WireJson::Str(s.clone()))
        };
        WireJson::obj([
            ("mode", WireJson::Str(self.mode.as_str().to_owned())),
            (
                "changed_anchors",
                WireJson::Arr(
                    self.changed_anchors
                        .iter()
                        .map(|s| normalize_changed_anchor(s))
                        .map(WireJson::Str)
                        .collect(),
                ),
            ),
            (
                "base_snapshot",
                resolved_base.map_or(opt_str(&self.base_snapshot), |s| {
                    WireJson::Str(s.to_owned())
                }),
            ),
            ("target_snapshot", opt_str(&self.target_snapshot)),
            ("on_handle", opt_str(&self.on_handle)),
            (
                "targets",
                WireJson::Arr(self.targets.iter().cloned().map(WireJson::Str).collect()),
            ),
            ("force_snf_reuse", WireJson::Bool(self.force_snf_reuse)),
        ])
        .to_canonical_json_line()
    }
}

/// `archsig.lock` 検査結果からドリフト・行移動・未固定・欠損アンカーパス一覧（ソート重複排除済み）を抽出する。
pub fn stale_anchors_from_lock_report(report: &LockCheckReport) -> Vec<String> {
    let mut paths = BTreeSet::new();
    for entry in &report.anchors {
        if matches!(
            entry.status,
            AnchorStatus::StaleContent { .. }
                | AnchorStatus::LineShifted { .. }
                | AnchorStatus::MissingFile
                | AnchorStatus::Unlocked
        ) {
            paths.insert(entry.path.clone());
        }
    }
    for (path, _) in &report.stale_lock_only_anchors {
        paths.insert(path.clone());
    }
    paths.into_iter().collect()
}

/// `archsig.lock` 検査結果から行範囲粒度（`path:range_label`）の精密変更アンカーキー一覧を抽出する。
pub fn stale_anchor_keys_from_lock_report(report: &LockCheckReport) -> Vec<String> {
    let mut keys = BTreeSet::new();
    for entry in &report.anchors {
        if matches!(
            entry.status,
            AnchorStatus::StaleContent { .. }
                | AnchorStatus::LineShifted { .. }
                | AnchorStatus::MissingFile
                | AnchorStatus::Unlocked
        ) {
            keys.insert(format!("{}:{}", entry.path, entry.range_label));
        }
    }
    for (path, label) in &report.stale_lock_only_anchors {
        keys.insert(format!("{path}:{label}"));
    }
    keys.into_iter().collect()
}

/// `archsig diff` コンパイル＆実行エントリポイント。
pub fn compile_and_run_diff(
    ctx: &CompileCtx<'_>,
    req: &DiffRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    compile_and_run_diff_with_dep_mode(ctx, req, DepAnalysisMode::Pruned)
}

/// 依存解析モード明示指定の `diff` エントリポイント（差分検証・オラクル比較用）。
pub fn compile_and_run_diff_with_dep_mode(
    ctx: &CompileCtx<'_>,
    req: &DiffRequest,
    dep_mode: DepAnalysisMode,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    archsig_shigure::control::run_with_context(&ctx.ir.limits, ctx.control, || {
        compile_and_run_diff_with_dep_mode_inner(ctx, req, dep_mode)
    })
}

fn compile_and_run_diff_with_dep_mode_inner(
    ctx: &CompileCtx<'_>,
    req: &DiffRequest,
    dep_mode: DepAnalysisMode,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let eff_ctx = CompileCtx {
        no_cache: ctx.no_cache || dep_mode == DepAnalysisMode::NaiveOracle,
        ..*ctx
    };
    for t in &req.targets {
        resolve_named_decl(&eff_ctx.ir.constraint_system.invariants, t, "target")?;
    }

    let resolved_base = match req.mode {
        DiffMode::Impact => None,
        DiffMode::Snapshots => Some(
            match resolve_target_snapshot(eff_ctx.ir, req.base_snapshot.as_deref()) {
                Ok(s) => s,
                Err(e) => {
                    return handle_eval_error(
                        &eff_ctx,
                        EvalErrorHandleArgs {
                            command: "diff",
                            canonical_args: &req.canonical_args(None),
                            cache_key: None,
                            snap_id: None,
                            backends_used: vec![BackendKind::Revision],
                            inputs_doc: WireJson::obj([(
                                "mode",
                                WireJson::Str("snapshots".to_owned()),
                            )]),
                        },
                        e,
                    );
                }
            },
        ),
    };

    let canonical_args = req.canonical_args(resolved_base.as_deref());
    let cache_key = make_cache_key(&eff_ctx, "diff", &canonical_args);
    let preloaded_snapshots = match req.mode {
        DiffMode::Impact => None,
        DiffMode::Snapshots => {
            let base_id = resolved_base.as_deref().unwrap_or_default();
            match prepare_diff_snapshots_target(
                &eff_ctx,
                base_id,
                req,
                &cache_key,
                &canonical_args,
            )? {
                Ok(v) => Some(v),
                Err(early) => return Ok(early),
            }
        }
    };
    if let Some(hit) = try_load_cached_compute(&eff_ctx, &cache_key)? {
        return Ok(hit);
    }

    match req.mode {
        DiffMode::Impact => run_diff_impact(&eff_ctx, req, &cache_key, &canonical_args),
        DiffMode::Snapshots => {
            let (base_id, base_snap, target_label, after_snap_opt, after_overlay_opt) =
                preloaded_snapshots.ok_or_else(|| {
                    IrError::internal("diff_state_error", "missing preloaded snapshot target")
                })?;
            run_diff_snapshots(
                &eff_ctx,
                DiffSnapshotsArgs {
                    base_id,
                    base_snap,
                    target_label,
                    after_snap_opt,
                    after_overlay_opt,
                    req,
                    cache_key: &cache_key,
                    canonical_args: &canonical_args,
                    dep_mode,
                },
            )
        }
    }
}

fn run_diff_impact(
    ctx: &CompileCtx<'_>,
    req: &DiffRequest,
    cache_key: &archsig_ir::store::CommandCacheKey,
    canonical_args: &str,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let normalized_changed: Vec<String> = req
        .changed_anchors
        .iter()
        .map(|p| normalize_changed_anchor(p))
        .collect();
    let seeds: Vec<IrNode> = normalized_changed
        .iter()
        .map(|p| IrNode::Anchor(p.clone()))
        .collect();
    let cone = ctx.ir.dependency_graph.invalidation_cone(&seeds);
    let affected_decls = ctx.ir.dependency_graph.affected_law_decls(&seeds);

    let mut impacted_snapshots = BTreeSet::new();
    let mut impacted_subjects = BTreeSet::new();
    let mut impacted_derived = BTreeSet::new();
    let mut impact_locs: Vec<SourceLocation> = Vec::new();
    for prov in ctx.ir.object_model.origins.values() {
        if prov.anchor_path.as_ref().is_some_and(|p| {
            normalized_changed.iter().any(|ch| {
                if ch == p {
                    return true;
                }
                let (cp, cr) = split_anchor_range(ch);
                if cp != p {
                    return false;
                }
                match (cr, prov.line_start, prov.line_end) {
                    (Some("file"), _, _) | (_, None, _) => true,
                    (Some(r), Some(ps), pe_opt) => {
                        let pe = pe_opt.unwrap_or(ps);
                        if let Some((a, b)) = r.split_once('-') {
                            a.parse::<usize>()
                                .ok()
                                .zip(b.parse::<usize>().ok())
                                .is_some_and(|(cs, ce)| cs <= pe && ps <= ce)
                        } else {
                            r.parse::<usize>()
                                .ok()
                                .is_some_and(|cl| cl <= pe && ps <= cl)
                        }
                    }
                    _ => false,
                }
            })
        }) && let Some(loc) = provenance_to_location(prov)
            && !impact_locs.contains(&loc)
        {
            impact_locs.push(loc);
        }
    }

    for node in &cone {
        match node {
            IrNode::Slot {
                snapshot,
                subject,
                field,
            } => {
                impacted_snapshots.insert(snapshot.clone());
                impacted_subjects.insert(format!("{snapshot}.{subject}.{field}"));
                if let Some(sub) = ctx
                    .ir
                    .object_model
                    .snapshots
                    .get(snapshot)
                    .and_then(|s| s.subjects.get(subject))
                    && let Some(loc) = provenance_to_location(&sub.provenance)
                    && !impact_locs.contains(&loc)
                {
                    impact_locs.push(loc);
                }
            }
            IrNode::TypeField { type_qname, field } => {
                impacted_subjects.insert(format!("{type_qname}.{field}"));
            }
            IrNode::Derived(d) => {
                if let Some(rest) = d
                    .strip_prefix("subject:")
                    .or_else(|| d.strip_prefix("complete:"))
                    .or_else(|| d.strip_prefix("alias:"))
                    && let Some((snap_id, _)) = rest.split_once(':')
                {
                    impacted_snapshots.insert(snap_id.to_owned());
                }
                impacted_derived.insert(d.clone());
            }
            IrNode::Anchor(_) | IrNode::LawDecl { .. } => {}
        }
    }

    let mut known_anchor_paths: BTreeSet<String> = BTreeSet::new();
    for prov in ctx.ir.object_model.origins.values() {
        if let Some(p) = &prov.anchor_path {
            known_anchor_paths.insert(p.clone());
        }
    }
    for snap in ctx.ir.object_model.snapshots.values() {
        for subj in snap.subjects.values() {
            if let Some(p) = &subj.provenance.anchor_path {
                known_anchor_paths.insert(p.clone());
            }
            for fstate in subj.fields.values() {
                if let archsig_ir::model::FieldState::Known { provenance, .. } = fstate
                    && let Some(p) = &provenance.anchor_path
                {
                    known_anchor_paths.insert(p.clone());
                }
            }
        }
    }
    let mut matched_anchors: Vec<String> = Vec::new();
    let mut unmodeled_paths: Vec<String> = Vec::new();
    for ch_path in &normalized_changed {
        let is_matched = known_anchor_paths.contains(ch_path)
            || !ctx
                .ir
                .dependency_graph
                .invalidation_cone(&[IrNode::Anchor(ch_path.clone())])
                .iter()
                .all(|n| matches!(n, IrNode::Anchor(_)));
        if is_matched {
            if !matched_anchors.contains(ch_path) {
                matched_anchors.push(ch_path.clone());
            }
        } else if !unmodeled_paths.contains(ch_path) {
            unmodeled_paths.push(ch_path.clone());
        }
    }

    let mut findings = Vec::new();
    let mut candidates = Vec::new();
    let mut next_actions = Vec::new();

    for (ui, upath) in unmodeled_paths.iter().enumerate() {
        findings.push(Finding {
            id: format!("diff.impact.unmodeled.{ui}"),
            kind: FindingKind::VisibilityGap,
            severity: Severity::Warning,
            code: FindingCode::Domain(archsig_ir::DomainFindingCode::UnmodeledChangedPath),
            title: format!("unmodeled changed path `{upath}` has no anchor in `.archmap`"),
            detail: WireJson::obj([
                ("path", WireJson::Str(upath.clone())),
                (
                    "detail",
                    WireJson::Str(format!(
                        "changed path `{upath}` is not anchored by any origin in `.archmap`; impact on unmodeled code is not covered by current Laws"
                    )),
                ),
            ]),
            locations: Vec::new(),
        });
    }

    for (kind, qname) in &affected_decls {
        findings.push(Finding {
            id: format!("diff.impact.decl.{qname}"),
            kind: FindingKind::Regression,
            severity: if *kind == IrDeclKind::Invariant {
                Severity::Warning
            } else {
                Severity::Info
            },
            code: FindingCode::Domain(archsig_ir::DomainFindingCode::ImpactedLawDecl),
            title: format!("impacted declaration: {qname}"),
            detail: WireJson::obj([
                ("qname", WireJson::Str(qname.clone())),
                ("decl_kind", WireJson::Str(kind.as_str().to_owned())),
            ]),
            locations: impact_locs.clone(),
        });
        candidates.push(CandidateEntry {
            index: candidates.len(),
            kind: "impacted_declaration".to_owned(),
            label: qname.clone(),
            cost: None,
            payload: WireJson::obj([
                ("qname", WireJson::Str(qname.clone())),
                ("decl_kind", WireJson::Str(kind.as_str().to_owned())),
            ]),
        });
        if *kind == IrDeclKind::Invariant {
            next_actions.push(NextAction::RunCommand {
                command: format!("archsig verify --target {qname}"),
                reason: format!("re-verify impacted invariant `{qname}`"),
            });
        }
    }
    let diff_handle = crate::shigure_bridge::compute_outcome_handle(ctx, "diff", canonical_args);
    if affected_decls
        .iter()
        .any(|(k, _)| *k == IrDeclKind::Invariant)
    {
        next_actions.push(NextAction::RunCommand {
            command: format!("archsig verify --from-diff {diff_handle}"),
            reason: format!(
                "incrementally re-verify impacted invariant(s) in a single pass using `{diff_handle}`"
            ),
        });
    }
    if !affected_decls.is_empty() {
        next_actions.push(NextAction::RunCommand {
            command: format!("archsig plan-obs --test-cases --from-diff {diff_handle}"),
            reason: format!(
                "derive minimal QA regression test plan scoped to {} impacted declaration(s)",
                affected_decls.len()
            ),
        });
    }

    let unmodeled_count = unmodeled_paths.len();
    let mut certificates = BTreeMap::new();
    certificates.insert(
        "invalidation_cone".to_owned(),
        WireJson::obj([
            (
                "changed_anchors",
                WireJson::Arr(normalized_changed.into_iter().map(WireJson::Str).collect()),
            ),
            (
                "matched_anchors",
                WireJson::Arr(matched_anchors.into_iter().map(WireJson::Str).collect()),
            ),
            (
                "unmodeled_paths",
                WireJson::Arr(unmodeled_paths.into_iter().map(WireJson::Str).collect()),
            ),
            (
                "affected_law_decls",
                WireJson::Arr(
                    affected_decls
                        .iter()
                        .map(|(_, q)| WireJson::Str(q.clone()))
                        .collect(),
                ),
            ),
            (
                "impacted_snapshots",
                WireJson::Arr(impacted_snapshots.into_iter().map(WireJson::Str).collect()),
            ),
            (
                "impacted_subjects",
                WireJson::Arr(impacted_subjects.into_iter().map(WireJson::Str).collect()),
            ),
            (
                "impacted_derived",
                WireJson::Arr(impacted_derived.into_iter().map(WireJson::Str).collect()),
            ),
        ]),
    );

    let inputs_doc = WireJson::obj([
        ("mode", WireJson::Str("impact".to_owned())),
        (
            "changed_anchors",
            WireJson::Arr(
                req.changed_anchors
                    .iter()
                    .cloned()
                    .map(WireJson::Str)
                    .collect(),
            ),
        ),
    ]);

    let summary = if unmodeled_count > 0 {
        format!(
            "diff --impact: {} affected declaration(s) across {} path(s) ({unmodeled_count} unmodeled)",
            affected_decls.len(),
            req.changed_anchors.len()
        )
    } else {
        format!(
            "diff --impact: {} affected declaration(s) across {} anchor(s)",
            affected_decls.len(),
            req.changed_anchors.len()
        )
    };

    finalize_compute_outcome(
        ctx,
        Some(cache_key),
        ComputeOutcomeArgs {
            command: "diff",
            canonical_args,
            verdict: Verdict::Established,
            interrupt_kind: None,
            summary,
            findings,
            candidates,
            missing_slots: Vec::new(),
            next_actions,
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: vec![BackendKind::Revision],
            applicability_satisfied: true,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: true,
            caveat: "exact bidirectional IR dependency graph impact cone".to_owned(),
            applicability_checks: Vec::new(),
            certificates,
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
            inputs_doc,
        },
    )
}

type PreloadedDiffSnapshots<'a> = (
    &'a str,
    &'a IrSnapshot,
    String,
    Option<&'a IrSnapshot>,
    Option<SnapshotOverlay>,
);

fn prepare_diff_snapshots_target<'a>(
    ctx: &CompileCtx<'a>,
    base_id: &'a str,
    req: &DiffRequest,
    cache_key: &archsig_ir::store::CommandCacheKey,
    canonical_args: &str,
) -> IrResult<Result<PreloadedDiffSnapshots<'a>, (ResponseEnvelope, EvidenceDoc)>> {
    let base_snap = ctx.ir.object_model.snapshots.get(base_id).ok_or_else(|| {
        IrError::usage("unknown_snapshot", format!("snapshot `{base_id}` missing"))
    })?;

    if let Some(hraw) = &req.on_handle {
        let sd = ctx.state_dir.ok_or_else(|| {
            IrError::usage(
                "missing_state_dir",
                "`diff --on` requires a state directory containing handles",
            )
        })?;
        let href = HandleRef::parse(hraw)?;
        let loaded = load_handle_checked(sd, &href, &ctx.ir.ir_digest)?;
        let mut ov = match extract_overlay_from_handle(&loaded, &href) {
            Ok(v) => v,
            Err(e) => {
                let ee = match e.exit {
                    archsig_lang::error::LangExitKind::Usage => EvalError::usage(e.message),
                    _ => EvalError::invalid(e.message),
                };
                return handle_eval_error(
                    ctx,
                    EvalErrorHandleArgs {
                        command: "diff",
                        canonical_args,
                        cache_key: Some(cache_key),
                        snap_id: Some(base_id),
                        backends_used: vec![BackendKind::Revision],
                        inputs_doc: WireJson::obj([("on", WireJson::Str(hraw.clone()))]),
                    },
                    ee,
                )
                .map(Err);
            }
        };
        if ov.snapshot_id.as_deref().is_some_and(|sid| sid != base_id) {
            for (subj, _) in ov.override_keys() {
                if !base_snap.subjects.contains_key(subj) {
                    return Err(IrError::usage(
                        "snapshot_mismatch",
                        format!(
                            "handle `{hraw}` targets snapshot `{}` whose subject `{subj}` is absent from base snapshot `{base_id}`",
                            ov.snapshot_id.as_deref().unwrap_or("")
                        ),
                    ));
                }
            }
        }
        ov.snapshot_id = Some(base_id.to_owned());
        Ok(Ok((base_id, base_snap, hraw.clone(), None, Some(ov))))
    } else {
        let tid = req.target_snapshot.as_deref().ok_or_else(|| {
            IrError::usage(
                "missing_target_snapshot",
                "`diff` snapshot comparison requires a second snapshot or `--on <handle>`",
            )
        })?;
        let tsnap = ctx.ir.object_model.snapshots.get(tid).ok_or_else(|| {
            IrError::usage("unknown_snapshot", format!("snapshot `{tid}` missing"))
        })?;
        Ok(Ok((base_id, base_snap, tid.to_owned(), Some(tsnap), None)))
    }
}

struct DiffSnapshotsArgs<'a> {
    base_id: &'a str,
    base_snap: &'a IrSnapshot,
    target_label: String,
    after_snap_opt: Option<&'a IrSnapshot>,
    after_overlay_opt: Option<SnapshotOverlay>,
    req: &'a DiffRequest,
    cache_key: &'a archsig_ir::store::CommandCacheKey,
    canonical_args: &'a str,
    dep_mode: DepAnalysisMode,
}

fn run_diff_snapshots(
    ctx: &CompileCtx<'_>,
    args: DiffSnapshotsArgs<'_>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let DiffSnapshotsArgs {
        base_id,
        base_snap,
        target_label,
        after_snap_opt,
        after_overlay_opt,
        req,
        cache_key,
        canonical_args,
        dep_mode,
    } = args;
    let inputs_doc = WireJson::obj([
        ("mode", WireJson::Str("snapshots".to_owned())),
        ("base", WireJson::Str(base_id.to_owned())),
        ("target", WireJson::Str(target_label.clone())),
    ]);

    let changed_slots = compute_changed_slots(
        ctx.ir,
        base_id,
        base_snap,
        after_snap_opt,
        after_overlay_opt.as_ref(),
    );

    let base_opts = VerifyEvalOptions {
        snapshot: Some(base_id.to_owned()),
        targets: req.targets.clone(),
        bindings: BTreeMap::new(),
        overlay: None,
        excluded_subjects: None,
    };
    let base_evals = match evaluate_invariants(ctx.ir, &base_opts, Some(ctx.control)) {
        Ok(v) => v,
        Err(e) => {
            return handle_eval_error(
                ctx,
                EvalErrorHandleArgs {
                    command: "diff",
                    canonical_args,
                    cache_key: Some(cache_key),
                    snap_id: Some(base_id),
                    backends_used: vec![BackendKind::Revision],
                    inputs_doc,
                },
                e,
            );
        }
    };

    let after_eval_snap = if after_overlay_opt.is_some() {
        base_id.to_owned()
    } else {
        target_label.clone()
    };
    let after_opts = VerifyEvalOptions {
        snapshot: Some(after_eval_snap.clone()),
        targets: req.targets.clone(),
        bindings: BTreeMap::new(),
        overlay: after_overlay_opt.clone(),
        excluded_subjects: None,
    };
    let after_evals = match evaluate_invariants(ctx.ir, &after_opts, Some(ctx.control)) {
        Ok(v) => v,
        Err(e) => {
            return handle_eval_error(
                ctx,
                EvalErrorHandleArgs {
                    command: "diff",
                    canonical_args,
                    cache_key: Some(cache_key),
                    snap_id: Some(&after_eval_snap),
                    backends_used: vec![BackendKind::Revision],
                    inputs_doc,
                },
                e,
            );
        }
    };

    let (pre_findings, pre_next_actions, after_status_info) = collect_diff_findings(
        base_snap,
        after_snap_opt,
        &changed_slots,
        &base_evals,
        &after_evals,
    );

    run_diff_revision(
        ctx,
        req,
        DiffRevisionArgs {
            base_snap,
            after_snap_opt,
            after_overlay_opt: after_overlay_opt.as_ref(),
            summary_in: DiffEvalSummary {
                base_id,
                after_eval_snap: &after_eval_snap,
                target_label: &target_label,
                changed_slots: &changed_slots,
                base_evals: &base_evals,
                after_evals: &after_evals,
                pre_findings,
                pre_next_actions,
                after_has_refuted: after_status_info.has_refuted,
                after_undetermined: after_status_info.first_undetermined,
            },
            cache_key,
            canonical_args,
            inputs_doc,
            dep_mode,
        },
    )
}

fn compute_changed_slots(
    ir: &archsig_ir::UnifiedIr,
    base_id: &str,
    base_snap: &IrSnapshot,
    after_snap_opt: Option<&IrSnapshot>,
    after_overlay_opt: Option<&archsig_ir::SnapshotOverlay>,
) -> Vec<(String, String, Option<String>, Option<String>)> {
    let mut keys = BTreeSet::new();
    for (sid, subj) in &base_snap.subjects {
        for f in subj.fields.keys() {
            keys.insert((sid.clone(), f.clone()));
        }
    }
    if let Some(after_s) = after_snap_opt {
        for (sid, subj) in &after_s.subjects {
            for f in subj.fields.keys() {
                keys.insert((sid.clone(), f.clone()));
            }
        }
    }
    if let Some(ov) = after_overlay_opt {
        for (sid, f) in ov.override_keys() {
            keys.insert((sid.clone(), f.clone()));
        }
    }

    let mut changed = Vec::new();
    for (sid, f) in keys {
        let before_val = base_snap
            .subjects
            .get(&sid)
            .and_then(|s| s.fields.get(&f))
            .and_then(|fs| match fs {
                FieldState::Known { value, .. } => {
                    Some(value.resolve_self_snap(base_id).into_owned())
                }
                FieldState::Missing { .. } => None,
            });
        let (after_val, after_snap_id) = if let Some(ov) = after_overlay_opt {
            (
                ov.lookup_field(ir, base_id, &sid, &f)
                    .known_value()
                    .map(|v| v.resolve_self_snap(base_id).into_owned()),
                base_id,
            )
        } else if let Some(after_s) = after_snap_opt {
            (
                after_s
                    .subjects
                    .get(&sid)
                    .and_then(|s| s.fields.get(&f))
                    .and_then(|fs| match fs {
                        FieldState::Known { value, .. } => {
                            Some(value.resolve_self_snap(&after_s.id).into_owned())
                        }
                        FieldState::Missing { .. } => None,
                    }),
                after_s.id.as_str(),
            )
        } else {
            (None, base_id)
        };
        let same_semantic = match (&before_val, &after_val) {
            (None, None) => true,
            (Some(b), Some(a)) => {
                let b_norm = canonicalize_self_snap_refs(b, base_id);
                let a_norm = canonicalize_self_snap_refs(a, after_snap_id);
                archsig_eval::values_equal(&b_norm, &a_norm)
            }
            _ => false,
        };
        if !same_semantic {
            changed.push((
                sid,
                f,
                before_val.as_ref().map(format_ir_value),
                after_val.as_ref().map(format_ir_value),
            ));
        }
    }
    changed
}

pub(crate) fn canonicalize_self_snap_refs(
    val: &archsig_ir::IrValue,
    snap_id: &str,
) -> archsig_ir::IrValue {
    use archsig_ir::IrValue;
    match val {
        IrValue::SubjectRef { snapshot, subject } if snapshot == snap_id => {
            IrValue::SelfSubjectRef(subject.clone())
        }
        IrValue::Some(inner) => {
            IrValue::Some(Box::new(canonicalize_self_snap_refs(inner, snap_id)))
        }
        IrValue::Tuple(vs) => IrValue::Tuple(
            vs.iter()
                .map(|v| canonicalize_self_snap_refs(v, snap_id))
                .collect(),
        ),
        IrValue::List(vs) => IrValue::List(
            vs.iter()
                .map(|v| canonicalize_self_snap_refs(v, snap_id))
                .collect(),
        ),
        IrValue::Set(vs) => IrValue::Set(
            vs.iter()
                .map(|v| canonicalize_self_snap_refs(v, snap_id))
                .collect(),
        ),
        IrValue::Map(ps) => IrValue::Map(
            ps.iter()
                .map(|(k, v)| {
                    (
                        canonicalize_self_snap_refs(k, snap_id),
                        canonicalize_self_snap_refs(v, snap_id),
                    )
                })
                .collect(),
        ),
        IrValue::Ctor { path, args } => IrValue::Ctor {
            path: path.clone(),
            args: args
                .iter()
                .map(|a| canonicalize_self_snap_refs(a, snap_id))
                .collect(),
        },
        _ => val.clone(),
    }
}

struct AfterStatusInfo {
    has_refuted: bool,
    first_undetermined: Option<(
        UndeterminedCode,
        Option<ResourceLimitInfo>,
        BTreeSet<SlotKey>,
        String,
    )>,
}

fn collect_diff_findings(
    base_snap: &IrSnapshot,
    after_snap_opt: Option<&IrSnapshot>,
    changed_slots: &[(String, String, Option<String>, Option<String>)],
    base_evals: &[InvariantEvalOutcome],
    after_evals: &[InvariantEvalOutcome],
) -> (Vec<Finding>, Vec<NextAction>, AfterStatusInfo) {
    let mut findings = Vec::new();
    let mut next_actions = Vec::new();
    let mut has_refuted = false;
    let mut first_undetermined: Option<(
        UndeterminedCode,
        Option<ResourceLimitInfo>,
        BTreeSet<SlotKey>,
        String,
    )> = None;

    for (i, (sid, fld, before_v, after_v)) in changed_slots.iter().enumerate() {
        let slot_locs: Vec<SourceLocation> = after_snap_opt
            .and_then(|s| s.subjects.get(sid))
            .or_else(|| base_snap.subjects.get(sid))
            .and_then(|sub| provenance_to_location(&sub.provenance))
            .into_iter()
            .collect();
        findings.push(Finding {
            id: format!("diff.slot.{i}"),
            kind: FindingKind::MigrationStep,
            severity: Severity::Info,
            code: FindingCode::Domain(archsig_ir::DomainFindingCode::SlotChanged),
            title: format!("changed `{sid}.{fld}`"),
            detail: WireJson::obj([
                ("subject", WireJson::Str(sid.clone())),
                ("field", WireJson::Str(fld.clone())),
                (
                    "before",
                    before_v
                        .as_ref()
                        .map_or(WireJson::Null, |v| WireJson::Str(v.clone())),
                ),
                (
                    "after",
                    after_v
                        .as_ref()
                        .map_or(WireJson::Null, |v| WireJson::Str(v.clone())),
                ),
            ]),
            locations: slot_locs,
        });
    }

    let base_map: BTreeMap<&str, &InvariantEvalOutcome> =
        base_evals.iter().map(|e| (e.qname.as_str(), e)).collect();
    for after_e in after_evals {
        match &after_e.status {
            InvariantStatus::Refuted { .. } => has_refuted = true,
            InvariantStatus::Undetermined {
                code,
                limit_info,
                missing_slots,
                detail,
                ..
            } if first_undetermined.is_none() => {
                first_undetermined = Some((
                    *code,
                    limit_info.clone(),
                    missing_slots.clone(),
                    detail.clone(),
                ));
            }
            _ => {}
        }

        let Some(before_e) = base_map.get(after_e.qname.as_str()) else {
            continue;
        };
        match (&before_e.status, &after_e.status) {
            (
                InvariantStatus::Established { .. } | InvariantStatus::Undetermined { .. },
                InvariantStatus::Refuted {
                    detail, locations, ..
                },
            ) => {
                findings.push(Finding {
                    id: format!("diff.regression.{}", after_e.qname),
                    kind: FindingKind::Regression,
                    severity: Severity::Blocking,
                    code: FindingCode::Domain(archsig_ir::DomainFindingCode::InvariantRegression),
                    title: format!("regression on `{}` (-> refuted)", after_e.qname),
                    detail: WireJson::obj([
                        ("invariant", WireJson::Str(after_e.qname.clone())),
                        ("detail", WireJson::Str(detail.clone())),
                    ]),
                    locations: locations.clone(),
                });
                next_actions.push(NextAction::RunCommand {
                    command: format!("archsig verify --target {}", after_e.qname),
                    reason: format!("inspect regression details on `{}`", after_e.qname),
                });
            }
            (
                InvariantStatus::Established { .. },
                InvariantStatus::Undetermined {
                    code,
                    detail,
                    locations,
                    ..
                },
            ) => {
                findings.push(Finding {
                    id: format!("diff.degraded.{}", after_e.qname),
                    kind: FindingKind::Regression,
                    severity: Severity::Blocking,
                    code: FindingCode::Domain(
                        archsig_ir::DomainFindingCode::InvariantDegradedToUndetermined,
                    ),
                    title: format!(
                        "invariant `{}` degraded from established to undetermined ({})",
                        after_e.qname,
                        code.as_str()
                    ),
                    detail: WireJson::obj([
                        ("invariant", WireJson::Str(after_e.qname.clone())),
                        ("code", WireJson::Str(code.as_str().to_owned())),
                        ("detail", WireJson::Str(detail.clone())),
                    ]),
                    locations: locations.clone(),
                });
            }
            (
                InvariantStatus::Refuted { .. },
                InvariantStatus::Refuted {
                    detail, locations, ..
                },
            ) => {
                findings.push(Finding {
                    id: format!("diff.still_refuted.{}", after_e.qname),
                    kind: FindingKind::Violation,
                    severity: Severity::Blocking,
                    code: FindingCode::Domain(archsig_ir::DomainFindingCode::InvariantStillRefuted),
                    title: format!("invariant `{}` remains refuted", after_e.qname),
                    detail: WireJson::obj([
                        ("invariant", WireJson::Str(after_e.qname.clone())),
                        ("detail", WireJson::Str(detail.clone())),
                    ]),
                    locations: locations.clone(),
                });
            }
            (
                InvariantStatus::Refuted {
                    locations: prev_locs,
                    ..
                }
                | InvariantStatus::Undetermined {
                    locations: prev_locs,
                    ..
                },
                InvariantStatus::Established { .. },
            ) => {
                findings.push(Finding {
                    id: format!("diff.fixed.{}", after_e.qname),
                    kind: FindingKind::MigrationStep,
                    severity: Severity::Info,
                    code: FindingCode::Domain(archsig_ir::DomainFindingCode::InvariantFixed),
                    title: format!("invariant `{}` now established", after_e.qname),
                    detail: WireJson::obj([("invariant", WireJson::Str(after_e.qname.clone()))]),
                    locations: prev_locs.clone(),
                });
            }
            _ => {}
        }
    }

    (
        findings,
        next_actions,
        AfterStatusInfo {
            has_refuted,
            first_undetermined,
        },
    )
}
