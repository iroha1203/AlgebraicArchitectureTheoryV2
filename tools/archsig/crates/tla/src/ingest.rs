//! `archsig tla ingest`: TLC2 実行ログと `tla-mapping.json` から `.archmap` へ差分スナップショット還流を行う（`archsig_tla_bridge.md §3`）。

use crate::TlaOutOptions;
use crate::ident::{is_valid_lower_ident, is_valid_type_ref, sanitize_id};
use crate::ingest_map::{AppendSnapshotCtx, append_ingest_snapshot, parse_tla_option_record};
use crate::mapping::{ParsedMapping, parse_mapping_bytes};
use crate::render::{
    IntBound, TlaInterruptedArgs, TlaOutcomeArgs, finalize_tla_interrupted, finalize_tla_outcome,
};
use crate::tlc_log::{ParsedTlcLog, TlcOutcomeKind, parse_tlc_log_ext};
use archsig_common::canonical::sha256_digest;
use archsig_common::control::{Checkpoint, Control};
use archsig_common::fs::{self as cfs, PathOriginBase};
use archsig_common::limits::DEFAULT_MAX_FILE_BYTES;
use archsig_ir::error::fs_err_to_ir;
use archsig_ir::provenance::byte_span_to_line_range;
use archsig_ir::store::compute_handle_id;
use archsig_ir::{
    ApplicabilityCheck, EvidenceDoc, Finding, FindingKind, HumanGate, IrError, IrResult,
    NextAction, ProofScopeKind, ResponseEnvelope, Severity, SourceFreshness, SourceLocation,
    UnifiedIr, Verdict, WireJson, WireJsonExt,
};
use archsig_lang::ast::archmap::{OriginKind, OriginMode, SourceAnchor};
use archsig_lang::check::conclusion_injection::detect_conclusion_injection;
use archsig_lang::lock::{LockCheckMode, check_lock_with_root_opts};
use archsig_lang::record::{
    RecordTarget, RecordTransaction, RecordTxOptions, RecordWarning, WorkspaceMapTarget,
    reject_symlink_rel_components,
};
use archsig_lang::span::Span;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

#[derive(Clone, Debug)]
pub struct TlaIngestRequest {
    pub mapping_path: PathBuf,
    pub tlc_log_path: PathBuf,
    pub map_path: PathBuf,
    pub workspace_path: Option<PathBuf>,
    pub root_dir: Option<PathBuf>,
    pub state_dir: Option<PathBuf>,
    pub snapshot_id: Option<String>,
    pub record_entity: Option<String>,
    pub record_subject: Option<String>,
    pub out_opts: TlaOutOptions,
    pub limits: BTreeMap<String, u64>,
    pub no_root: bool,
    pub max_file_bytes: u64,
    pub source_freshness: SourceFreshness,
}

#[derive(Clone, Debug)]
pub struct TlaIngestCliRequest<'a> {
    pub cwd: &'a Path,
    pub raw_map: Option<&'a Path>,
    pub mapping_path: PathBuf,
    pub tlc_log_path: PathBuf,
    pub workspace_path: Option<PathBuf>,
    pub root_dir: Option<PathBuf>,
    pub state_dir: Option<PathBuf>,
    pub snapshot_id: Option<String>,
    pub record_entity: Option<String>,
    pub record_subject: Option<String>,
    pub out_opts: TlaOutOptions,
    pub limits: BTreeMap<String, u64>,
    pub no_root: bool,
    pub max_file_bytes: u64,
}

fn canonical_ingest_args(
    mapping_path: &Path,
    tlc_log_path: &Path,
    map_display: &Path,
    snap_id: &str,
    record_entity: Option<&str>,
    record_subject: Option<&str>,
) -> String {
    WireJson::obj([
        ("mapping", WireJson::Str(mapping_path.display().to_string())),
        ("tlc_log", WireJson::Str(tlc_log_path.display().to_string())),
        ("map", WireJson::Str(map_display.display().to_string())),
        ("snapshot", WireJson::Str(snap_id.to_owned())),
        (
            "record_entity",
            record_entity.map_or(WireJson::Null, |e| WireJson::Str(e.to_owned())),
        ),
        (
            "record_subject",
            record_subject.map_or(WireJson::Null, |s| WireJson::Str(s.to_owned())),
        ),
    ])
    .to_canonical_json_line()
}

impl TlaIngestRequest {
    pub fn canonical_args(&self, snap_id: &str) -> String {
        canonical_ingest_args(
            &self.mapping_path,
            &self.tlc_log_path,
            &self.map_path,
            snap_id,
            self.record_entity.as_deref(),
            self.record_subject.as_deref(),
        )
    }
}

fn read_bounded_input(path: &Path, max_bytes: u64) -> IrResult<Vec<u8>> {
    cfs::read_bounded_no_symlink(path, max_bytes).map_err(|e| match e.kind {
        cfs::FsErrorKind::NotRegularFile => IrError::invalid(
            "invalid_input_file",
            format!("`{}` is not a regular file", path.display()),
        ),
        _ => fs_err_to_ir(e),
    })
}

fn resolve_standalone_map_path(cwd: &Path, raw_map: Option<&Path>) -> IrResult<PathBuf> {
    let Some(raw) = raw_map else {
        return Err(IrError::usage(
            "missing_map",
            "`archsig tla ingest` requires `--map <PATH>`",
        ));
    };
    if raw.is_absolute() {
        cfs::reject_symlink_if_exists(raw).map_err(fs_err_to_ir)?;
        return Ok(raw.to_path_buf());
    }
    let cand = cwd.join(raw);
    if let Ok(meta) = std::fs::symlink_metadata(&cand)
        && meta.file_type().is_symlink()
    {
        return Err(IrError::symlink_rejected(&cand.display().to_string()));
    }
    reject_symlink_rel_components(cwd, raw)?;
    Ok(cand)
}

pub fn run_tla_ingest(
    req: &TlaIngestRequest,
    control: &Control,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let params = IngestExecParams {
        mapping_path: req.mapping_path.clone(),
        tlc_log_path: req.tlc_log_path.clone(),
        workspace_path: req.workspace_path.clone(),
        root_dir: req.root_dir.clone(),
        state_dir: req.state_dir.clone(),
        snapshot_id: req.snapshot_id.clone(),
        record_entity: req.record_entity.clone(),
        record_subject: req.record_subject.clone(),
        out_opts: req.out_opts,
        limits: req.limits.clone(),
        no_root: req.no_root,
        max_file_bytes: req.max_file_bytes,
    };
    run_tla_ingest_impl(
        &params,
        IngestMapSource::Explicit(&req.map_path),
        Some(req.source_freshness),
        control,
    )
}

/// CLI 向け単一ワークスペース読込版 `tla ingest` 入口（`archsig.workspace` 二重読込を回避）。
pub fn run_tla_ingest_cli(
    req: &TlaIngestCliRequest<'_>,
    control: &Control,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let standalone_resolved = if req.workspace_path.is_none() {
        Some(resolve_standalone_map_path(req.cwd, req.raw_map)?)
    } else {
        None
    };
    let params = IngestExecParams {
        mapping_path: req.mapping_path.clone(),
        tlc_log_path: req.tlc_log_path.clone(),
        workspace_path: req.workspace_path.clone(),
        root_dir: req.root_dir.clone(),
        state_dir: req.state_dir.clone(),
        snapshot_id: req.snapshot_id.clone(),
        record_entity: req.record_entity.clone(),
        record_subject: req.record_subject.clone(),
        out_opts: req.out_opts,
        limits: req.limits.clone(),
        no_root: req.no_root,
        max_file_bytes: req.max_file_bytes,
    };
    let map_source = match &standalone_resolved {
        Some(p) => IngestMapSource::ExplicitPathBuf(p),
        None => IngestMapSource::ResolveCli {
            cwd: req.cwd,
            raw_map: req.raw_map,
        },
    };
    run_tla_ingest_impl(&params, map_source, None, control)
}

enum IngestMapSource<'a> {
    Explicit(&'a Path),
    ExplicitPathBuf(&'a PathBuf),
    ResolveCli {
        cwd: &'a Path,
        raw_map: Option<&'a Path>,
    },
}

impl<'a> IngestMapSource<'a> {
    fn known_path(&self) -> Option<&Path> {
        match self {
            Self::Explicit(p) => Some(p),
            Self::ExplicitPathBuf(p) => Some(p.as_path()),
            Self::ResolveCli { raw_map, .. } => *raw_map,
        }
    }
}

struct IngestExecParams {
    mapping_path: PathBuf,
    tlc_log_path: PathBuf,
    workspace_path: Option<PathBuf>,
    root_dir: Option<PathBuf>,
    state_dir: Option<PathBuf>,
    snapshot_id: Option<String>,
    record_entity: Option<String>,
    record_subject: Option<String>,
    out_opts: TlaOutOptions,
    limits: BTreeMap<String, u64>,
    no_root: bool,
    max_file_bytes: u64,
}

fn run_tla_ingest_impl(
    req: &IngestExecParams,
    map_source: IngestMapSource<'_>,
    override_freshness: Option<SourceFreshness>,
    control: &Control,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let max_bytes = if req.max_file_bytes == 0 {
        DEFAULT_MAX_FILE_BYTES
    } else {
        req.max_file_bytes
    };
    let mapping_bytes = read_bounded_input(&req.mapping_path, max_bytes)?;
    let log_bytes = read_bounded_input(&req.tlc_log_path, max_bytes)?;
    let mut digest_parts = vec![sha256_digest(&mapping_bytes), sha256_digest(&log_bytes)];
    if let Some(p) = match map_source {
        IngestMapSource::Explicit(p) => Some(p),
        IngestMapSource::ExplicitPathBuf(p) => Some(p.as_path()),
        IngestMapSource::ResolveCli { .. } => None,
    } {
        let map_bytes = read_bounded_input(p, max_bytes)?;
        digest_parts.push(sha256_digest(&map_bytes));
    }
    let inputs_digest = sha256_digest(&digest_parts.join("|").into_bytes());
    let limits_digest = sha256_digest(b"tla-ingest");
    let early_snap = req.snapshot_id.as_deref().unwrap_or("");
    let early_map_ref = map_source
        .known_path()
        .unwrap_or_else(|| Path::new("archsig.workspace"));
    let early_canon = canonical_ingest_args(
        &req.mapping_path,
        &req.tlc_log_path,
        early_map_ref,
        early_snap,
        req.record_entity.as_deref(),
        req.record_subject.as_deref(),
    );
    let early_freshness = override_freshness.unwrap_or(SourceFreshness::Unchecked);
    let early_inputs = WireJson::obj([
        (
            "mapping",
            WireJson::Str(req.mapping_path.display().to_string()),
        ),
        (
            "tlc_log",
            WireJson::Str(req.tlc_log_path.display().to_string()),
        ),
        ("map", WireJson::Str(early_map_ref.display().to_string())),
    ]);
    if let Err(sig) = control.checkpoint(Checkpoint::Work) {
        return finalize_tla_interrupted(TlaInterruptedArgs {
            handle_command: "tla-ingest",
            display_command: "tla ingest",
            ir_digest: &inputs_digest,
            limits_digest: &limits_digest,
            canonical_args: &early_canon,
            state_dir: req.state_dir.as_deref(),
            no_fsync: req.out_opts.no_fsync,
            source_freshness: early_freshness,
            signal: sig,
            inputs_doc: early_inputs,
        });
    }

    let mapping = parse_mapping_bytes(&mapping_bytes)?;
    let log_text = std::str::from_utf8(&log_bytes).map_err(|e| {
        IrError::invalid(
            "invalid_tlc_log",
            format!("TLC log must be valid UTF-8: {e}"),
        )
    })?;
    let expected_invs: BTreeSet<String> = mapping.inv_to_law.keys().cloned().collect();
    let expected_props: BTreeSet<String> = mapping.prop_to_view.keys().cloned().collect();
    let parsed_log = parse_tlc_log_ext(
        log_text,
        &mapping.module,
        &mapping.correspondence_kind,
        &expected_invs,
        &expected_props,
    )
    .map_err(|msg| IrError::invalid("invalid_tlc_log", msg))?;

    if parsed_log.outcome == TlcOutcomeKind::BoundExceeded {
        let exceeded = detect_exceeded_variables(&mapping, &parsed_log.final_state);
        if mapping.bounded_variable_count == 0 || exceeded.is_empty() {
            return Err(IrError::invalid(
                "invalid_tlc_log",
                "TLC log reported `TypeOK` violation, but no declared bounded variable in tla-mapping.json exceeded its bound in the final trace state",
            ));
        }
    }

    let snap_id = req
        .snapshot_id
        .clone()
        .unwrap_or_else(|| format!("tla_{}", sanitize_id(&mapping.module)));
    validate_ingest_ids(&snap_id, req, &mapping, &parsed_log)?;

    let tx_opts = RecordTxOptions {
        root_override: req.root_dir.as_deref(),
        skip_lock: req.no_root,
        no_fsync: req.out_opts.no_fsync,
        max_file_bytes: Some(max_bytes),
        limits_override: Some(&req.limits),
        build_pre_bundle: true,
        sync_existing_anchors: false,
    };
    let mut tx = match (&req.workspace_path, &map_source) {
        (Some(ws_path), IngestMapSource::Explicit(p)) => RecordTransaction::open(
            RecordTarget::Workspace {
                workspace_path: ws_path,
                map_target: WorkspaceMapTarget::Exact(p),
            },
            tx_opts,
        )?,
        (Some(ws_path), IngestMapSource::ExplicitPathBuf(p)) => RecordTransaction::open(
            RecordTarget::Workspace {
                workspace_path: ws_path,
                map_target: WorkspaceMapTarget::Exact(p.as_path()),
            },
            tx_opts,
        )?,
        (Some(ws_path), IngestMapSource::ResolveCli { cwd, raw_map }) => RecordTransaction::open(
            RecordTarget::Workspace {
                workspace_path: ws_path,
                map_target: WorkspaceMapTarget::ResolveCli {
                    cwd,
                    raw_map: *raw_map,
                },
            },
            tx_opts,
        )?,
        (None, IngestMapSource::Explicit(p)) => RecordTransaction::open(
            RecordTarget::Standalone {
                map_path: p,
                lock_base: req.root_dir.as_deref(),
            },
            tx_opts,
        )?,
        (None, IngestMapSource::ExplicitPathBuf(p)) => RecordTransaction::open(
            RecordTarget::Standalone {
                map_path: p.as_path(),
                lock_base: req.root_dir.as_deref(),
            },
            tx_opts,
        )?,
        (None, IngestMapSource::ResolveCli { cwd, raw_map }) => {
            let p = resolve_standalone_map_path(cwd, *raw_map)?;
            RecordTransaction::open(
                RecordTarget::Standalone {
                    map_path: &p,
                    lock_base: req.root_dir.as_deref(),
                },
                tx_opts,
            )?
        }
    };

    let eff_map_path = tx.map_path().to_path_buf();
    let eff_root = tx.root_dir().map(Path::to_path_buf);
    let ws_dir = tx.ws_dir().map(Path::to_path_buf);

    let pre_bundle_cloned = tx.pre_bundle().cloned();
    verify_mapping_digests(
        &MappingDigestCheckCtx {
            mapping_path: &req.mapping_path,
            mapping_bytes: &mapping_bytes,
            mapping: &mapping,
            pre_bundle: pre_bundle_cloned.as_ref(),
            root_dir: eff_root.as_deref(),
            state_dir: req.state_dir.as_deref(),
            max_bytes,
        },
        tx.source_cache_mut(),
    )?;

    let pre_freshness = if let Some(ov) = override_freshness {
        ov
    } else if req.no_root {
        SourceFreshness::Unchecked
    } else if let (Some(rd), Some(pre)) = (eff_root.as_deref(), tx.pre_bundle().cloned()) {
        let rep = check_lock_with_root_opts(
            rd,
            &pre,
            LockCheckMode::FastFreshness,
            tx.source_cache_mut(),
        )?;
        if rep.has_drift_on_locked() {
            SourceFreshness::Stale
        } else if rep.is_all_fresh() {
            SourceFreshness::Fresh
        } else {
            SourceFreshness::Unchecked
        }
    } else {
        SourceFreshness::Unchecked
    };

    let (log_rel_path, log_base) = cfs::relative_slash_path_in_root_or_ws(
        &req.tlc_log_path,
        eff_root.as_deref(),
        ws_dir.as_deref(),
    )
    .map_err(fs_err_to_ir)?;
    let (map_rel_path, _) = cfs::relative_slash_path_in_root_or_ws(
        &req.mapping_path,
        eff_root.as_deref(),
        ws_dir.as_deref(),
    )
    .map_err(fs_err_to_ir)?;

    let id_tag = sanitize_id(&snap_id);
    let orig_verdict_id = format!("o_tlc_run_{id_tag}");
    let orig_trace_id = format!("o_tlc_trace_{id_tag}");
    for reserved_id in [&snap_id, &orig_verdict_id, &orig_trace_id] {
        if let Some(reason) = detect_conclusion_injection(reserved_id) {
            return Err(IrError::invalid(
                "conclusion_injection",
                format!("identifier `{reserved_id}` is forbidden: {reason}"),
            ));
        }
    }

    let effective_corr = match &parsed_log.outcome {
        TlcOutcomeKind::BoundedPass => "finite_model_bounded",
        TlcOutcomeKind::ExactFinitePass => "exact_finite_domain",
        TlcOutcomeKind::InvariantViolated(_) => "counterexample_refutation",
        TlcOutcomeKind::LivenessViolated(_) => "liveness_counterexample",
        TlcOutcomeKind::BoundExceeded => "bound_exceeded",
        TlcOutcomeKind::Deadlock => "deadlock_counterexample",
    };
    let origin_mode = if mapping.source_origin_mode == "specification" {
        OriginMode::Specification
    } else {
        OriginMode::Proposed
    };
    let attach_root_anchor = !req.no_root && eff_root.is_some() && log_base == PathOriginBase::Root;
    let note = if attach_root_anchor {
        format!(
            "correspondence={effective_corr}; verdict={}; bounded_vars={}; assumptions=[{}]; mapping={map_rel_path}",
            parsed_log.outcome.verdict_str(),
            mapping.bounded_variable_count,
            mapping.assumptions.join(", ")
        )
    } else {
        format!(
            "correspondence={effective_corr}; verdict={}; bounded_vars={}; assumptions=[{}]; mapping={map_rel_path}; tlc_log={log_rel_path}",
            parsed_log.outcome.verdict_str(),
            mapping.bounded_variable_count,
            mapping.assumptions.join(", ")
        )
    };

    let verdict_anc = attach_root_anchor
        .then(|| make_log_anchor(log_text, &log_rel_path, parsed_log.verdict_span));
    let trace_anc = attach_root_anchor
        .then(|| {
            parsed_log
                .final_state_span
                .or(parsed_log
                    .outcome
                    .has_trace_state()
                    .then_some(parsed_log.verdict_span))
                .map(|sp| make_log_anchor(log_text, &log_rel_path, sp))
        })
        .flatten();

    let (ce_subject_ids, rec_subject_id) = {
        let pre_owned = tx.pre_bundle().cloned();
        append_ingest_snapshot(
            tx.target_map_mut(),
            AppendSnapshotCtx {
                mapping: &mapping,
                parsed_log: &parsed_log,
                snap_id: &snap_id,
                orig_verdict_id: &orig_verdict_id,
                orig_trace_id: &orig_trace_id,
                mode: origin_mode,
                note: &note,
                verdict_anc: verdict_anc.clone(),
                trace_anc: trace_anc.clone(),
                record_entity: req.record_entity.as_deref(),
                record_subject: req.record_subject.as_deref(),
                pre_bundle: pre_owned.as_ref(),
            },
        )?
    };

    let mut new_anchors = Vec::new();
    if let Some(a) = verdict_anc {
        new_anchors.push(a);
    }
    if parsed_log.outcome.has_trace_state()
        && let Some(a) = trace_anc
    {
        new_anchors.push(a);
    }

    let mut prepared = tx.prepare(&new_anchors)?;
    // `.archmap` / `archsig.lock` をディスクへ反映する前に IR lowering を完了させて fail-closed を保つ。
    let post_ingest_ir = if let Some(post_bundle) = prepared.bundle().cloned() {
        let root_opt = prepared.root_dir().map(Path::to_path_buf);
        Some(archsig_ir::lower_bundle_with_control(
            &post_bundle,
            root_opt.as_deref(),
            prepared.source_cache_mut(),
            control,
        )?)
    } else {
        None
    };

    let canonical_args = canonical_ingest_args(
        &req.mapping_path,
        &req.tlc_log_path,
        &eff_map_path,
        &snap_id,
        req.record_entity.as_deref(),
        req.record_subject.as_deref(),
    );

    if let Err(sig) = control.checkpoint(Checkpoint::Work) {
        return finalize_tla_interrupted(TlaInterruptedArgs {
            handle_command: "tla-ingest",
            display_command: "tla ingest",
            ir_digest: &inputs_digest,
            limits_digest: &limits_digest,
            canonical_args: &canonical_args,
            state_dir: req.state_dir.as_deref(),
            no_fsync: req.out_opts.no_fsync,
            source_freshness: pre_freshness,
            signal: sig,
            inputs_doc: early_inputs,
        });
    }

    let committed = prepared.commit()?;

    build_ingest_outcome(IngestOutcomeInput {
        req,
        canonical_args: &canonical_args,
        source_freshness: pre_freshness,
        mapping: &mapping,
        parsed_log: &parsed_log,
        log_text,
        log_rel_path: &log_rel_path,
        effective_corr,
        origin_mode,
        snap_id: &snap_id,
        orig_verdict_id: &orig_verdict_id,
        orig_trace_id: &orig_trace_id,
        ce_subject_ids,
        rec_subject_id,
        post_ingest_ir: post_ingest_ir.as_ref(),
        drift_warnings: &committed.warnings,
        inputs_digest: &inputs_digest,
        limits_digest: &limits_digest,
    })
}

fn validate_ingest_ids(
    snap_id: &str,
    req: &IngestExecParams,
    mapping: &ParsedMapping,
    parsed_log: &ParsedTlcLog,
) -> IrResult<()> {
    if !is_valid_lower_ident(snap_id) {
        return Err(IrError::invalid(
            "invalid_snapshot_id",
            format!(
                "invalid snapshot id `{snap_id}`: must match non-keyword LowerIdent [a-z][A-Za-z0-9_]*"
            ),
        ));
    }
    if req.record_entity.is_none() && req.record_subject.is_some() {
        return Err(IrError::usage(
            "missing_record_entity",
            "`--record-subject` requires `--record-entity <TypeRef>`",
        ));
    }
    if let Some(ent) = &req.record_entity
        && !is_valid_type_ref(ent)
    {
        return Err(IrError::invalid(
            "invalid_record_entity",
            format!("invalid --record-entity TypeRef `{ent}`"),
        ));
    }
    let rec_sub_opt = req.record_entity.as_ref().map(|_| {
        req.record_subject
            .clone()
            .unwrap_or_else(|| format!("rec_{}", sanitize_id(snap_id)))
    });
    if let Some(rs) = &rec_sub_opt {
        if !is_valid_lower_ident(rs) {
            return Err(IrError::invalid(
                "invalid_record_subject",
                format!("invalid --record-subject LowerIdent `{rs}`"),
            ));
        }
        if let Some(reason) = detect_conclusion_injection(rs) {
            return Err(IrError::invalid(
                "conclusion_injection",
                format!("record subject `{rs}` rejected: {reason}"),
            ));
        }
    }
    for sm in &mapping.subjects {
        if let Some(reason) = detect_conclusion_injection(&sm.subject) {
            return Err(IrError::invalid(
                "conclusion_injection",
                format!("mapping subject `{}` rejected: {reason}", sm.subject),
            ));
        }
        if parsed_log.outcome.has_trace_state() {
            let ce_sub = format!("{}_ce", sm.subject);
            if !is_valid_lower_ident(&ce_sub) {
                return Err(IrError::invalid(
                    "invalid_trace_subject",
                    format!("derived trace subject `{ce_sub}` is not a valid ArchMap LowerIdent"),
                ));
            }
            if let Some(reason) = detect_conclusion_injection(&ce_sub) {
                return Err(IrError::invalid(
                    "conclusion_injection",
                    format!("derived trace subject `{ce_sub}` rejected: {reason}"),
                ));
            }
            if rec_sub_opt.as_deref() == Some(ce_sub.as_str()) {
                return Err(IrError::invalid(
                    "duplicate_subject_id",
                    format!("--record-subject `{ce_sub}` collides with trace subject id"),
                ));
            }
        }
    }
    Ok(())
}

fn make_log_anchor(log_text: &str, log_rel_path: &str, span: (usize, usize)) -> SourceAnchor {
    let (l1, l2) = byte_span_to_line_range(log_text, span.0, span.1).unwrap_or((1, 1));
    SourceAnchor {
        raw: format!("{log_rel_path}:{l1}-{l2}"),
        path: log_rel_path.to_owned(),
        line_start: Some(l1),
        line_end: Some(l2),
        span: Span::new(0, 0, 0),
    }
}

struct ExceededVarInfo {
    subject: String,
    archsig_field: String,
    short_field: String,
    tla_var: String,
    observed_value: i128,
    declared: IntBound,
    suggested: IntBound,
}

fn detect_exceeded_variables(
    mapping: &ParsedMapping,
    final_state: &BTreeMap<String, String>,
) -> Vec<ExceededVarInfo> {
    let mut out = Vec::new();
    for mv in &mapping.variables {
        let Some(bound) = mv.bound else {
            continue;
        };
        let Some(raw) = final_state.get(&mv.tla_var) else {
            continue;
        };
        let int_str = if mv.ty == "Option<Z>" {
            match parse_tla_option_record(raw) {
                Ok(Some(s)) => s,
                _ => continue,
            }
        } else {
            raw.trim().to_owned()
        };
        let norm = int_str
            .strip_prefix('(')
            .and_then(|s| s.strip_suffix(')'))
            .map(str::trim)
            .unwrap_or(int_str.as_str());
        let Ok(obs) = norm.parse::<i128>() else {
            continue;
        };
        let min128 = i128::from(bound.min);
        let max128 = i128::from(bound.max);
        if obs < min128 || obs > max128 {
            let span = (max128 - min128).max(1);
            let margin = (span / 2).max(5);
            let new_min = if obs < min128 {
                obs.saturating_sub(margin)
                    .clamp(i128::from(i64::MIN), i128::from(i64::MAX)) as i64
            } else {
                bound.min
            };
            let new_max = if obs > max128 {
                obs.saturating_add(margin)
                    .clamp(i128::from(i64::MIN), i128::from(i64::MAX)) as i64
            } else {
                bound.max
            };
            out.push(ExceededVarInfo {
                subject: mv.subject.clone(),
                archsig_field: mv.archsig_field.clone(),
                short_field: mv.short_field.clone(),
                tla_var: mv.tla_var.clone(),
                observed_value: obs,
                declared: bound,
                suggested: IntBound {
                    min: new_min,
                    max: new_max,
                },
            });
        }
    }
    out
}

fn build_widened_export_command(mapping: &ParsedMapping, exceeded: &[ExceededVarInfo]) -> String {
    let is_minimal_realization = mapping
        .assumptions
        .iter()
        .any(|a| a.starts_with("minimal_realization_handle:"));
    let is_synthetic_law_module = mapping
        .assumptions
        .iter()
        .any(|a| a == "realization_law_module:synthetic");
    let mut cmd = if let Some(h) = &mapping.source_handle {
        if is_minimal_realization && is_synthetic_law_module {
            format!("archsig tla export --on {h}")
        } else {
            format!(
                "archsig tla export --law-module {} --on {h}",
                mapping.law_module
            )
        }
    } else {
        format!(
            "archsig tla export --law-module {} --snapshot {}",
            mapping.law_module, mapping.snapshot
        )
    };
    let multi_sub = mapping.subjects.len() > 1;
    if is_minimal_realization {
        cmd.push_str(&format!(" --subject {}", mapping.entity));
    } else if multi_sub {
        for sm in &mapping.subjects {
            cmd.push_str(&format!(" --subject {}", sm.subject));
        }
    } else {
        cmd.push_str(&format!(" --subject {}", mapping.subject));
    }
    let exceeded_by_tla: BTreeMap<&str, IntBound> = exceeded
        .iter()
        .map(|e| (e.tla_var.as_str(), e.suggested))
        .collect();
    for mv in &mapping.variables {
        let Some(orig_b) = mv.bound else {
            continue;
        };
        let eff = exceeded_by_tla
            .get(mv.tla_var.as_str())
            .copied()
            .unwrap_or(orig_b);
        let key = if multi_sub && !is_minimal_realization {
            format!("{}.{}", mv.subject, mv.short_field)
        } else {
            mv.short_field.clone()
        };
        cmd.push_str(&format!(" --bound {key}={}..{}", eff.min, eff.max));
    }
    for (k, pb) in &mapping.param_bounds {
        cmd.push_str(&format!(" --param {k}={}..{}", pb.min, pb.max));
    }
    for op in &mapping.selected_ops {
        cmd.push_str(&format!(" --op {op}"));
    }
    for sc in &mapping.state_constraints {
        cmd.push_str(&format!(" --state-constraint {sc}"));
    }
    for view in mapping.prop_to_view.values() {
        cmd.push_str(&format!(" --eventually {view}"));
    }
    if let Some(fair) = mapping.fairness {
        cmd.push_str(&format!(" --fairness {}", fair.as_str()));
    }
    if !mapping.check_deadlock {
        cmd.push_str(" --no-check-deadlock");
    }
    cmd.push_str(" --out .archsig/tla/run_widened --create-parents --overwrite");
    cmd
}

fn suggest_solve_change_cmd(
    post_ingest_ir: Option<&UnifiedIr>,
    law_module: &str,
    snap_id: &str,
) -> Option<String> {
    let ir = post_ingest_ir?;
    let mut matching: Vec<&str> = ir
        .change_model
        .changes
        .values()
        .filter(|c| c.module == law_module)
        .map(|c| c.name.as_str())
        .collect();
    matching.sort();
    matching.dedup();
    matching
        .first()
        .map(|name| format!("archsig solve --snapshot {snap_id} --change {name}"))
}

struct IngestOutcomeInput<'a> {
    req: &'a IngestExecParams,
    canonical_args: &'a str,
    source_freshness: SourceFreshness,
    mapping: &'a ParsedMapping,
    parsed_log: &'a ParsedTlcLog,
    log_text: &'a str,
    log_rel_path: &'a str,
    effective_corr: &'a str,
    origin_mode: OriginMode,
    snap_id: &'a str,
    orig_verdict_id: &'a str,
    orig_trace_id: &'a str,
    ce_subject_ids: Vec<String>,
    rec_subject_id: Option<String>,
    post_ingest_ir: Option<&'a UnifiedIr>,
    drift_warnings: &'a [RecordWarning],
    inputs_digest: &'a str,
    limits_digest: &'a str,
}

fn build_ingest_outcome(
    input: IngestOutcomeInput<'_>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let IngestOutcomeInput {
        req,
        canonical_args,
        source_freshness,
        mapping,
        parsed_log,
        log_text,
        log_rel_path,
        effective_corr,
        origin_mode,
        snap_id,
        orig_verdict_id,
        orig_trace_id,
        ce_subject_ids,
        rec_subject_id,
        post_ingest_ir,
        drift_warnings,
        inputs_digest,
        limits_digest,
    } = input;

    let effective_ir_digest = post_ingest_ir
        .map(|ir| ir.ir_digest.as_str())
        .unwrap_or(inputs_digest);
    let effective_limits_digest = post_ingest_ir
        .map(|ir| sha256_digest(ir.limits.to_json().canonical().as_bytes()))
        .unwrap_or_else(|| limits_digest.to_owned());
    let ingest_handle = compute_handle_id(
        "tla-ingest",
        effective_ir_digest,
        canonical_args,
        &effective_limits_digest,
    );

    let cert_build = build_ingest_certificate_and_exceeded(
        mapping,
        parsed_log,
        effective_corr,
        origin_mode,
        snap_id,
        &ce_subject_ids,
        rec_subject_id.as_deref(),
    );
    let ce_locations = build_ingest_ce_locations(
        log_text,
        log_rel_path,
        parsed_log,
        orig_verdict_id,
        orig_trace_id,
        origin_mode,
    );
    let detail_wire = WireJson::Obj(cert_build.cert.into());
    let solve_cmd_opt = suggest_solve_change_cmd(post_ingest_ir, &mapping.law_module, snap_id);
    let mut classified = classify_ingest_outcome(IngestClassifyCtx {
        mapping,
        parsed_log,
        snap_id,
        ingest_handle: &ingest_handle,
        violated_law: cert_build.violated_law.as_deref(),
        violated_view: cert_build.violated_view.as_deref(),
        exceeded_vars: &cert_build.exceeded_vars,
        detail_wire: &detail_wire,
        ce_locations,
        solve_cmd_opt: solve_cmd_opt.as_deref(),
    });

    for (i, w) in drift_warnings.iter().enumerate() {
        classified.findings.push(Finding {
            id: format!("tla.lock_drift.{i}"),
            kind: FindingKind::Violation,
            severity: Severity::Warning,
            code: archsig_ir::FindingCode::Domain(
                archsig_ir::DomainFindingCode::ExistingAnchorDriftPreserved,
            ),
            title: w.message.clone(),
            detail: archsig_ir::finding_detail::anchor_drift_detail(&w.path, &w.range_label, None),
            locations: Vec::new(),
        });
    }
    if !drift_warnings.is_empty() {
        classified.next_actions.push(NextAction::RunCommand {
            command: "archsig lock --relocate".to_owned(),
            reason:
                "existing locked anchors drifted and were preserved; inspect before updating lock"
                    .to_owned(),
        });
    }
    let effective_freshness =
        if !drift_warnings.is_empty() && source_freshness == SourceFreshness::Fresh {
            SourceFreshness::Stale
        } else {
            source_freshness
        };

    let mut certs = BTreeMap::new();
    certs.insert("tla_ingest".to_owned(), detail_wire);
    finalize_tla_outcome(TlaOutcomeArgs {
        handle_command: "tla-ingest",
        display_command: "tla ingest",
        ir_digest: effective_ir_digest,
        limits_digest: &effective_limits_digest,
        canonical_args,
        state_dir: req.state_dir.as_deref(),
        no_fsync: req.out_opts.no_fsync,
        source_freshness: effective_freshness,
        verdict: classified.verdict,
        interrupt_kind: None,
        summary: classified.summary,
        findings: classified.findings,
        candidates: Vec::new(),
        missing_slots: Vec::new(),
        next_actions: classified.next_actions,
        scope_kind: classified.scope_kind,
        applicability_satisfied: classified.applicability_satisfied,
        bounded: classified.bounded,
        reevaluation_verified: true,
        caveat: classified.caveat,
        applicability_checks: vec![ApplicabilityCheck {
            name: "tlc_log_strict_parse".to_owned(),
            passed: true,
            detail: format!("correspondence_kind={effective_corr}"),
        }],
        certificates: certs,
        reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
        ir: post_ingest_ir,
        inputs_doc: WireJson::obj([
            (
                "mapping",
                WireJson::Str(req.mapping_path.display().to_string()),
            ),
            (
                "tlc_log",
                WireJson::Str(req.tlc_log_path.display().to_string()),
            ),
            ("snapshot", WireJson::Str(snap_id.to_owned())),
        ]),
    })
}

struct IngestCertBuild {
    cert: BTreeMap<String, WireJson>,
    violated_law: Option<String>,
    violated_view: Option<String>,
    exceeded_vars: Vec<ExceededVarInfo>,
}

fn build_ingest_certificate_and_exceeded(
    mapping: &ParsedMapping,
    parsed_log: &ParsedTlcLog,
    effective_corr: &str,
    origin_mode: OriginMode,
    snap_id: &str,
    ce_subject_ids: &[String],
    rec_subject_id: Option<&str>,
) -> IngestCertBuild {
    let violated_law = match &parsed_log.outcome {
        TlcOutcomeKind::InvariantViolated(inv) => mapping.inv_to_law.get(inv).cloned(),
        _ => None,
    };
    let violated_view = match &parsed_log.outcome {
        TlcOutcomeKind::LivenessViolated(Some(prop)) => mapping.prop_to_view.get(prop).cloned(),
        _ => None,
    };

    let mut cert = BTreeMap::from([
        ("module".to_owned(), WireJson::Str(mapping.module.clone())),
        (
            "law_module".to_owned(),
            WireJson::Str(mapping.law_module.clone()),
        ),
        (
            "correspondence_kind".to_owned(),
            WireJson::Str(effective_corr.to_owned()),
        ),
        (
            "tlc_verdict".to_owned(),
            WireJson::Str(parsed_log.outcome.verdict_str().to_owned()),
        ),
        (
            "ingested_origin_mode".to_owned(),
            WireJson::Str(origin_mode.as_str().to_owned()),
        ),
        (
            "bounded_variable_count".to_owned(),
            WireJson::Nat(mapping.bounded_variable_count),
        ),
        (
            "states_generated".to_owned(),
            WireJson::Nat(parsed_log.states_generated),
        ),
        (
            "distinct_states".to_owned(),
            WireJson::Nat(parsed_log.distinct_states),
        ),
        ("depth".to_owned(), WireJson::Nat(parsed_log.depth)),
        (
            "counterexample_length".to_owned(),
            WireJson::Nat(parsed_log.counterexample_length),
        ),
        ("deadlock".to_owned(), WireJson::Bool(parsed_log.deadlock)),
        (
            "type_ok_violated".to_owned(),
            WireJson::Bool(parsed_log.type_ok_violated),
        ),
        (
            "liveness_violated".to_owned(),
            WireJson::Bool(parsed_log.liveness_violated),
        ),
        ("snapshot_id".to_owned(), WireJson::Str(snap_id.to_owned())),
    ]);
    if let Some(inv) = &parsed_log.violated_invariant {
        cert.insert("violated_invariant".to_owned(), WireJson::Str(inv.clone()));
    }
    if let Some(law) = &violated_law {
        cert.insert("violated_law".to_owned(), WireJson::Str(law.clone()));
    }
    if let Some(prop) = &parsed_log.violated_property {
        cert.insert("violated_property".to_owned(), WireJson::Str(prop.clone()));
    }
    if let Some(view) = &violated_view {
        cert.insert("violated_view".to_owned(), WireJson::Str(view.clone()));
    }
    if let Some(loop_st) = parsed_log.lasso_loop_start {
        cert.insert("lasso_loop_start".to_owned(), WireJson::Nat(loop_st));
    }
    if let Some(raw_back_act) = &parsed_log.lasso_back_action {
        let first_tok = raw_back_act
            .split_whitespace()
            .next()
            .unwrap_or(raw_back_act);
        cert.insert(
            "lasso_back_action".to_owned(),
            WireJson::Str(first_tok.to_owned()),
        );
        if let Some(op_q) = mapping.action_to_op.get(first_tok) {
            cert.insert(
                "archsig_lasso_back_operation".to_owned(),
                WireJson::Str(op_q.clone()),
            );
        }
    }
    if parsed_log.lasso_stuttering {
        cert.insert("lasso_stuttering".to_owned(), WireJson::Bool(true));
    }
    if let Some(first_ce) = ce_subject_ids.first() {
        cert.insert(
            "counterexample_subject".to_owned(),
            WireJson::Str(first_ce.clone()),
        );
    }
    if ce_subject_ids.len() > 1 {
        cert.insert(
            "counterexample_subjects".to_owned(),
            WireJson::Arr(ce_subject_ids.iter().cloned().map(WireJson::Str).collect()),
        );
    }
    if let Some(rec) = rec_subject_id {
        cert.insert("record_subject".to_owned(), WireJson::Str(rec.to_owned()));
    }

    // F4: 全ステップ trace_steps[] にアクション対応と前後状態差分 diff を付与
    if !parsed_log.trace_steps.is_empty() {
        let tla_to_slot: BTreeMap<&str, String> = mapping
            .variables
            .iter()
            .map(|v| {
                (
                    v.tla_var.as_str(),
                    format!("{}.{}", v.subject, v.short_field),
                )
            })
            .collect();
        let mut prev_state: Option<BTreeMap<String, String>> = None;
        let mut steps_wire = Vec::with_capacity(parsed_log.trace_steps.len());
        for st in &parsed_log.trace_steps {
            let mut cur_plain = BTreeMap::new();
            let mut state_map = BTreeMap::new();
            for (k, v) in &st.vars {
                let key = tla_to_slot
                    .get(k.as_str())
                    .cloned()
                    .unwrap_or_else(|| k.clone());
                cur_plain.insert(key.clone(), v.clone());
                state_map.insert(key, WireJson::Str(v.clone()));
            }
            let mut diff_map = BTreeMap::new();
            if let Some(prev) = &prev_state {
                for (slot, cur_val) in &cur_plain {
                    if let Some(old_val) = prev.get(slot)
                        && old_val != cur_val
                    {
                        diff_map.insert(
                            slot.clone(),
                            WireJson::obj([
                                ("from", WireJson::Str(old_val.clone())),
                                ("to", WireJson::Str(cur_val.clone())),
                            ]),
                        );
                    }
                }
            }
            let first_tok = st.action.split_whitespace().next().unwrap_or("");
            let mapped_op = mapping.action_to_op.get(first_tok).cloned();
            let mut step_obj = BTreeMap::from([
                ("step".to_owned(), WireJson::Nat(st.step)),
                ("action".to_owned(), WireJson::Str(st.action.clone())),
                ("state".to_owned(), WireJson::Obj(state_map.into())),
                ("diff".to_owned(), WireJson::Obj(diff_map.into())),
            ]);
            if let Some(op_q) = mapped_op {
                step_obj.insert("archsig_operation".to_owned(), WireJson::Str(op_q));
            }
            steps_wire.push(WireJson::Obj(step_obj.into()));
            prev_state = Some(cur_plain);
        }
        cert.insert("trace_steps".to_owned(), WireJson::Arr(steps_wire));
    }

    // F5: BoundExceeded 時に超過変数を特定し finding.detail / certificates へ記録
    let exceeded_vars = if parsed_log.outcome == TlcOutcomeKind::BoundExceeded {
        let evs = detect_exceeded_variables(mapping, &parsed_log.final_state);
        let evs_wire: Vec<WireJson> = evs
            .iter()
            .map(|e| {
                WireJson::obj([
                    ("subject", WireJson::Str(e.subject.clone())),
                    ("archsig_field", WireJson::Str(e.archsig_field.clone())),
                    ("short_field", WireJson::Str(e.short_field.clone())),
                    ("tla_var", WireJson::Str(e.tla_var.clone())),
                    (
                        "observed_value",
                        WireJson::Str(e.observed_value.to_string()),
                    ),
                    ("declared_min", WireJson::Str(e.declared.min.to_string())),
                    ("declared_max", WireJson::Str(e.declared.max.to_string())),
                    ("suggested_min", WireJson::Str(e.suggested.min.to_string())),
                    ("suggested_max", WireJson::Str(e.suggested.max.to_string())),
                ])
            })
            .collect();
        cert.insert("exceeded_variables".to_owned(), WireJson::Arr(evs_wire));
        evs
    } else {
        Vec::new()
    };

    IngestCertBuild {
        cert,
        violated_law,
        violated_view,
        exceeded_vars,
    }
}

fn build_ingest_ce_locations(
    log_text: &str,
    log_rel_path: &str,
    parsed_log: &ParsedTlcLog,
    orig_verdict_id: &str,
    orig_trace_id: &str,
    origin_mode: OriginMode,
) -> Vec<SourceLocation> {
    let (vl1, vl2) = byte_span_to_line_range(
        log_text,
        parsed_log.verdict_span.0,
        parsed_log.verdict_span.1,
    )
    .unwrap_or((1, 1));
    let verdict_loc = SourceLocation {
        path: log_rel_path.to_owned(),
        line_start: vl1,
        line_end: vl2,
        origin_id: orig_verdict_id.to_owned(),
        origin_mode,
        origin_kind: OriginKind::RuntimeObservation,
    };
    let trace_loc = parsed_log.final_state_span.map(|sp| {
        let (tl1, tl2) = byte_span_to_line_range(log_text, sp.0, sp.1).unwrap_or((1, 1));
        SourceLocation {
            path: log_rel_path.to_owned(),
            line_start: tl1,
            line_end: tl2,
            origin_id: orig_trace_id.to_owned(),
            origin_mode,
            origin_kind: OriginKind::RuntimeObservation,
        }
    });
    let mut ce_locations = vec![verdict_loc];
    if let Some(tl) = trace_loc {
        ce_locations.push(tl);
    }
    ce_locations
}

struct IngestClassifyCtx<'a> {
    mapping: &'a ParsedMapping,
    parsed_log: &'a ParsedTlcLog,
    snap_id: &'a str,
    ingest_handle: &'a str,
    violated_law: Option<&'a str>,
    violated_view: Option<&'a str>,
    exceeded_vars: &'a [ExceededVarInfo],
    detail_wire: &'a WireJson,
    ce_locations: Vec<SourceLocation>,
    solve_cmd_opt: Option<&'a str>,
}

struct ClassifiedIngestOutcome {
    verdict: Verdict,
    scope_kind: ProofScopeKind,
    applicability_satisfied: bool,
    bounded: bool,
    summary: String,
    caveat: String,
    findings: Vec<Finding>,
    next_actions: Vec<NextAction>,
}

fn classify_ingest_outcome(ctx: IngestClassifyCtx<'_>) -> ClassifiedIngestOutcome {
    let IngestClassifyCtx {
        mapping,
        parsed_log,
        snap_id,
        ingest_handle,
        violated_law,
        violated_view,
        exceeded_vars,
        detail_wire,
        ce_locations,
        solve_cmd_opt,
    } = ctx;
    let mut findings = Vec::new();
    let mut next_actions = Vec::new();

    let (verdict, scope_kind, applicability_satisfied, bounded, summary, caveat) = match &parsed_log
        .outcome
    {
        TlcOutcomeKind::ExactFinitePass => (
            Verdict::Established,
            ProofScopeKind::ExactAlgebraicModel,
            true,
            false,
            format!(
                "TLC exact finite-domain pass for `{}` -> snapshot `{snap_id}`",
                mapping.module
            ),
            "all state variables and parameters are exact finite domain (bounded_variable_count=0)"
                .to_owned(),
        ),
        TlcOutcomeKind::BoundedPass => {
            next_actions.push(NextAction::AskHuman {
                    gate: HumanGate::ReviewConstraintsOrScope,
                    options: vec![
                        "widen_tla_bounds".to_owned(),
                        "add_unbounded_law_proof".to_owned(),
                    ],
                    reason: "bounded TLC pass verified only declared bounds; widen bounds or add unbounded Law proof for general claims".to_owned(),
                });
            (
                Verdict::Established,
                ProofScopeKind::BoundedModelCheck,
                true,
                true,
                format!(
                    "TLC bounded pass (bounded_vars={}) for `{}` -> snapshot `{snap_id}`",
                    mapping.bounded_variable_count, mapping.module
                ),
                format!(
                    "finite bounded model check only (bounded_variable_count={}); not an unconditional universal proof",
                    mapping.bounded_variable_count
                ),
            )
        }
        TlcOutcomeKind::InvariantViolated(inv) => {
            let law_label = violated_law.unwrap_or(inv.as_str());
            findings.push(Finding {
                id: "tla.invariant_violated".to_owned(),
                kind: FindingKind::Counterexample,
                severity: Severity::Blocking,
                code: archsig_ir::FindingCode::Domain(
                    archsig_ir::DomainFindingCode::TlaInvariantViolated,
                ),
                title: format!("TLC counterexample violated `{law_label}` ({inv})"),
                detail: detail_wire.clone(),
                locations: ce_locations.clone(),
            });
            next_actions.push(NextAction::RunCommand {
                command: format!("archsig verify --snapshot {snap_id}"),
                reason: "independently verify original Law against ingested counterexample primitive values".to_owned(),
            });
            next_actions.push(NextAction::RunCommand {
                command: format!("archsig plan-obs --test-cases --from-tla {ingest_handle}"),
                reason: "generate regression test specification from TLC counterexample trace"
                    .to_owned(),
            });
            if let Some(scmd) = solve_cmd_opt {
                next_actions.push(NextAction::RunCommand {
                    command: scmd.to_owned(),
                    reason: "explore repair candidates against the counterexample snapshot"
                        .to_owned(),
                });
            }
            (
                Verdict::Refuted,
                ProofScopeKind::BoundedModelCheck,
                true,
                mapping.bounded_variable_count > 0,
                format!("TLC found counterexample violating `{law_label}` -> snapshot `{snap_id}`"),
                "finite trace counterexample ingested under runtime_observation without conclusion injection".to_owned(),
            )
        }
        TlcOutcomeKind::Deadlock => {
            findings.push(Finding {
                id: "tla.deadlock".to_owned(),
                kind: FindingKind::Counterexample,
                severity: Severity::Blocking,
                code: archsig_ir::FindingCode::Domain(
                    archsig_ir::DomainFindingCode::TlaDeadlockReached,
                ),
                title: "TLC reached deadlock state with no enabled operation".to_owned(),
                detail: detail_wire.clone(),
                locations: ce_locations.clone(),
            });
            next_actions.push(NextAction::RunCommand {
                command: format!("archsig plan-obs --test-cases --from-tla {ingest_handle}"),
                reason: "generate deadlock reproduction test specification from TLC trace"
                    .to_owned(),
            });
            next_actions.push(NextAction::RunCommand {
                command: format!("archsig verify --snapshot {snap_id}"),
                reason: "inspect deadlock final state against original Law invariants".to_owned(),
            });
            if let Some(scmd) = solve_cmd_opt {
                next_actions.push(NextAction::RunCommand {
                    command: scmd.to_owned(),
                    reason: "explore state/guard repair options for deadlock state".to_owned(),
                });
            }
            (
                Verdict::Refuted,
                ProofScopeKind::BoundedModelCheck,
                true,
                mapping.bounded_variable_count > 0,
                format!("TLC reached deadlock state -> snapshot `{snap_id}`"),
                "deadlock trace final state ingested for transition guard diagnosis".to_owned(),
            )
        }
        TlcOutcomeKind::LivenessViolated(prop_opt) => {
            let prop_label = violated_view
                .or(prop_opt.as_deref())
                .unwrap_or("temporal_property");
            let lasso_suffix = match (parsed_log.lasso_loop_start, parsed_log.lasso_stuttering) {
                (Some(ls), true) => format!(" (stuttering at State {ls})"),
                (Some(ls), false) => format!(" (lasso loop back to State {ls})"),
                (None, true) => " (stuttering)".to_owned(),
                (None, false) => String::new(),
            };
            findings.push(Finding {
                id: "tla.liveness_violated".to_owned(),
                kind: FindingKind::Counterexample,
                severity: Severity::Blocking,
                code: archsig_ir::FindingCode::Domain(
                    archsig_ir::DomainFindingCode::TlaLivenessViolated,
                ),
                title: format!("TLC liveness counterexample violated `{prop_label}`{lasso_suffix}"),
                detail: detail_wire.clone(),
                locations: ce_locations.clone(),
            });
            next_actions.push(NextAction::RunCommand {
                command: format!("archsig plan-obs --test-cases --from-tla {ingest_handle}"),
                reason: "generate liveness regression test specification from TLC lasso trace"
                    .to_owned(),
            });
            next_actions.push(NextAction::RunCommand {
                command: format!("archsig verify --snapshot {snap_id}"),
                reason: "inspect lasso trace state against original Law invariants".to_owned(),
            });
            if let Some(scmd) = solve_cmd_opt {
                next_actions.push(NextAction::RunCommand {
                    command: scmd.to_owned(),
                    reason: "explore repair options for liveness obstruction".to_owned(),
                });
            }
            (
                Verdict::Refuted,
                ProofScopeKind::BoundedModelCheck,
                true,
                mapping.bounded_variable_count > 0,
                format!(
                    "TLC found liveness counterexample violating `{prop_label}`{lasso_suffix} -> snapshot `{snap_id}`"
                ),
                "temporal/liveness lasso counterexample ingested distinct from safety invariant violation".to_owned(),
            )
        }
        TlcOutcomeKind::BoundExceeded => {
            findings.push(Finding {
                id: "tla.bound_exceeded".to_owned(),
                kind: FindingKind::UndeterminedReason,
                severity: Severity::Warning,
                code: archsig_ir::FindingCode::Domain(
                    archsig_ir::DomainFindingCode::TlaBoundExceeded,
                ),
                title: "TLC violated TypeOK declared finite bound (not a Law refutation)"
                    .to_owned(),
                detail: detail_wire.clone(),
                locations: ce_locations,
            });
            next_actions.push(NextAction::RunTla {
                command: build_widened_export_command(mapping, exceeded_vars),
                reason: "widen exceeded `--bound` range(s) while preserving existing flags and rerun TLC".to_owned(),
            });
            (
                Verdict::Undetermined,
                ProofScopeKind::BoundedModelCheck,
                false,
                true,
                format!("TLC exceeded TypeOK bound -> snapshot `{snap_id}` (not a Law refutation)"),
                "TypeOK bound exceeded separates finite bound overflow from design invariant refutation".to_owned(),
            )
        }
    };

    ClassifiedIngestOutcome {
        verdict,
        scope_kind,
        applicability_satisfied,
        bounded,
        summary,
        caveat,
        findings,
        next_actions,
    }
}

struct MappingDigestCheckCtx<'a> {
    mapping_path: &'a Path,
    mapping_bytes: &'a [u8],
    mapping: &'a ParsedMapping,
    pre_bundle: Option<&'a archsig_lang::check::CheckedBundle>,
    root_dir: Option<&'a Path>,
    state_dir: Option<&'a Path>,
    max_bytes: u64,
}

fn verify_mapping_digests(
    ctx: &MappingDigestCheckCtx<'_>,
    source_cache: &mut archsig_lang::source_cache::SourceFileCache,
) -> IrResult<()> {
    let MappingDigestCheckCtx {
        mapping_path,
        mapping_bytes,
        mapping,
        pre_bundle,
        root_dir,
        state_dir,
        max_bytes,
    } = *ctx;
    // 1. 同ディレクトリの `<module>.tla` / `<module>.cfg` の存在とバイトダイジェスト・メタデータ整合を必須照合（不在は fail-closed）
    let dir = mapping_path.parent().ok_or_else(|| {
        IrError::invalid(
            "mapping_digest_mismatch",
            format!(
                "cannot resolve parent directory of tla-mapping `{}` to verify .tla/.cfg digests",
                mapping_path.display()
            ),
        )
    })?;
    let tla_path = dir.join(format!("{}.tla", mapping.module));
    if std::fs::symlink_metadata(&tla_path).is_err() {
        return Err(IrError::invalid(
            "mapping_digest_mismatch",
            format!(
                "required TLA+ module file `{}` is missing alongside tla-mapping (cannot verify `digests.tla_bytes_digest`)",
                tla_path.display()
            ),
        ));
    }
    let tla_bytes = read_bounded_input(&tla_path, max_bytes)?;
    let actual_tla = sha256_digest(&tla_bytes);
    if actual_tla != mapping.digests.tla_bytes_digest {
        return Err(IrError::invalid(
            "mapping_digest_mismatch",
            format!(
                "tla-mapping `digests.tla_bytes_digest` does not match `{}` (expected {}, got {actual_tla})",
                tla_path.display(),
                mapping.digests.tla_bytes_digest
            ),
        ));
    }

    let cfg_path = dir.join(format!("{}.cfg", mapping.module));
    if std::fs::symlink_metadata(&cfg_path).is_err() {
        return Err(IrError::invalid(
            "mapping_digest_mismatch",
            format!(
                "required TLA+ config file `{}` is missing alongside tla-mapping (cannot verify `digests.cfg_bytes_digest`)",
                cfg_path.display()
            ),
        ));
    }
    let cfg_bytes = read_bounded_input(&cfg_path, max_bytes)?;
    let actual_cfg = sha256_digest(&cfg_bytes);
    if actual_cfg != mapping.digests.cfg_bytes_digest {
        return Err(IrError::invalid(
            "mapping_digest_mismatch",
            format!(
                "tla-mapping `digests.cfg_bytes_digest` does not match `{}` (expected {}, got {actual_cfg})",
                cfg_path.display(),
                mapping.digests.cfg_bytes_digest
            ),
        ));
    }

    // 1b. `.tla` ヘッダに埋め込まれた `archsig_mapping_digest` と `tla-mapping.json` 全メタデータ（bound/assumptions/check_deadlock/subject 等）を厳密照合
    if let Ok(tla_text) = std::str::from_utf8(&tla_bytes)
        && let Some(embedded_digest) = crate::mapping::extract_mapping_digest_from_tla(tla_text)
    {
        let mapping_wire = archsig_ir::json_wire::parse_wire_json(mapping_bytes)?;
        let actual_meta = crate::mapping::compute_mapping_metadata_digest_from_wire(&mapping_wire)?;
        if actual_meta != embedded_digest {
            return Err(IrError::invalid(
                "mapping_digest_mismatch",
                format!(
                    "tla-mapping metadata digest does not match `{}` header (expected {embedded_digest}, got {actual_meta})",
                    tla_path.display()
                ),
            ));
        }
    }

    // 1c. `.cfg` の `CHECK_DEADLOCK FALSE` 有無と `mapping.check_deadlock` の整合を照合
    if let Ok(cfg_text) = std::str::from_utf8(&cfg_bytes) {
        let cfg_disables_deadlock = cfg_text.lines().any(|line| {
            let trimmed = line.trim();
            trimmed == "CHECK_DEADLOCK FALSE"
        });
        if cfg_disables_deadlock == mapping.check_deadlock {
            return Err(IrError::invalid(
                "mapping_digest_mismatch",
                format!(
                    "tla-mapping `check_deadlock={}` conflicts with `{}`",
                    mapping.check_deadlock,
                    cfg_path.display()
                ),
            ));
        }
    }

    // 2. minimal_realization 経路のダイジェスト照合
    if let Some(handle_id) = mapping.assumptions.iter().find_map(|a| {
        a.strip_prefix("minimal_realization_handle:")
            .map(|rest| rest.split_once(":trace=").map_or(rest, |(h, _)| h))
    }) {
        let expected_archmap = sha256_digest(handle_id.as_bytes());
        if expected_archmap != mapping.digests.archmap_model_digest {
            return Err(IrError::invalid(
                "mapping_digest_mismatch",
                format!(
                    "tla-mapping `digests.archmap_model_digest` does not match minimal realization handle `{handle_id}`"
                ),
            ));
        }
        let Some(sd) = state_dir else {
            return Err(IrError::invalid(
                "mapping_digest_mismatch",
                format!(
                    "cannot verify `digests.law_model_digest` for minimal realization handle `{handle_id}` without workspace state directory"
                ),
            ));
        };
        let ev = archsig_ir::store::load_evidence(sd, handle_id).map_err(|_| {
            IrError::invalid(
                "mapping_digest_mismatch",
                format!(
                    "cannot load evidence for minimal realization handle `{handle_id}` to verify `digests.law_model_digest`"
                ),
            )
        })?;
        let Some(mr_wire) = ev.certificates.get("minimal_realization") else {
            return Err(IrError::invalid(
                "mapping_digest_mismatch",
                format!(
                    "evidence for handle `{handle_id}` is missing `minimal_realization` certificate"
                ),
            ));
        };
        let actual_law = sha256_digest(mr_wire.canonical().as_bytes());
        if actual_law != mapping.digests.law_model_digest {
            return Err(IrError::invalid(
                "mapping_digest_mismatch",
                format!(
                    "tla-mapping `digests.law_model_digest` does not match minimal realization certificate `{handle_id}`"
                ),
            ));
        }
        return Ok(());
    }

    // 3. 通常 export 経路: ワークスペースの現行モデル（対象 Law 宣言・対象スナップショット・対象 subject）と照合
    if let Some(bundle) = pre_bundle {
        let ir = archsig_ir::lower_bundle_with_cache(bundle, root_dir, source_cache)?;
        let actual_archmap = ir.snapshot_model_digest(&mapping.snapshot);
        if actual_archmap != mapping.digests.archmap_model_digest {
            return Err(IrError::invalid(
                "mapping_digest_mismatch",
                format!(
                    "tla-mapping `digests.archmap_model_digest` does not match workspace snapshot `{}`",
                    mapping.snapshot
                ),
            ));
        }
        if let Some(snap) = ir.object_model.snapshots.get(&mapping.snapshot) {
            for sm in &mapping.subjects {
                if !snap.subjects.contains_key(&sm.subject) {
                    return Err(IrError::invalid(
                        "mapping_digest_mismatch",
                        format!(
                            "tla-mapping subject `{}` does not exist in workspace snapshot `{}`",
                            sm.subject, mapping.snapshot
                        ),
                    ));
                }
            }
        }
        let law_decls: Vec<&str> = mapping
            .action_to_op
            .values()
            .map(String::as_str)
            .chain(mapping.inv_to_law.values().map(String::as_str))
            .chain(mapping.state_constraints.iter().map(String::as_str))
            .chain(mapping.prop_to_view.values().map(String::as_str))
            .collect();
        let actual_law = ir.law_model_digest(&mapping.law_module, &law_decls);
        if actual_law != mapping.digests.law_model_digest {
            return Err(IrError::invalid(
                "mapping_digest_mismatch",
                format!(
                    "tla-mapping `digests.law_model_digest` does not match workspace law module `{}`",
                    mapping.law_module
                ),
            ));
        }
    }

    Ok(())
}
