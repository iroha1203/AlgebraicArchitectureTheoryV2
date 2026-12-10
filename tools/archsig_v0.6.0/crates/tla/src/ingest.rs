//! `archsig tla ingest`: TLC2 実行ログと `tla-mapping.json` から `.archmap` へ差分スナップショット還流を行う（`archsig_tla_bridge.md §3`）。

use crate::TlaOutOptions;
use crate::ident::{is_valid_lower_ident, is_valid_type_ref, sanitize_id};
use crate::ingest_map::{
    AppendSnapshotCtx, LockDriftWarning, append_ingest_snapshot, finalize_workspace_ingest,
    load_workspace_for_ingest,
};
use crate::mapping::{ParsedMapping, parse_mapping_bytes};
use crate::render::{
    TlaInterruptedArgs, TlaOutcomeArgs, finalize_tla_interrupted, finalize_tla_outcome,
};
use crate::tlc_log::{ParsedTlcLog, TlcOutcomeKind, parse_tlc_log};
use archsig_common::canonical::sha256_digest;
use archsig_common::control::{Checkpoint, Control};
use archsig_common::fs::{self as cfs, PathOriginBase};
use archsig_common::limits::DEFAULT_MAX_FILE_BYTES;
use archsig_ir::error::fs_err_to_ir;
use archsig_ir::provenance::byte_span_to_line_range;
use archsig_ir::{
    ApplicabilityCheck, EvidenceDoc, Finding, FindingKind, HumanGate, IrError, IrResult,
    NextAction, ProofScopeKind, ResponseEnvelope, Severity, SourceFreshness, SourceLocation,
    UnifiedIr, Verdict, WireJson, WireJsonExt,
};
use archsig_lang::ast::archmap::{OriginKind, OriginMode, SourceAnchor};
use archsig_lang::check::conclusion_injection::detect_conclusion_injection;
use archsig_lang::fmt::archmap::format_archmap_file;
use archsig_lang::lock::{write_atomic_no_symlink_opts, write_lock_atomic_opts};
use archsig_lang::parser::archmap::parse_archmap_file;
use archsig_lang::record::WriteLockGuard;
use archsig_lang::span::{SourceFile, Span};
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

impl TlaIngestRequest {
    pub fn canonical_args(&self, snap_id: &str) -> String {
        WireJson::obj([
            (
                "mapping",
                WireJson::Str(self.mapping_path.display().to_string()),
            ),
            (
                "tlc_log",
                WireJson::Str(self.tlc_log_path.display().to_string()),
            ),
            ("map", WireJson::Str(self.map_path.display().to_string())),
            ("snapshot", WireJson::Str(snap_id.to_owned())),
            (
                "record_entity",
                self.record_entity
                    .as_ref()
                    .map_or(WireJson::Null, |e| WireJson::Str(e.clone())),
            ),
            (
                "record_subject",
                self.record_subject
                    .as_ref()
                    .map_or(WireJson::Null, |s| WireJson::Str(s.clone())),
            ),
        ])
        .to_canonical_json_line()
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

pub fn run_tla_ingest(
    req: &TlaIngestRequest,
    control: &Control,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let max_bytes = if req.max_file_bytes == 0 {
        DEFAULT_MAX_FILE_BYTES
    } else {
        req.max_file_bytes
    };
    let mapping_bytes = read_bounded_input(&req.mapping_path, max_bytes)?;
    let log_bytes = read_bounded_input(&req.tlc_log_path, max_bytes)?;
    let map_bytes = read_bounded_input(&req.map_path, max_bytes)?;
    let inputs_digest = sha256_digest(
        &[
            sha256_digest(&mapping_bytes),
            sha256_digest(&log_bytes),
            sha256_digest(&map_bytes),
        ]
        .join("|")
        .into_bytes(),
    );
    let limits_digest = sha256_digest(b"tla-ingest");
    let early_snap = req.snapshot_id.as_deref().unwrap_or("");
    let early_canon = req.canonical_args(early_snap);
    let early_inputs = WireJson::obj([
        (
            "mapping",
            WireJson::Str(req.mapping_path.display().to_string()),
        ),
        (
            "tlc_log",
            WireJson::Str(req.tlc_log_path.display().to_string()),
        ),
        ("map", WireJson::Str(req.map_path.display().to_string())),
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
            source_freshness: req.source_freshness,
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
    let parsed_log = parse_tlc_log(
        log_text,
        &mapping.module,
        &mapping.correspondence_kind,
        &expected_invs,
    )
    .map_err(|msg| IrError::invalid("invalid_tlc_log", msg))?;

    let snap_id = req
        .snapshot_id
        .clone()
        .unwrap_or_else(|| format!("tla_{}", sanitize_id(&mapping.module)));
    validate_ingest_ids(&snap_id, req, &mapping, &parsed_log)?;

    let lock_base = req
        .workspace_path
        .as_deref()
        .and_then(|p| p.parent())
        .or(req.root_dir.as_deref())
        .or_else(|| req.map_path.parent())
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let _write_guard = WriteLockGuard::acquire(lock_base)?;

    let map_text = String::from_utf8(map_bytes).map_err(|e| {
        IrError::invalid(
            "invalid_archmap",
            format!("ArchMap must be valid UTF-8: {e}"),
        )
    })?;
    let map_src = SourceFile::new(0, req.map_path.display().to_string(), map_text);
    let mut map_ast = parse_archmap_file(&map_src)?;

    let loaded_ws = match req.workspace_path.as_deref() {
        Some(ws_path) => Some(load_workspace_for_ingest(
            ws_path,
            req.root_dir.as_deref(),
            &req.map_path,
            &map_ast,
            &req.limits,
            req.no_root,
            max_bytes,
        )?),
        None => None,
    };
    let eff_root = loaded_ws
        .as_ref()
        .map(|w| w.root_dir.clone())
        .or_else(|| req.root_dir.clone());
    let ws_dir = req
        .workspace_path
        .as_deref()
        .and_then(|p| p.parent())
        .map(|p| {
            if p.as_os_str().is_empty() {
                Path::new(".")
            } else {
                p
            }
        });
    let (log_rel_path, log_base) =
        cfs::relative_slash_path_in_root_or_ws(&req.tlc_log_path, eff_root.as_deref(), ws_dir)
            .map_err(fs_err_to_ir)?;
    let (map_rel_path, _) =
        cfs::relative_slash_path_in_root_or_ws(&req.mapping_path, eff_root.as_deref(), ws_dir)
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

    let (ce_subject_id, rec_subject_id) = append_ingest_snapshot(
        &mut map_ast,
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
            pre_bundle: loaded_ws.as_ref().map(|w| &w.pre_bundle),
        },
    )?;

    let formatted_map = format_archmap_file(&map_ast);
    let reparsed = parse_archmap_file(&SourceFile::new(
        0,
        req.map_path.display().to_string(),
        formatted_map.clone(),
    ))?;

    let mut new_anchors = Vec::new();
    if let Some(a) = verdict_anc {
        new_anchors.push(a);
    }
    if parsed_log.outcome.has_trace_state()
        && let Some(a) = trace_anc
    {
        new_anchors.push(a);
    }
    let prepared_opt = match loaded_ws {
        Some(lw) => Some(finalize_workspace_ingest(
            lw,
            reparsed,
            &new_anchors,
            max_bytes,
        )?),
        None => None,
    };

    if let Err(sig) = control.checkpoint(Checkpoint::Work) {
        return finalize_tla_interrupted(TlaInterruptedArgs {
            handle_command: "tla-ingest",
            display_command: "tla ingest",
            ir_digest: &inputs_digest,
            limits_digest: &limits_digest,
            canonical_args: &req.canonical_args(&snap_id),
            state_dir: req.state_dir.as_deref(),
            no_fsync: req.out_opts.no_fsync,
            source_freshness: req.source_freshness,
            signal: sig,
            inputs_doc: early_inputs,
        });
    }

    write_atomic_no_symlink_opts(
        &req.map_path,
        formatted_map.as_bytes(),
        req.out_opts.no_fsync,
    )?;
    if let Some(prep) = &prepared_opt
        && let Some((lock_path, next_lock)) = &prep.lock_update
    {
        write_lock_atomic_opts(lock_path, next_lock, req.out_opts.no_fsync)?;
    }

    build_ingest_outcome(IngestOutcomeInput {
        req,
        mapping: &mapping,
        parsed_log: &parsed_log,
        log_text,
        log_rel_path: &log_rel_path,
        effective_corr,
        origin_mode,
        snap_id: &snap_id,
        orig_verdict_id: &orig_verdict_id,
        orig_trace_id: &orig_trace_id,
        ce_subject_id,
        rec_subject_id,
        post_ingest_ir: prepared_opt.as_ref().map(|p| &p.post_ingest_ir),
        drift_warnings: prepared_opt
            .as_ref()
            .map(|p| p.drift_warnings.as_slice())
            .unwrap_or(&[]),
        inputs_digest: &inputs_digest,
        limits_digest: &limits_digest,
    })
}

fn validate_ingest_ids(
    snap_id: &str,
    req: &TlaIngestRequest,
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
    if let Some(reason) = detect_conclusion_injection(&mapping.subject) {
        return Err(IrError::invalid(
            "conclusion_injection",
            format!("mapping subject `{}` rejected: {reason}", mapping.subject),
        ));
    }
    if parsed_log.outcome.has_trace_state() {
        let ce_sub = format!("{}_ce", mapping.subject);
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

struct IngestOutcomeInput<'a> {
    req: &'a TlaIngestRequest,
    mapping: &'a ParsedMapping,
    parsed_log: &'a ParsedTlcLog,
    log_text: &'a str,
    log_rel_path: &'a str,
    effective_corr: &'a str,
    origin_mode: OriginMode,
    snap_id: &'a str,
    orig_verdict_id: &'a str,
    orig_trace_id: &'a str,
    ce_subject_id: Option<String>,
    rec_subject_id: Option<String>,
    post_ingest_ir: Option<&'a UnifiedIr>,
    drift_warnings: &'a [LockDriftWarning],
    inputs_digest: &'a str,
    limits_digest: &'a str,
}

fn build_ingest_outcome(
    input: IngestOutcomeInput<'_>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let IngestOutcomeInput {
        req,
        mapping,
        parsed_log,
        log_text,
        log_rel_path,
        effective_corr,
        origin_mode,
        snap_id,
        orig_verdict_id,
        orig_trace_id,
        ce_subject_id,
        rec_subject_id,
        post_ingest_ir,
        drift_warnings,
        inputs_digest,
        limits_digest,
    } = input;
    let violated_law = match &parsed_log.outcome {
        TlcOutcomeKind::InvariantViolated(inv) => mapping.inv_to_law.get(inv).cloned(),
        _ => None,
    };
    let mut cert = BTreeMap::from([
        ("module".to_owned(), WireJson::Str(mapping.module.clone())),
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
        ("snapshot_id".to_owned(), WireJson::Str(snap_id.to_owned())),
    ]);
    if let Some(inv) = &parsed_log.violated_invariant {
        cert.insert("violated_invariant".to_owned(), WireJson::Str(inv.clone()));
    }
    if let Some(law) = &violated_law {
        cert.insert("violated_law".to_owned(), WireJson::Str(law.clone()));
    }
    if let Some(ce) = &ce_subject_id {
        cert.insert(
            "counterexample_subject".to_owned(),
            WireJson::Str(ce.clone()),
        );
    }
    if let Some(rec) = &rec_subject_id {
        cert.insert("record_subject".to_owned(), WireJson::Str(rec.clone()));
    }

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

    let detail_wire = WireJson::Obj(cert.clone().into());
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
            let law_label = violated_law.as_deref().unwrap_or(inv.as_str());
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
            (
                Verdict::Refuted,
                ProofScopeKind::BoundedModelCheck,
                true,
                mapping.bounded_variable_count > 0,
                format!("TLC reached deadlock state -> snapshot `{snap_id}`"),
                "deadlock trace final state ingested for transition guard diagnosis".to_owned(),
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
                command: format!(
                    "archsig tla export --law-module {} --snapshot {} --out .archsig/tla/run1 --create-parents",
                    mapping.law_module, mapping.snapshot
                ),
                reason: "widen `--bound` range and rerun TLC to explore beyond TypeOK limit"
                    .to_owned(),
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

    for (i, w) in drift_warnings.iter().enumerate() {
        findings.push(Finding {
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
        next_actions.push(NextAction::RunCommand {
            command: "archsig lock --relocate".to_owned(),
            reason:
                "existing locked anchors drifted and were preserved; inspect before updating lock"
                    .to_owned(),
        });
    }
    let effective_freshness =
        if !drift_warnings.is_empty() && req.source_freshness == SourceFreshness::Fresh {
            SourceFreshness::Stale
        } else {
            req.source_freshness
        };
    let effective_ir_digest = post_ingest_ir
        .map(|ir| ir.ir_digest.as_str())
        .unwrap_or(inputs_digest);
    let effective_limits_digest = post_ingest_ir
        .map(|ir| sha256_digest(ir.limits.to_json().canonical().as_bytes()))
        .unwrap_or_else(|| limits_digest.to_owned());

    let mut certs = BTreeMap::new();
    certs.insert("tla_ingest".to_owned(), detail_wire);
    finalize_tla_outcome(TlaOutcomeArgs {
        handle_command: "tla-ingest",
        display_command: "tla ingest",
        ir_digest: effective_ir_digest,
        limits_digest: &effective_limits_digest,
        canonical_args: &req.canonical_args(snap_id),
        state_dir: req.state_dir.as_deref(),
        no_fsync: req.out_opts.no_fsync,
        source_freshness: effective_freshness,
        verdict,
        interrupt_kind: None,
        summary,
        findings,
        candidates: Vec::new(),
        missing_slots: Vec::new(),
        next_actions,
        scope_kind,
        applicability_satisfied,
        bounded,
        reevaluation_verified: true,
        caveat,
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
