//! 保守・準備・情報コマンド群: `init`, `fmt`, `lock`, `status`, `show`, `version`, `help`。

use crate::args::{FmtOpts, GlobalOpts, InitOpts, LockMode, LockOpts, ShowOpts, StatusOpts};
use crate::loader::{load_workspace_context, read_bounded_utf8, resolve_cli_path};
use archsig_common::control::{Checkpoint, Control};
use archsig_common::fs::ensure_dir_no_symlink;
use archsig_ir::error::fs_err_to_ir;
use archsig_ir::model::{FieldState, IrDeclKind, IrNode};
use archsig_ir::store::{HandleRef, load_evidence, load_handle};
use archsig_ir::{
    EvidenceDoc, Finding, FindingKind, IrError, IrResult, MissingSlot, NextAction, RESPONSE_FORMAT,
    RESPONSE_SEMANTICS, ResponseEnvelope, Severity, Verdict, WireJson,
};
use archsig_lang::ast::workspace::WorkspaceFile;
use archsig_lang::fmt::{
    archmap::format_archmap_file, law::format_law_file, lock::format_lock_file,
    schema::format_schema_file, workspace::format_workspace_file,
};
use archsig_lang::lock::{
    AnchorStatus, compute_schema_lock_entries, rehash_lock_with_limits, reject_symlink_if_exists,
    relocate_lock_with_limits, update_lock_safe_with_limits, write_atomic_no_symlink_opts,
};
use archsig_lang::parser::{
    archmap::parse_archmap_file, law::parse_law_file, lock::parse_lock_file,
    schema::parse_schema_file, workspace::parse_workspace_file,
};
use archsig_lang::span::{SourceFile, Span};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

pub(crate) type CmdResult = IrResult<(ResponseEnvelope, Option<EvidenceDoc>, bool)>;

pub(crate) fn noncompute_envelope(
    command: &str,
    verdict: Verdict,
    summary: String,
    findings: Vec<Finding>,
    missing_slots: Vec<MissingSlot>,
    next_actions: Vec<NextAction>,
) -> IrResult<(ResponseEnvelope, Option<EvidenceDoc>, bool)> {
    let exit_code = archsig_ir::resolve_exit_code(verdict, None)?;
    Ok((
        ResponseEnvelope {
            format: RESPONSE_FORMAT.to_owned(),
            semantics: RESPONSE_SEMANTICS.to_owned(),
            command: command.to_owned(),
            verdict,
            exit_code,
            interrupt_kind: None,
            handle: None,
            summary,
            findings,
            candidates: Vec::new(),
            missing_slots,
            next_actions,
            proof_scope: None,
            evidence_ref: None,
            issues: Vec::new(),
        },
        None,
        true,
    ))
}

pub(crate) fn run_version(_global: &GlobalOpts, _stderr: &mut String) -> CmdResult {
    noncompute_envelope(
        "version",
        Verdict::Established,
        format!(
            "archsig {} (semantics {RESPONSE_SEMANTICS})",
            env!("CARGO_PKG_VERSION")
        ),
        vec![Finding {
            id: "version.info".to_owned(),
            kind: FindingKind::CandidateSolution,
            severity: Severity::Info,
            code: "version_info".to_owned(),
            title: "ArchSig CLI version".to_owned(),
            detail: WireJson::obj([
                (
                    "version",
                    WireJson::Str(env!("CARGO_PKG_VERSION").to_owned()),
                ),
                ("format", WireJson::Str(RESPONSE_FORMAT.to_owned())),
                ("semantics", WireJson::Str(RESPONSE_SEMANTICS.to_owned())),
            ]),
            locations: Vec::new(),
        }],
        Vec::new(),
        Vec::new(),
    )
}

pub(crate) fn run_init(
    opts: &InitOpts,
    global: &GlobalOpts,
    cwd: &Path,
    stderr: &mut String,
) -> CmdResult {
    let target_dir = match &opts.dir {
        Some(d) => resolve_cli_path(cwd, d),
        None => cwd.to_path_buf(),
    };
    reject_symlink_if_exists(&target_dir)?;
    if target_dir.exists() && !target_dir.is_dir() {
        return Err(IrError::invalid(
            "invalid_init_dir",
            format!("init path `{}` is not a directory", target_dir.display()),
        ));
    }
    ensure_dir_no_symlink(&target_dir).map_err(fs_err_to_ir)?;

    let ws_path = target_dir.join("archsig.workspace");
    reject_symlink_if_exists(&ws_path)?;
    if ws_path.exists() && !global.overwrite {
        return Err(IrError::usage(
            "workspace_exists",
            format!(
                "`{}` already exists (pass --overwrite to reinitialize)",
                ws_path.display()
            ),
        ));
    }

    let ws_name = opts.name.clone().unwrap_or_else(|| "Workspace".to_owned());
    let root_str = opts
        .root
        .clone()
        .or_else(|| global.root.as_ref().map(|p| p.display().to_string()))
        .unwrap_or_else(|| ".".to_owned());
    let ast = WorkspaceFile {
        doc_comments: Vec::new(),
        name: ws_name.clone(),
        root: root_str.clone(),
        schemas: Vec::new(),
        laws: Vec::new(),
        maps: Vec::new(),
        default_snapshot: None,
        limits: Vec::new(),
        span: Span::new(0, 0, 0),
    };
    let formatted = format_workspace_file(&ast);
    let check_src = SourceFile::new(0, ws_path.display().to_string(), formatted.clone());
    let _ = parse_workspace_file(&check_src)?;

    for sub in ["schemas", "laws", "maps"] {
        let sd = target_dir.join(sub);
        ensure_dir_no_symlink(&sd).map_err(fs_err_to_ir)?;
    }
    write_atomic_no_symlink_opts(&ws_path, formatted.as_bytes(), global.no_fsync)?;

    if global.verbose {
        stderr.push_str(&format!(
            "[archsig] initialized workspace `{ws_name}` at `{}`\n",
            target_dir.display()
        ));
    }

    noncompute_envelope(
        "init",
        Verdict::Established,
        format!(
            "initialized workspace `{ws_name}` (`{}`); add `.archsig/` to `.gitignore`",
            ws_path.display()
        ),
        vec![Finding {
            id: "init.created".to_owned(),
            kind: FindingKind::CandidateSolution,
            severity: Severity::Info,
            code: "workspace_initialized".to_owned(),
            title: "Workspace created; add `.archsig/` to `.gitignore`".to_owned(),
            detail: WireJson::obj([
                ("workspace", WireJson::Str(ws_path.display().to_string())),
                ("root", WireJson::Str(root_str)),
                ("gitignore_entry", WireJson::Str(".archsig/".to_owned())),
            ]),
            locations: Vec::new(),
        }],
        Vec::new(),
        vec![NextAction::RunCommand {
            command: "archsig status".to_owned(),
            reason: "verify workspace inputs after adding schema/law/archmap files".to_owned(),
        }],
    )
}

pub(crate) fn run_fmt(
    opts: &FmtOpts,
    global: &GlobalOpts,
    cwd: &Path,
    control: &Control,
    stderr: &mut String,
) -> CmdResult {
    if global.locked && !opts.check {
        return Err(IrError::invalid(
            "lock_stale",
            "`--locked` forbids modifying files via `archsig fmt`",
        ));
    }
    let mut targets: Vec<PathBuf> = if !opts.paths.is_empty() {
        opts.paths
            .iter()
            .map(|p| resolve_cli_path(cwd, p))
            .collect()
    } else {
        let wp = global
            .workspace
            .as_ref()
            .map(|p| resolve_cli_path(cwd, p))
            .unwrap_or_else(|| cwd.join("archsig.workspace"));
        let ws_dir = wp
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        let ws_text = read_bounded_utf8(&wp, global.max_file_bytes)?;
        let ws_src = SourceFile::new(0, wp.display().to_string(), ws_text);
        let ws_ast = parse_workspace_file(&ws_src)?;
        let mut list = vec![wp.clone()];
        for rel in ws_ast
            .schemas
            .iter()
            .chain(&ws_ast.laws)
            .chain(&ws_ast.maps)
        {
            archsig_lang::lock::reject_symlink_rel(ws_dir, rel)?;
            list.push(archsig_lang::check::resolve_rel_path(ws_dir, rel)?);
        }
        list
    };
    targets.sort();
    targets.dedup();

    type FmtTaskResult = IrResult<(PathBuf, String, bool)>;
    let jobs = global.jobs.min(targets.len().max(1)).max(1);
    let shared_ctrl = control.shared();
    let next_idx = std::sync::atomic::AtomicUsize::new(0);
    let results_buf: Vec<std::sync::Mutex<Option<FmtTaskResult>>> = (0..targets.len())
        .map(|_| std::sync::Mutex::new(None))
        .collect();
    std::thread::scope(|scope| {
        for _ in 0..jobs {
            let worker_shared = shared_ctrl.clone();
            let targets_ref = &targets;
            let next_ref = &next_idx;
            let out_ref = &results_buf;
            let max_b = global.max_file_bytes;
            scope.spawn(move || {
                let worker_ctrl = worker_shared.into_control();
                loop {
                    let idx = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some(path) = targets_ref.get(idx) else {
                        break;
                    };
                    let item = if let Err(sig) = worker_ctrl.checkpoint(Checkpoint::Work) {
                        Err(IrError::internal(
                            "interrupted",
                            format!("interrupted ({})", sig.wire()),
                        ))
                    } else {
                        read_bounded_utf8(path, max_b).and_then(|orig| {
                            let formatted = format_dsl_by_ext(path, &orig)?;
                            let changed = formatted != orig;
                            Ok((path.clone(), formatted, changed))
                        })
                    };
                    if let Ok(mut slot) = out_ref[idx].lock() {
                        *slot = Some(item);
                    }
                }
            });
        }
    });
    let mut results: BTreeMap<usize, IrResult<(PathBuf, String, bool)>> = BTreeMap::new();
    for (idx, cell) in results_buf.into_iter().enumerate() {
        let item = cell
            .into_inner()
            .ok()
            .flatten()
            .unwrap_or_else(|| Err(IrError::internal("thread_panic", "fmt worker failed")));
        results.insert(idx, item);
    }

    if let Err(sig) = control.checkpoint(Checkpoint::Work) {
        return Ok((crate::interrupted_envelope("fmt", sig), None, true));
    }

    // 全ファイルをパース・フォーマット検証し、1件でもエラーがあれば書込みせず即失敗させる（exit 65 非変更原則）
    let mut prepared = Vec::with_capacity(results.len());
    for (_idx, item) in results {
        prepared.push(item?);
    }

    let mut changed_files = Vec::new();
    for (path, formatted, changed) in prepared {
        if changed {
            if !opts.check {
                write_atomic_no_symlink_opts(&path, formatted.as_bytes(), global.no_fsync)?;
            }
            changed_files.push(path);
        }
    }

    if global.verbose {
        stderr.push_str(&format!(
            "[archsig] fmt scanned={} changed={} check={}\n",
            targets.len(),
            changed_files.len(),
            opts.check
        ));
    }

    if opts.check && !changed_files.is_empty() {
        let findings = changed_files
            .iter()
            .enumerate()
            .map(|(i, p)| Finding {
                id: format!("fmt.{i}"),
                kind: FindingKind::Violation,
                severity: Severity::Blocking,
                code: "format_diff".to_owned(),
                title: format!("file `{}` is not canonically formatted", p.display()),
                detail: WireJson::obj([("path", WireJson::Str(p.display().to_string()))]),
                locations: Vec::new(),
            })
            .collect();
        return noncompute_envelope(
            "fmt",
            Verdict::Refuted,
            format!("{} file(s) need `archsig fmt`", changed_files.len()),
            findings,
            Vec::new(),
            vec![NextAction::RunCommand {
                command: "archsig fmt".to_owned(),
                reason: "rewrite files to canonical DSL format".to_owned(),
            }],
        );
    }

    noncompute_envelope(
        "fmt",
        Verdict::Established,
        if opts.check {
            format!("all {} file(s) are canonically formatted", targets.len())
        } else {
            format!(
                "formatted {} file(s) ({} updated)",
                targets.len(),
                changed_files.len()
            )
        },
        Vec::new(),
        Vec::new(),
        Vec::new(),
    )
}

fn format_dsl_by_ext(path: &Path, src_text: &str) -> IrResult<String> {
    let src = SourceFile::new(0, path.display().to_string(), src_text.to_owned());
    let ext = path.extension().and_then(|e| e.to_str()).unwrap_or("");
    let out = match ext {
        "workspace" => format_workspace_file(&parse_workspace_file(&src)?),
        "atoms" => format_schema_file(&parse_schema_file(&src)?),
        "law" => format_law_file(&parse_law_file(&src)?),
        "archmap" => format_archmap_file(&parse_archmap_file(&src)?),
        "lock" => format_lock_file(&parse_lock_file(&src)?),
        _ => {
            return Err(IrError::usage(
                "unsupported_fmt_extension",
                format!(
                    "cannot infer DSL format for `{}` (expected .workspace/.atoms/.law/.archmap/.lock)",
                    path.display()
                ),
            ));
        }
    };
    Ok(out)
}

pub(crate) fn run_lock(
    opts: &LockOpts,
    global: &GlobalOpts,
    cwd: &Path,
    control: &Control,
    stderr: &mut String,
) -> CmdResult {
    if global.locked && opts.mode != LockMode::Check {
        return Err(IrError::invalid(
            "lock_stale",
            "`--locked` forbids modifying `archsig.lock`",
        ));
    }
    let ctx = load_workspace_context(global, cwd, stderr)?;
    let Some(ws_path) = ctx.ws_path.as_deref() else {
        return Err(IrError::usage(
            "missing_workspace",
            "`archsig lock` requires `archsig.workspace`",
        ));
    };
    let root_ov = global.root.as_ref().map(|r| resolve_cli_path(cwd, r));
    if let Err(sig) = control.checkpoint(Checkpoint::Work) {
        return Ok((crate::interrupted_envelope("lock", sig), None, true));
    }

    match opts.mode {
        LockMode::Check => {
            let Some(rep) = ctx.lock_report else {
                return Err(IrError::usage(
                    "conflicting_flags",
                    "`archsig lock --check` cannot be combined with `--no-root`",
                ));
            };
            if !rep.is_all_fresh() {
                let mut findings = lock_report_findings(&rep);
                if !rep.lock_present {
                    findings.push(Finding {
                        id: "lock.missing".to_owned(),
                        kind: FindingKind::Violation,
                        severity: Severity::Blocking,
                        code: "lock_missing".to_owned(),
                        title: "`archsig.lock` does not exist".to_owned(),
                        detail: WireJson::obj([("lock_present", WireJson::Bool(false))]),
                        locations: Vec::new(),
                    });
                }
                return noncompute_envelope(
                    "lock",
                    Verdict::Refuted,
                    format!("lock check failed ({} finding(s))", findings.len()),
                    findings,
                    Vec::new(),
                    vec![NextAction::RunCommand {
                        command: "archsig lock".to_owned(),
                        reason: "create or safely update `archsig.lock`".to_owned(),
                    }],
                );
            }
            noncompute_envelope(
                "lock",
                Verdict::Established,
                "archsig.lock is fresh and complete".to_owned(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
            )
        }
        LockMode::Update => {
            match update_lock_safe_with_limits(
                ws_path,
                root_ov.as_deref(),
                global.no_fsync,
                Some(global.max_file_bytes),
            ) {
                Ok(lock) => noncompute_envelope(
                    "lock",
                    Verdict::Established,
                    format!(
                        "updated `archsig.lock` ({} schema(s), {} source(s))",
                        lock.schemas.len(),
                        lock.sources.len()
                    ),
                    Vec::new(),
                    Vec::new(),
                    Vec::new(),
                ),
                Err(e) if matches!(e.exit, archsig_lang::error::LangExitKind::Refuted) => {
                    let findings = ctx
                        .lock_report
                        .as_ref()
                        .map(lock_report_findings)
                        .unwrap_or_default();
                    noncompute_envelope(
                    "lock",
                    Verdict::Refuted,
                    e.message.clone(),
                    findings,
                    Vec::new(),
                    vec![NextAction::RunCommand {
                        command: "archsig lock --relocate".to_owned(),
                        reason: "follow uniquely shifted anchors, or inspect drifted content before `--rehash`"
                            .to_owned(),
                    }],
                )
                }
                Err(e) => Err(IrError::from(e)),
            }
        }
        LockMode::Relocate => {
            match relocate_lock_with_limits(
                ws_path,
                root_ov.as_deref(),
                global.no_fsync,
                Some(global.max_file_bytes),
            ) {
                Ok(rep) => {
                    let skipped_findings: Vec<Finding> = rep
                        .skipped
                        .iter()
                        .enumerate()
                        .map(|(i, (p, rng, st))| Finding {
                            id: format!("relocate.skip.{i}"),
                            kind: FindingKind::Violation,
                            severity: Severity::Warning,
                            code: "relocate_skipped".to_owned(),
                            title: format!("skipped `{p}:{rng}` ({})", st.human_label()),
                            detail: archsig_ir::finding_detail::anchor_drift_detail(p, rng, None),
                            locations: Vec::new(),
                        })
                        .collect();
                    let verdict = if skipped_findings.is_empty() {
                        Verdict::Established
                    } else {
                        Verdict::Refuted
                    };
                    noncompute_envelope(
                        "lock",
                        verdict,
                        format!(
                            "relocated {} anchor(s), skipped {}",
                            rep.relocated.len(),
                            rep.skipped.len()
                        ),
                        skipped_findings,
                        Vec::new(),
                        Vec::new(),
                    )
                }
                Err(e) if matches!(e.exit, archsig_lang::error::LangExitKind::Refuted) => {
                    noncompute_envelope(
                        "lock",
                        Verdict::Refuted,
                        e.message.clone(),
                        Vec::new(),
                        Vec::new(),
                        Vec::new(),
                    )
                }
                Err(e) => Err(IrError::from(e)),
            }
        }
        LockMode::Rehash => {
            let lock = rehash_lock_with_limits(
                ws_path,
                opts.anchor.as_deref(),
                root_ov.as_deref(),
                global.no_fsync,
                Some(global.max_file_bytes),
            )?;
            noncompute_envelope(
                "lock",
                Verdict::Established,
                format!(
                    "rehashed `archsig.lock` ({} schema(s), {} source(s))",
                    lock.schemas.len(),
                    lock.sources.len()
                ),
                Vec::new(),
                Vec::new(),
                Vec::new(),
            )
        }
    }
}

pub(crate) fn run_status(
    opts: &StatusOpts,
    global: &GlobalOpts,
    cwd: &Path,
    control: &Control,
    stderr: &mut String,
) -> CmdResult {
    let mut ctx = load_workspace_context(global, cwd, stderr)?;
    if let Err(sig) = control.checkpoint(Checkpoint::Work) {
        return Ok((crate::interrupted_envelope("status", sig), None, true));
    }
    let ir = ctx.lower_ir()?;

    let mut missing_slots = Vec::new();
    for snap in ir.object_model.snapshots.values() {
        for subj in snap.subjects.values() {
            for (fname, fstate) in &subj.fields {
                if let FieldState::Missing { ty } = fstate {
                    missing_slots.push(MissingSlot {
                        snapshot: snap.id.clone(),
                        subject: subj.id.clone(),
                        field: fname.clone(),
                        field_type: archsig_lang::digest::format_resolved_type(ty),
                        suggested_locations: Vec::new(),
                    });
                }
            }
        }
    }

    let mut findings = Vec::new();
    let has_drift = if let Some(rep) = &ctx.lock_report {
        findings.extend(lock_report_findings(rep));
        if opts.freshness && !rep.lock_present {
            findings.push(Finding {
                id: "lock.missing".to_owned(),
                kind: FindingKind::Violation,
                severity: Severity::Blocking,
                code: "lock_missing".to_owned(),
                title: "`archsig.lock` does not exist".to_owned(),
                detail: WireJson::obj([("lock_present", WireJson::Bool(false))]),
                locations: Vec::new(),
            });
        }
        rep.has_drift_on_locked() || (opts.freshness && !rep.is_all_fresh())
    } else {
        false
    };

    let schema_entries = compute_schema_lock_entries(&ctx.bundle.schemas);
    let schemas_json: Vec<WireJson> = schema_entries
        .iter()
        .map(|s| {
            WireJson::obj([
                ("name", WireJson::Str(s.name.clone())),
                ("version", WireJson::Nat(s.version)),
                ("digest", WireJson::Str(s.digest.clone())),
            ])
        })
        .collect();
    let decls_json: Vec<WireJson> = ir
        .dependency_graph
        .forward
        .keys()
        .filter_map(|node| match node {
            IrNode::LawDecl { kind, qname } => Some(WireJson::obj([
                (
                    "kind",
                    WireJson::Str(
                        match kind {
                            IrDeclKind::View => "view",
                            IrDeclKind::Expose => "expose",
                            IrDeclKind::Invariant => "invariant",
                            IrDeclKind::Operation => "operation",
                            IrDeclKind::Change => "change",
                            IrDeclKind::Correspondence => "correspondence",
                            IrDeclKind::Migration => "migration",
                        }
                        .to_owned(),
                    ),
                ),
                ("qname", WireJson::Str(qname.clone())),
            ])),
            _ => None,
        })
        .collect();
    let snaps_json: Vec<WireJson> = ir
        .object_model
        .snapshots
        .keys()
        .map(|s| WireJson::Str(s.clone()))
        .collect();

    findings.push(Finding {
        id: "status.summary".to_owned(),
        kind: FindingKind::CandidateSolution,
        severity: Severity::Info,
        code: "workspace_status".to_owned(),
        title: format!(
            "{} snapshot(s), {} law declaration(s), {} missing slot(s)",
            ir.object_model.snapshots.len(),
            decls_json.len(),
            missing_slots.len()
        ),
        detail: WireJson::obj([
            ("ir_digest", WireJson::Str(ir.ir_digest.clone())),
            ("schemas", WireJson::Arr(schemas_json)),
            ("snapshots", WireJson::Arr(snaps_json)),
            ("declarations", WireJson::Arr(decls_json)),
            (
                "freshness",
                WireJson::Str(ctx.source_freshness.as_str().to_owned()),
            ),
        ]),
        locations: Vec::new(),
    });

    let verdict = if has_drift {
        Verdict::Refuted
    } else {
        Verdict::Established
    };
    let mut next_actions = Vec::new();
    if has_drift && let Some(rep) = &ctx.lock_report {
        let has_unlocked = rep
            .anchors
            .iter()
            .any(|a| matches!(a.status, AnchorStatus::Unlocked));
        let has_shifted = rep
            .anchors
            .iter()
            .any(|a| matches!(a.status, AnchorStatus::LineShifted { .. }));
        let has_stale = rep
            .anchors
            .iter()
            .any(|a| matches!(a.status, AnchorStatus::StaleContent { .. }));
        let has_missing_file = rep
            .anchors
            .iter()
            .any(|a| matches!(a.status, AnchorStatus::MissingFile));

        if !rep.lock_present || has_unlocked {
            next_actions.push(NextAction::RunCommand {
                command: "archsig lock".to_owned(),
                reason: "create or update `archsig.lock`".to_owned(),
            });
        }
        if has_shifted {
            next_actions.push(NextAction::RunCommand {
                command: "archsig lock --relocate".to_owned(),
                reason: "relocate line-shifted source anchors".to_owned(),
            });
        }
        if has_stale || !rep.schema_mismatches.is_empty() || !rep.stale_lock_only_anchors.is_empty()
        {
            next_actions.push(NextAction::RunCommand {
                command: "archsig lock --rehash".to_owned(),
                reason: "rehash modified anchored slices or stale lock entries".to_owned(),
            });
        }
        if has_missing_file {
            next_actions.push(NextAction::RunCommand {
                command: "archsig lock --check".to_owned(),
                reason:
                    "anchored source file is missing; restore the file or update archmap origins"
                        .to_owned(),
            });
        }
        if rep.has_drift_on_locked() {
            next_actions.push(NextAction::RunCommand {
                command: "archsig diff --impact".to_owned(),
                reason: "compute exact affected law declarations".to_owned(),
            });
        }
    }

    noncompute_envelope(
        "status",
        verdict,
        format!(
            "status {}: {} snapshot(s), {} missing slot(s), freshness={}",
            verdict.as_str(),
            ir.object_model.snapshots.len(),
            missing_slots.len(),
            ctx.source_freshness.as_str()
        ),
        findings,
        missing_slots,
        next_actions,
    )
}

pub(crate) fn run_show(
    opts: &ShowOpts,
    global: &GlobalOpts,
    cwd: &Path,
    _stderr: &mut String,
) -> CmdResult {
    let base_dir = if let Some(wp) = &global.workspace {
        let abs = resolve_cli_path(cwd, wp);
        abs.parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."))
            .to_path_buf()
    } else {
        cwd.to_path_buf()
    };
    let state_dir = base_dir.join(".archsig");
    let href = HandleRef::parse(&opts.handle)?;
    let stored = load_handle(&state_dir, &href.handle)?;
    let cand_idx = opts.candidate.or(href.candidate_index);

    let mut findings = Vec::new();
    let mut selected_cands = stored.envelope.candidates.clone();
    if let Some(idx) = cand_idx {
        let Some(c) = stored.envelope.candidates.iter().find(|c| c.index == idx) else {
            return Err(IrError::invalid(
                "out_of_range_candidate",
                format!(
                    "candidate #{idx} not present in `{}` ({} candidates)",
                    stored.handle,
                    stored.envelope.candidates.len()
                ),
            ));
        };
        selected_cands = vec![c.clone()];
        findings.push(Finding {
            id: format!("show.candidate.{idx}"),
            kind: FindingKind::CandidateSolution,
            severity: Severity::Info,
            code: "handle_candidate".to_owned(),
            title: format!("{}#{idx}: {}", stored.handle, c.label),
            detail: archsig_ir::finding_detail::handle_candidate_detail(
                c.index,
                &c.kind,
                &c.label,
                c.cost.as_deref(),
                c.payload.clone(),
            ),
            locations: Vec::new(),
        });
    } else {
        findings.push(Finding {
            id: "show.handle".to_owned(),
            kind: FindingKind::CandidateSolution,
            severity: Severity::Info,
            code: "stored_handle".to_owned(),
            title: format!(
                "{} (command={}, verdict={})",
                stored.handle,
                stored.command,
                stored.envelope.verdict.as_str()
            ),
            detail: WireJson::obj([
                ("handle", WireJson::Str(stored.handle.clone())),
                ("command", WireJson::Str(stored.command.clone())),
                ("ir_digest", WireJson::Str(stored.ir_digest.clone())),
                (
                    "stored_verdict",
                    WireJson::Str(stored.envelope.verdict.as_str().to_owned()),
                ),
                (
                    "candidates_count",
                    WireJson::Nat(u64::try_from(selected_cands.len()).unwrap_or(0)),
                ),
            ]),
            locations: Vec::new(),
        });
    }

    let ev_opt = if opts.evidence || global.full_evidence {
        let ev = load_evidence(&state_dir, &stored.handle)?;
        findings.push(Finding {
            id: "show.evidence".to_owned(),
            kind: FindingKind::CandidateSolution,
            severity: Severity::Info,
            code: "evidence_doc".to_owned(),
            title: format!("evidence for {}", stored.handle),
            detail: ev.to_wire_json(),
            locations: Vec::new(),
        });
        Some(ev)
    } else {
        None
    };

    findings.extend(stored.envelope.findings.clone());

    let (mut env, _, _) = noncompute_envelope(
        "show",
        Verdict::Established,
        format!(
            "loaded handle `{}` ({}, verdict={}): {}",
            stored.handle,
            stored.command,
            stored.envelope.verdict.as_str(),
            stored.envelope.summary
        ),
        findings,
        stored.envelope.missing_slots.clone(),
        stored.envelope.next_actions.clone(),
    )?;
    env.handle = stored.envelope.handle.clone().or(Some(stored.handle));
    env.evidence_ref = stored.envelope.evidence_ref.clone();
    env.proof_scope = stored.envelope.proof_scope.clone();
    env.candidates = selected_cands;
    env.validate(false)?;
    Ok((env, ev_opt, true))
}

fn lock_report_findings(rep: &archsig_lang::lock::LockCheckReport) -> Vec<Finding> {
    let mut out = Vec::new();
    for (i, m) in rep.schema_mismatches.iter().enumerate() {
        out.push(Finding {
            id: format!("lock.schema.{i}"),
            kind: FindingKind::Violation,
            severity: Severity::Blocking,
            code: "schema_digest_mismatch".to_owned(),
            title: format!("schema digest mismatch: {m}"),
            detail: WireJson::obj([("schema", WireJson::Str(m.clone()))]),
            locations: Vec::new(),
        });
    }
    for (i, anc) in rep.anchors.iter().enumerate() {
        let (code, sev, title) = match &anc.status {
            AnchorStatus::Fresh => continue,
            AnchorStatus::Unlocked => (
                archsig_ir::DomainFindingCode::UnlockedAnchor,
                Severity::Warning,
                format!("unlocked anchor `{}:{}`", anc.path, anc.range_label),
            ),
            AnchorStatus::LineShifted {
                new_start_line,
                new_end_line,
                ..
            } => (
                archsig_ir::DomainFindingCode::LineShifted,
                Severity::Blocking,
                format!(
                    "anchor `{}:{}` shifted to {new_start_line}-{new_end_line}",
                    anc.path, anc.range_label
                ),
            ),
            AnchorStatus::StaleContent { .. } => (
                archsig_ir::DomainFindingCode::StaleContent,
                Severity::Blocking,
                format!("anchor `{}:{}` content drifted", anc.path, anc.range_label),
            ),
            AnchorStatus::MissingFile => (
                archsig_ir::DomainFindingCode::MissingFile,
                Severity::Blocking,
                format!("anchored file `{}` missing", anc.path),
            ),
        };
        out.push(Finding {
            id: format!("lock.anchor.{i}"),
            kind: FindingKind::Violation,
            severity: sev,
            code: code.as_str().to_owned(),
            title,
            detail: archsig_ir::finding_detail::anchor_drift_detail(
                &anc.path,
                &anc.range_label,
                Some(&anc.origin_id),
            ),
            locations: Vec::new(),
        });
    }
    for (i, (p, rng)) in rep.stale_lock_only_anchors.iter().enumerate() {
        out.push(Finding {
            id: format!("lock.orphan.{i}"),
            kind: FindingKind::Violation,
            severity: Severity::Blocking,
            code: "orphaned_lock_anchor".to_owned(),
            title: format!("orphaned anchor `{p}:{rng}` in `archsig.lock`"),
            detail: archsig_ir::finding_detail::anchor_drift_detail(p, rng, None),
            locations: Vec::new(),
        });
    }
    out
}
