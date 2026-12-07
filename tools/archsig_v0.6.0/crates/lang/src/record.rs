//! `archsig record` による型安全・原子的 `.archmap` 追記と `.archsig/write.lock` 排他制御（`inputs.md §4.3`）。

use crate::ast::archmap::{
    ArchMapFile, ArchMapItem, BranchDecl, CandidateDecl, InterpretationDecl, OriginDecl,
    OriginMode, RemoveDecl, SnapshotDecl, SnapshotItem, SourceAnchor, SubjectDecl, TraceDecl,
    TraceEntry, UpdateDecl,
};
use crate::ast::types::TypeRef;
use crate::check::{check_bundle, resolve_rel_path, resolve_ws_root};
use crate::error::{LangError, LangResult};
use crate::fmt::archmap::format_archmap_file;
use crate::lock::{
    AnchorStatus, build_full_lock, check_lock_with_root, compute_anchor_entry,
    compute_schema_lock_entries, read_no_symlink, reject_symlink_if_exists, reject_symlink_rel,
    write_atomic_no_symlink_opts, write_lock_atomic_opts,
};
use crate::parser::archmap::parse_archmap_file;
use crate::parser::law::parse_law_file;
use crate::parser::lock::parse_lock_file;
use crate::parser::schema::parse_schema_file;
use crate::parser::workspace::parse_workspace_file;
use crate::span::{SourceFile, Span};
use std::fs::{self, OpenOptions};
use std::io::Write as _;
use std::path::{Path, PathBuf};

#[derive(Clone, Debug)]
pub enum RecordAction {
    AddOrigin(OriginDecl),
    UpsertSubject {
        snapshot_id: String,
        subject: SubjectDecl,
    },
    UpdateSubject {
        snapshot_id: String,
        update: UpdateDecl,
    },
    RemoveItem {
        snapshot_id: String,
        remove: RemoveDecl,
    },
    AddCandidate {
        snapshot_id: String,
        candidate: CandidateDecl,
    },
    AddInterpretationBranch {
        interp_id: String,
        on_snapshot: String,
        branch: BranchDecl,
    },
    AddTraceEntry {
        trace_id: String,
        on_types: Vec<TypeRef>,
        subject: Option<String>,
        observing: crate::ast::types::TypeExpr,
        by_origin: String,
        entry: TraceEntry,
    },
    EnsureSnapshot {
        snapshot_id: String,
        extends: Option<String>,
        by_origin: String,
    },
}

#[derive(Clone, Debug)]
pub struct RecordRequest {
    pub module_name: String,
    pub new_origin: Option<OriginDecl>,
    pub action: Option<RecordAction>,
}

/// CLI 向け複数アクション一括記録要求（モジュール自動解決・同一 origin 再利用対応）。
#[derive(Clone, Debug)]
pub struct RecordBatchRequest {
    pub module_name: Option<String>,
    pub new_origin: Option<OriginDecl>,
    pub reuse_origin_if_identical: bool,
    pub actions: Vec<RecordAction>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordWarning {
    pub path: String,
    pub range_label: String,
    pub status: AnchorStatus,
    pub message: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordOutcome {
    pub map_path: PathBuf,
    pub warnings: Vec<RecordWarning>,
}

pub struct WriteLockGuard {
    path: PathBuf,
}

impl WriteLockGuard {
    pub fn acquire(root_dir: &Path) -> LangResult<Self> {
        let lock_dir = root_dir.join(".archsig");
        reject_symlink_if_exists(&lock_dir)?;
        fs::create_dir_all(&lock_dir).map_err(|e| {
            LangError::error(
                "io_write_failed",
                format!("failed to create `{}`: {e}", lock_dir.display()),
            )
        })?;
        reject_symlink_if_exists(&lock_dir)?;
        let lock_path = lock_dir.join("write.lock");
        reject_symlink_if_exists(&lock_path)?;
        let mut f = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&lock_path)
            .map_err(|e| {
                LangError::error(
                    "write_lock_busy",
                    format!("failed to acquire `{}`: {e}", lock_path.display()),
                )
            })?;
        let _ = writeln!(f, "pid={}", std::process::id());
        Ok(Self { path: lock_path })
    }
}

impl Drop for WriteLockGuard {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.path);
    }
}

/// ワークスペースの指定 `.archmap` に対して型検査済み・原子的に追記し、`archsig.lock` を安全更新する。
pub fn record_fact(
    workspace_path: &Path,
    map_rel_path: &str,
    req: RecordRequest,
) -> LangResult<RecordOutcome> {
    record_batch_opts(
        workspace_path,
        map_rel_path,
        RecordBatchRequest {
            module_name: Some(req.module_name),
            new_origin: req.new_origin,
            reuse_origin_if_identical: false,
            actions: req.action.into_iter().collect(),
        },
        None,
        false,
    )
}

/// 複数アクションを一括で型検査済み・原子的に `.archmap` / `archsig.lock` へ反映する。
pub fn record_batch_opts(
    workspace_path: &Path,
    map_rel_path: &str,
    req: RecordBatchRequest,
    root_override: Option<&Path>,
    no_fsync: bool,
) -> LangResult<RecordOutcome> {
    let ws_dir = workspace_path.parent().unwrap_or_else(|| Path::new("."));
    let ws_text = read_no_symlink(workspace_path)?;
    let ws_src = SourceFile::new(0, workspace_path.display().to_string(), ws_text);
    let ws_ast = parse_workspace_file(&ws_src)?;
    let root_dir = match root_override {
        Some(r) => r.to_path_buf(),
        None => resolve_ws_root(ws_dir, &ws_ast.root)?,
    };

    let _guard = WriteLockGuard::acquire(ws_dir)?;

    let target_map_rel = normalize_rel_match(map_rel_path);
    if !ws_ast
        .maps
        .iter()
        .any(|m| normalize_rel_match(m) == target_map_rel)
    {
        return Err(LangError::invalid(
            "unknown_archmap_path",
            format!("map `{map_rel_path}` is not listed in `archsig.workspace`"),
        ));
    }

    let mut files = vec![ws_src];
    let mut schema_asts = Vec::with_capacity(ws_ast.schemas.len());
    for rel in &ws_ast.schemas {
        let p = resolve_rel_path(ws_dir, rel)?;
        reject_symlink_rel(ws_dir, rel)?;
        let src = SourceFile::new(files.len(), p.display().to_string(), read_no_symlink(&p)?);
        schema_asts.push(parse_schema_file(&src)?);
        files.push(src);
    }
    let mut law_asts = Vec::with_capacity(ws_ast.laws.len());
    for rel in &ws_ast.laws {
        let p = resolve_rel_path(ws_dir, rel)?;
        reject_symlink_rel(ws_dir, rel)?;
        let src = SourceFile::new(files.len(), p.display().to_string(), read_no_symlink(&p)?);
        law_asts.push(parse_law_file(&src)?);
        files.push(src);
    }

    let mut map_asts = Vec::with_capacity(ws_ast.maps.len());
    let mut target_idx = None;
    for (idx, rel) in ws_ast.maps.iter().enumerate() {
        let p = resolve_rel_path(ws_dir, rel)?;
        reject_symlink_rel(ws_dir, rel)?;
        let src = SourceFile::new(files.len(), p.display().to_string(), read_no_symlink(&p)?);
        map_asts.push(parse_archmap_file(&src)?);
        files.push(src);
        if normalize_rel_match(rel) == target_map_rel {
            target_idx = Some(idx);
        }
    }
    let target_idx = target_idx.ok_or_else(|| {
        LangError::invalid(
            "unknown_map",
            format!("map `{target_map_rel}` not found in workspace"),
        )
    })?;

    let lock_path = ws_dir.join("archsig.lock");
    let lock_ast = if lock_path.exists() {
        let text = read_no_symlink(&lock_path)?;
        let src = SourceFile::new(files.len(), lock_path.display().to_string(), text);
        let parsed = parse_lock_file(&src)?;
        files.push(src);
        Some(parsed)
    } else {
        None
    };

    // 新規アンカーの実ファイル・行範囲を先行検証。
    // 再利用される既存 origin および既に別内容でロック済みのアンカーは新規追記対象から外して保護する。
    let mut validated_anchors: Vec<SourceAnchor> = Vec::new();
    let mut new_anchors: Vec<SourceAnchor> = Vec::new();
    if let Some(orig) = &req.new_origin {
        let reused = req.reuse_origin_if_identical
            && target_has_identical_origin(&map_asts[target_idx], req.module_name.as_deref(), orig);
        validate_origin_anchor(&root_dir, orig, &mut validated_anchors)?;
        if !reused && let Some(anc) = &orig.anchor {
            new_anchors.push(anc.clone());
        }
    }
    for act in &req.actions {
        if let RecordAction::AddOrigin(orig) = act {
            validate_origin_anchor(&root_dir, orig, &mut validated_anchors)?;
            if let Some(anc) = &orig.anchor {
                new_anchors.push(anc.clone());
            }
        }
    }
    let mut new_lock_entries = Vec::new();
    for anc in &new_anchors {
        let (fdig, fbytes, lentry) = compute_anchor_entry(&root_dir, anc)?;
        let conflicts_locked = lock_ast.as_ref().is_some_and(|lf| {
            lf.sources.iter().any(|s| {
                s.path == anc.path
                    && s.anchors.iter().any(|old| {
                        old.range_label == lentry.range_label
                            && old.excerpt_digest != lentry.excerpt_digest
                    })
            })
        });
        if !conflicts_locked {
            new_lock_entries.push((anc.path.clone(), fdig, fbytes, lentry));
        }
    }

    // AST へ変更を適用し、フォーマット後の再パースで型・仕様検査を通す
    apply_record_batch_to_file(&mut map_asts[target_idx], req)?;
    let formatted_map = format_archmap_file(&map_asts[target_idx]);
    let target_map_path = resolve_rel_path(ws_dir, &ws_ast.maps[target_idx])?;
    let reparsed_src = SourceFile::new(
        files.len(),
        target_map_path.display().to_string(),
        formatted_map.clone(),
    );
    map_asts[target_idx] = parse_archmap_file(&reparsed_src)?;
    files.push(reparsed_src);

    let updated_bundle = check_bundle(
        files,
        &ws_ast,
        &schema_asts,
        &law_asts,
        &map_asts,
        lock_ast.clone(),
    )?;

    // 既存ロック済みアンカーのドリフト警告を収集（値は決して上書きしない）
    let mut warnings = Vec::new();
    if lock_ast.is_some() {
        let rep = check_lock_with_root(&root_dir, &updated_bundle)?;
        for entry in rep.anchors {
            let is_newly_added = new_lock_entries
                .iter()
                .any(|(p, _, _, le)| p == &entry.path && le.range_label == entry.range_label);
            if is_newly_added {
                continue;
            }
            match &entry.status {
                AnchorStatus::LineShifted {
                    new_start_line,
                    new_end_line,
                    ..
                } => warnings.push(RecordWarning {
                    path: entry.path.clone(),
                    range_label: entry.range_label.clone(),
                    status: entry.status.clone(),
                    message: format!(
                        "existing anchor `{}:{}` shifted to `{new_start_line}-{new_end_line}`; locked digest preserved (run `archsig lock --relocate` or `archsig status`)",
                        entry.path, entry.range_label
                    ),
                }),
                AnchorStatus::StaleContent { .. } | AnchorStatus::MissingFile => {
                    warnings.push(RecordWarning {
                        path: entry.path.clone(),
                        range_label: entry.range_label.clone(),
                        status: entry.status.clone(),
                        message: format!(
                            "existing anchor `{}:{}` drifted ({:?}); locked digest preserved (run `archsig status` or `archsig lock --rehash`)",
                            entry.path, entry.range_label, entry.status
                        ),
                    });
                }
                AnchorStatus::Fresh | AnchorStatus::Unlocked => {}
            }
        }
    }

    // `.archmap` と `archsig.lock` の更新内容をすべてメモリ上で構築・検証してから原子書込みする
    let next_lock_opt = if !new_lock_entries.is_empty() || lock_ast.is_none() {
        let mut next_lock = if let Some(mut existing) = lock_ast {
            let computed_schemas = compute_schema_lock_entries(&updated_bundle.schemas);
            for s in computed_schemas {
                if !existing.schemas.iter().any(|es| es.name == s.name) {
                    existing.schemas.push(s);
                }
            }
            existing.schemas.sort_by(|a, b| a.name.cmp(&b.name));
            for (path, fdig, fbytes, lentry) in new_lock_entries {
                if let Some(src_entry) = existing.sources.iter_mut().find(|s| s.path == path) {
                    let already_exists = src_entry
                        .anchors
                        .iter()
                        .any(|a| a.range_label == lentry.range_label);
                    if !already_exists {
                        src_entry.anchors.push(lentry);
                        src_entry
                            .anchors
                            .sort_by(|a, b| a.range_label.cmp(&b.range_label));
                    }
                    if src_entry.anchors.len() <= 1 && !already_exists {
                        src_entry.digest = fdig;
                        src_entry.bytes = fbytes;
                    }
                } else {
                    existing.sources.push(crate::ast::lock::LockSourceEntry {
                        path,
                        digest: fdig,
                        bytes: fbytes,
                        anchors: vec![lentry],
                        span: Span::new(0, 0, 0),
                    });
                    existing.sources.sort_by(|a, b| a.path.cmp(&b.path));
                }
            }
            existing
        } else {
            build_full_lock(&root_dir, &updated_bundle)?
        };
        if next_lock.version == 0 {
            next_lock.version = 1;
        }
        Some(next_lock)
    } else {
        None
    };

    reject_symlink_rel(ws_dir, &ws_ast.maps[target_idx])?;
    if next_lock_opt.is_some() {
        reject_symlink_if_exists(&lock_path)?;
    }
    write_atomic_no_symlink_opts(&target_map_path, formatted_map.as_bytes(), no_fsync)?;
    if let Some(next_lock) = &next_lock_opt {
        write_lock_atomic_opts(&lock_path, next_lock, no_fsync)?;
    }

    Ok(RecordOutcome {
        map_path: target_map_path,
        warnings,
    })
}

fn validate_origin_anchor(
    root_dir: &Path,
    orig: &OriginDecl,
    out_anchors: &mut Vec<SourceAnchor>,
) -> LangResult<()> {
    match orig.mode {
        OriginMode::Observed => {
            let Some(anc) = &orig.anchor else {
                return Err(LangError::invalid(
                    "observed_requires_anchor",
                    format!(
                        "`observed` origin `{}` requires `@ \"path:L1-L2\"`",
                        orig.id
                    ),
                ));
            };
            let _ = compute_anchor_entry(root_dir, anc)?;
            out_anchors.push(anc.clone());
        }
        OriginMode::Proposed | OriginMode::Specification => {
            let has_note = orig.note.as_ref().is_some_and(|n| !n.trim().is_empty());
            if orig.anchor.is_none() && !has_note {
                return Err(LangError::invalid(
                    "origin_requires_anchor_or_note",
                    format!(
                        "`{}` origin `{}` requires anchor or non-empty `note`",
                        orig.mode.as_str(),
                        orig.id
                    ),
                ));
            }
            if let Some(anc) = &orig.anchor {
                let _ = compute_anchor_entry(root_dir, anc)?;
                out_anchors.push(anc.clone());
            }
        }
    }
    Ok(())
}

fn apply_record_batch_to_file(file: &mut ArchMapFile, req: RecordBatchRequest) -> LangResult<()> {
    let module = match req.module_name.as_deref() {
        Some(name) => file
            .modules
            .iter_mut()
            .find(|m| m.name == name)
            .ok_or_else(|| {
                LangError::invalid(
                    "unknown_archmap_module",
                    format!("archmap module `{name}` not found"),
                )
            })?,
        None => {
            if file.modules.len() != 1 {
                return Err(LangError::usage(
                    "ambiguous_archmap_module",
                    format!(
                        "archmap file contains {} modules; specify module explicitly",
                        file.modules.len()
                    ),
                ));
            }
            &mut file.modules[0]
        }
    };

    if let Some(orig) = req.new_origin {
        insert_origin_before_snapshots(&mut module.items, orig, req.reuse_origin_if_identical)?;
    }

    for action in req.actions {
        apply_single_action(module, action)?;
    }
    Ok(())
}

fn apply_single_action(
    module: &mut crate::ast::archmap::ArchMapModule,
    action: RecordAction,
) -> LangResult<()> {
    match action {
        RecordAction::AddOrigin(orig) => {
            insert_origin_before_snapshots(&mut module.items, orig, false)?;
        }
        RecordAction::EnsureSnapshot {
            snapshot_id,
            extends,
            by_origin,
        } => {
            if let Some(existing) = module.items.iter().find_map(|it| match it {
                ArchMapItem::Snapshot(s) if s.id == snapshot_id => Some(s),
                _ => None,
            }) {
                if extends.is_some() && existing.extends != extends {
                    return Err(LangError::invalid(
                        "snapshot_extends_conflict",
                        format!(
                            "snapshot `{snapshot_id}` already exists with extends `{:?}` (requested `{:?}`)",
                            existing.extends, extends
                        ),
                    ));
                }
            } else {
                module.items.push(ArchMapItem::Snapshot(SnapshotDecl {
                    doc_comments: Vec::new(),
                    id: snapshot_id,
                    extends,
                    by_origin,
                    items: Vec::new(),
                    span: Span::new(0, 0, 0),
                }));
            }
        }
        RecordAction::UpsertSubject {
            snapshot_id,
            subject,
        } => {
            let snap = find_snapshot_mut(&mut module.items, &snapshot_id)?;
            snap.items.push(SnapshotItem::Subject(subject));
        }
        RecordAction::UpdateSubject {
            snapshot_id,
            update,
        } => {
            let snap = find_snapshot_mut(&mut module.items, &snapshot_id)?;
            snap.items.push(SnapshotItem::Update(update));
        }
        RecordAction::RemoveItem {
            snapshot_id,
            remove,
        } => {
            let snap = find_snapshot_mut(&mut module.items, &snapshot_id)?;
            snap.items.push(SnapshotItem::Remove(remove));
        }
        RecordAction::AddCandidate {
            snapshot_id,
            candidate,
        } => {
            let snap = find_snapshot_mut(&mut module.items, &snapshot_id)?;
            snap.items.push(SnapshotItem::Candidate(candidate));
        }
        RecordAction::AddInterpretationBranch {
            interp_id,
            on_snapshot,
            branch,
        } => {
            if let Some(it) = module.items.iter_mut().find_map(|it| match it {
                ArchMapItem::Interpretation(decl) if decl.id == interp_id => Some(decl),
                _ => None,
            }) {
                it.branches.push(branch);
            } else {
                module
                    .items
                    .push(ArchMapItem::Interpretation(InterpretationDecl {
                        doc_comments: Vec::new(),
                        id: interp_id,
                        on_snapshot,
                        branches: vec![branch],
                        span: Span::new(0, 0, 0),
                    }));
            }
        }
        RecordAction::AddTraceEntry {
            trace_id,
            on_types,
            subject,
            observing,
            by_origin,
            entry,
        } => {
            if let Some(tr) = module.items.iter_mut().find_map(|it| match it {
                ArchMapItem::Trace(decl) if decl.id == trace_id => Some(decl),
                _ => None,
            }) {
                tr.entries.push(entry);
            } else {
                module.items.push(ArchMapItem::Trace(TraceDecl {
                    doc_comments: Vec::new(),
                    id: trace_id,
                    on_types,
                    subject,
                    observing,
                    by_origin,
                    entries: vec![entry],
                    span: Span::new(0, 0, 0),
                }));
            }
        }
    }
    Ok(())
}

fn target_has_identical_origin(
    file: &ArchMapFile,
    module_name: Option<&str>,
    orig: &OriginDecl,
) -> bool {
    let target_mod = match module_name {
        Some(name) => file.modules.iter().find(|m| m.name == name),
        None if file.modules.len() == 1 => file.modules.first(),
        None => None,
    };
    let Some(m) = target_mod else {
        return false;
    };
    m.items.iter().any(|it| match it {
        ArchMapItem::Origin(existing) if existing.id == orig.id => {
            origin_decl_identical(existing, orig)
        }
        _ => false,
    })
}

fn origin_decl_identical(existing: &OriginDecl, orig: &OriginDecl) -> bool {
    let anchor_same =
        existing.anchor.as_ref().map(|a| &a.raw) == orig.anchor.as_ref().map(|a| &a.raw);
    let note_same = existing.note.as_deref().unwrap_or("") == orig.note.as_deref().unwrap_or("");
    existing.mode == orig.mode && existing.kind == orig.kind && anchor_same && note_same
}

fn insert_origin_before_snapshots(
    items: &mut Vec<ArchMapItem>,
    orig: OriginDecl,
    reuse_if_identical: bool,
) -> LangResult<()> {
    if let Some(existing) = items.iter().find_map(|it| match it {
        ArchMapItem::Origin(o) if o.id == orig.id => Some(o),
        _ => None,
    }) {
        if reuse_if_identical && origin_decl_identical(existing, &orig) {
            return Ok(());
        }
        return Err(LangError::invalid(
            "duplicate_origin",
            format!("origin `{}` already exists", orig.id),
        ));
    }
    let pos = items
        .iter()
        .position(|it| !matches!(it, ArchMapItem::Origin(_)))
        .unwrap_or(items.len());
    items.insert(pos, ArchMapItem::Origin(orig));
    Ok(())
}

fn find_snapshot_mut<'a>(
    items: &'a mut [ArchMapItem],
    snapshot_id: &str,
) -> LangResult<&'a mut SnapshotDecl> {
    items
        .iter_mut()
        .find_map(|it| match it {
            ArchMapItem::Snapshot(s) if s.id == snapshot_id => Some(s),
            _ => None,
        })
        .ok_or_else(|| {
            LangError::invalid(
                "unknown_snapshot",
                format!("snapshot `{snapshot_id}` not found"),
            )
        })
}

fn normalize_rel_match(p: &str) -> String {
    p.strip_prefix("./").unwrap_or(p).to_owned()
}
