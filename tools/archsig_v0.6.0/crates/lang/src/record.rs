//! `archsig record` による型安全・原子的 `.archmap` 追記と `.archsig/write.lock` 排他制御（`inputs.md §4.3`）。

use crate::ast::archmap::{
    ArchMapFile, ArchMapItem, BranchDecl, CandidateDecl, CompleteDecl, InterpretationDecl,
    OriginDecl, RemoveDecl, SnapshotDecl, SnapshotItem, SourceAnchor, SubjectDecl, TraceDecl,
    TraceEntry, UpdateDecl,
};
use crate::ast::types::TypeRef;
use crate::check::{check_bundle, resolve_rel_path, resolve_ws_root};
use crate::error::{LangError, LangResult};
use crate::fmt::archmap::format_archmap_file;
use crate::lock::{
    AnchorStatus, build_full_lock_with_cache, check_lock_with_root_opts,
    compute_anchor_entry_cached, compute_schema_lock_entries, read_bounded_opt_no_symlink,
    reject_symlink_if_exists, reject_symlink_rel, write_atomic_no_symlink_opts,
    write_lock_atomic_opts,
};
use crate::parser::archmap::parse_archmap_file;
use crate::parser::law::parse_law_file;
use crate::parser::lock::parse_lock_file;
use crate::parser::schema::parse_schema_file;
use crate::parser::workspace::parse_workspace_file;
use crate::source_cache::SourceFileCache;
use crate::span::{SourceFile, Span};
use archsig_common::fs::{self as cfs, FsErrorKind};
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
        anchor: Option<SourceAnchor>,
        entry: TraceEntry,
    },
    EnsureSnapshot {
        snapshot_id: String,
        extends: Option<String>,
        by_origin: String,
    },
    AddComplete {
        snapshot_id: String,
        complete: CompleteDecl,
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
    pub max_file_bytes: Option<u64>,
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

pub struct WriteLockGuard(#[allow(dead_code)] cfs::WriteLockGuard);

impl WriteLockGuard {
    pub fn acquire(root_dir: &Path) -> LangResult<Self> {
        cfs::WriteLockGuard::acquire(root_dir)
            .map(Self)
            .map_err(|e| {
                let err = match e.kind {
                    FsErrorKind::SymlinkRejected => {
                        LangError::invalid("symlink_forbidden", e.message)
                    }
                    FsErrorKind::WriteLockBusy => LangError::error("write_lock_busy", e.message),
                    _ => LangError::error("io_write_failed", e.message),
                };
                if let Some(path) = e.path {
                    err.with_path(path)
                } else {
                    err
                }
            })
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
            max_file_bytes: None,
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
    let max_bytes = req.max_file_bytes;
    let ws_dir = workspace_path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let _guard = WriteLockGuard::acquire(ws_dir)?;
    let ws_text = read_bounded_opt_no_symlink(workspace_path, max_bytes)?;
    let ws_src = SourceFile::new(0, workspace_path.display().to_string(), ws_text);
    let ws_ast = parse_workspace_file(&ws_src)?;
    let root_dir = match root_override {
        Some(r) => r.to_path_buf(),
        None => resolve_ws_root(ws_dir, &ws_ast.root)?,
    };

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
        let src = SourceFile::new(
            files.len(),
            p.display().to_string(),
            read_bounded_opt_no_symlink(&p, max_bytes)?,
        );
        schema_asts.push(parse_schema_file(&src)?);
        files.push(src);
    }
    let mut law_asts = Vec::with_capacity(ws_ast.laws.len());
    for rel in &ws_ast.laws {
        let p = resolve_rel_path(ws_dir, rel)?;
        reject_symlink_rel(ws_dir, rel)?;
        let src = SourceFile::new(
            files.len(),
            p.display().to_string(),
            read_bounded_opt_no_symlink(&p, max_bytes)?,
        );
        law_asts.push(parse_law_file(&src)?);
        files.push(src);
    }

    let mut map_asts = Vec::with_capacity(ws_ast.maps.len());
    let mut target_idx = None;
    for (idx, rel) in ws_ast.maps.iter().enumerate() {
        let p = resolve_rel_path(ws_dir, rel)?;
        reject_symlink_rel(ws_dir, rel)?;
        let src = SourceFile::new(
            files.len(),
            p.display().to_string(),
            read_bounded_opt_no_symlink(&p, max_bytes)?,
        );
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
        let text = read_bounded_opt_no_symlink(&lock_path, max_bytes)?;
        let src = SourceFile::new(files.len(), lock_path.display().to_string(), text);
        let parsed = parse_lock_file(&src)?;
        files.push(src);
        Some(parsed)
    } else {
        None
    };

    let mut source_cache = SourceFileCache::for_limit(max_bytes);

    // 新規アンカーの実ファイル・行範囲を先行検証。
    // 再利用される既存 origin および既に別内容でロック済みのアンカーは新規追記対象から外して保護する。
    let mut action_anchors: Vec<SourceAnchor> = Vec::new();
    let mut new_anchors: Vec<SourceAnchor> = Vec::new();
    let mut seen_new_anchor_keys: std::collections::BTreeSet<(String, String)> =
        std::collections::BTreeSet::new();
    let mut push_new_anchor = |anc: &SourceAnchor| {
        let label = match (anc.line_start, anc.line_end) {
            (Some(s), Some(e)) => format!("{s}-{e}"),
            (Some(s), None) => format!("{s}-{s}"),
            (None, _) => "file".to_owned(),
        };
        if seen_new_anchor_keys.insert((anc.path.clone(), label)) {
            new_anchors.push(anc.clone());
        }
    };
    if let Some(orig) = &req.new_origin {
        let reused = req.reuse_origin_if_identical
            && target_has_identical_origin(&map_asts[target_idx], req.module_name.as_deref(), orig);
        if let Some(anc) = &orig.anchor {
            let _ = compute_anchor_entry_cached(&root_dir, anc, &mut source_cache)?;
            if !reused {
                push_new_anchor(anc);
            }
        }
    }
    for act in &req.actions {
        collect_action_anchors(act, &mut action_anchors);
        if let RecordAction::AddOrigin(orig) = act {
            let reused = target_has_identical_origin(
                &map_asts[target_idx],
                req.module_name.as_deref(),
                orig,
            );
            if let Some(anc) = &orig.anchor {
                let _ = compute_anchor_entry_cached(&root_dir, anc, &mut source_cache)?;
                if !reused {
                    push_new_anchor(anc);
                }
            }
        }
    }
    for anc in &action_anchors {
        let _ = compute_anchor_entry_cached(&root_dir, anc, &mut source_cache)?;
        push_new_anchor(anc);
    }
    let mut new_lock_entries = Vec::new();
    for anc in &new_anchors {
        let (fdig, fbytes, lentry) =
            compute_anchor_entry_cached(&root_dir, anc, &mut source_cache)?;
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

    let mut existing_snap_subjects = collect_existing_snap_subjects(&map_asts);
    // AST へ変更を適用し、フォーマット後の再パースで型・仕様検査を通す
    apply_record_batch_to_file(&mut map_asts[target_idx], req, &mut existing_snap_subjects)?;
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
        let rep = check_lock_with_root_opts(
            &root_dir,
            &updated_bundle,
            crate::lock::LockCheckMode::Full,
            &mut source_cache,
        )?;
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
                AnchorStatus::StaleContent { .. } => {
                    warnings.push(RecordWarning {
                        path: entry.path.clone(),
                        range_label: entry.range_label.clone(),
                        status: entry.status.clone(),
                        message: format!(
                            "existing anchor `{}:{}` drifted ({}); locked digest preserved (run `archsig status` or `archsig lock --rehash --anchor {}:{}`)",
                            entry.path,
                            entry.range_label,
                            entry.status.human_label(),
                            entry.path,
                            entry.range_label
                        ),
                    });
                }
                AnchorStatus::MissingFile => {
                    warnings.push(RecordWarning {
                        path: entry.path.clone(),
                        range_label: entry.range_label.clone(),
                        status: entry.status.clone(),
                        message: format!(
                            "existing anchor `{}:{}` drifted ({}); locked digest preserved (restore missing file or run `archsig status`)",
                            entry.path,
                            entry.range_label,
                            entry.status.human_label()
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
            build_full_lock_with_cache(&root_dir, &updated_bundle, &mut source_cache)?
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

fn collect_action_anchors(act: &RecordAction, out: &mut Vec<SourceAnchor>) {
    match act {
        RecordAction::AddOrigin(_)
        | RecordAction::EnsureSnapshot { .. }
        | RecordAction::RemoveItem { .. } => {}
        RecordAction::UpsertSubject { subject, .. } => {
            if let Some(a) = &subject.anchor {
                out.push(a.clone());
            }
            for fa in &subject.assigns {
                if let Some(a) = &fa.anchor {
                    out.push(a.clone());
                }
            }
        }
        RecordAction::UpdateSubject { update, .. } => {
            if let Some(a) = &update.anchor {
                out.push(a.clone());
            }
            for fa in &update.assigns {
                if let Some(a) = &fa.anchor {
                    out.push(a.clone());
                }
            }
        }
        RecordAction::AddCandidate { candidate, .. } => match candidate {
            CandidateDecl::Field { anchor, .. } | CandidateDecl::Alias { anchor, .. } => {
                if let Some(a) = anchor {
                    out.push(a.clone());
                }
            }
        },
        RecordAction::AddInterpretationBranch { branch, .. } => {
            if let Some(a) = &branch.anchor {
                out.push(a.clone());
            }
            for ba in &branch.assigns {
                if let Some(a) = &ba.anchor {
                    out.push(a.clone());
                }
            }
        }
        RecordAction::AddTraceEntry { anchor, .. } => {
            if let Some(a) = anchor {
                out.push(a.clone());
            }
        }
        RecordAction::AddComplete { complete, .. } => {
            if let Some(a) = &complete.anchor {
                out.push(a.clone());
            }
        }
    }
}

type SnapshotSubjectEntry = Option<(crate::ast::types::TypeRef, Option<String>)>;

type SnapshotSubjectIndex = std::collections::BTreeMap<
    String,
    (
        Option<String>,
        std::collections::BTreeMap<String, SnapshotSubjectEntry>,
    ),
>;

fn collect_existing_snap_subjects(map_asts: &[ArchMapFile]) -> SnapshotSubjectIndex {
    let mut raw: SnapshotSubjectIndex = std::collections::BTreeMap::new();
    for af in map_asts {
        for m in &af.modules {
            for it in &m.items {
                if let ArchMapItem::Snapshot(s) = it {
                    let mut subjs = std::collections::BTreeMap::new();
                    for si in &s.items {
                        match si {
                            SnapshotItem::Subject(sub) => {
                                subjs.insert(
                                    sub.id.clone(),
                                    Some((sub.ty.clone(), sub.owned_by.clone())),
                                );
                            }
                            SnapshotItem::Remove(RemoveDecl::Subject { subject, .. }) => {
                                subjs.insert(subject.clone(), None);
                            }
                            _ => {}
                        }
                    }
                    raw.insert(s.id.clone(), (s.extends.clone(), subjs));
                }
            }
        }
    }
    raw
}

fn find_inherited_subject(
    snap: &SnapshotDecl,
    subj_id: &str,
    existing_snaps: &SnapshotSubjectIndex,
) -> Option<(crate::ast::types::TypeRef, Option<String>)> {
    if let Some((_, own_subjs)) = existing_snaps.get(&snap.id)
        && matches!(own_subjs.get(subj_id), Some(None))
    {
        return None;
    }
    let mut cur_ext = snap.extends.as_deref();
    let mut depth = 0usize;
    while let Some(pid) = cur_ext {
        depth += 1;
        if depth > existing_snaps.len() + 1 {
            break;
        }
        let Some((next_ext, subjs)) = existing_snaps.get(pid) else {
            break;
        };
        if let Some(found) = subjs.get(subj_id) {
            return found.clone();
        }
        cur_ext = next_ext.as_deref();
    }
    None
}

fn type_refs_compatible(a: &crate::ast::types::TypeRef, b: &crate::ast::types::TypeRef) -> bool {
    a.segments == b.segments || a.segments.last() == b.segments.last()
}

fn apply_record_batch_to_file(
    file: &mut ArchMapFile,
    req: RecordBatchRequest,
    existing_snaps: &mut SnapshotSubjectIndex,
) -> LangResult<()> {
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
        apply_single_action(module, action, existing_snaps)?;
    }
    Ok(())
}

fn apply_single_action(
    module: &mut crate::ast::archmap::ArchMapModule,
    action: RecordAction,
    existing_snaps: &mut SnapshotSubjectIndex,
) -> LangResult<()> {
    match action {
        RecordAction::AddOrigin(orig) => {
            insert_origin_before_snapshots(&mut module.items, orig, true)?;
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
                existing_snaps
                    .entry(snapshot_id.clone())
                    .or_insert_with(|| (extends.clone(), std::collections::BTreeMap::new()));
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
            mut subject,
        } => {
            let snap = find_snapshot_mut(&mut module.items, &snapshot_id)?;
            let last_subj_pos = snap.items.iter().rposition(|it| {
                matches!(it, SnapshotItem::Subject(s) if s.id == subject.id)
                    || matches!(
                        it,
                        SnapshotItem::Remove(RemoveDecl::Subject { subject: rem_id, .. })
                            if rem_id == &subject.id
                    )
            });
            let existing_idx = match last_subj_pos {
                Some(idx) if matches!(snap.items[idx], SnapshotItem::Subject(_)) => Some(idx),
                _ => None,
            };
            if let Some(idx) = existing_idx {
                if let SnapshotItem::Subject(existing) = &mut snap.items[idx] {
                    if !type_refs_compatible(&existing.ty, &subject.ty) {
                        return Err(LangError::invalid(
                            "subject_type_mismatch",
                            format!(
                                "subject `{}` already exists with type `{}`, cannot re-record as `{}`",
                                subject.id,
                                existing.ty.joined(),
                                subject.ty.joined()
                            ),
                        ));
                    }
                    if subject.owned_by.is_some() && existing.owned_by != subject.owned_by {
                        return Err(LangError::invalid(
                            "owner_mismatch",
                            format!(
                                "subject `{}` owner `{:?}` conflicts with `{:?}`",
                                subject.id, existing.owned_by, subject.owned_by
                            ),
                        ));
                    }
                    let origin_differs =
                        subject.by_origin.is_some() && existing.by_origin != subject.by_origin;
                    let anchor_differs = subject.anchor.is_some()
                        && existing.anchor.as_ref().map(|a| &a.raw)
                            != subject.anchor.as_ref().map(|a| &a.raw);
                    if subject.assigns.is_empty()
                        && (anchor_differs || (origin_differs && subject.anchor.is_some()))
                    {
                        if !origin_differs
                            && existing.anchor.is_none()
                            && existing.assigns.is_empty()
                        {
                            existing.anchor = subject.anchor.take();
                        } else {
                            return Err(LangError::invalid(
                                "subject_anchor_without_fields",
                                format!(
                                    "cannot attach a new `--at` anchor to existing subject `{}` without `--set` field assignments",
                                    subject.id
                                ),
                            ));
                        }
                    }
                    for mut fa in subject.assigns {
                        if origin_differs && fa.by_origin.is_none() {
                            fa.by_origin = subject.by_origin.clone();
                        }
                        if (anchor_differs || origin_differs) && fa.anchor.is_none() {
                            fa.anchor = subject.anchor.clone();
                        }
                        if let Some(prev) =
                            existing.assigns.iter_mut().find(|a| a.field == fa.field)
                        {
                            *prev = fa;
                        } else {
                            existing.assigns.push(fa);
                        }
                    }
                }
            } else if let Some((anc_ty, anc_owner)) =
                find_inherited_subject(snap, &subject.id, existing_snaps)
            {
                if !type_refs_compatible(&anc_ty, &subject.ty) {
                    return Err(LangError::invalid(
                        "subject_type_mismatch",
                        format!(
                            "subject `{}` inherited with type `{}`, cannot re-record as `{}`",
                            subject.id,
                            anc_ty.joined(),
                            subject.ty.joined()
                        ),
                    ));
                }
                if subject.owned_by.is_some() && anc_owner != subject.owned_by {
                    return Err(LangError::invalid(
                        "owner_mismatch",
                        format!(
                            "subject `{}` inherited owner `{anc_owner:?}` conflicts with `{:?}`",
                            subject.id, subject.owned_by
                        ),
                    ));
                }
                snap.items.push(SnapshotItem::Update(UpdateDecl {
                    subject: subject.id,
                    by_origin: subject.by_origin,
                    anchor: subject.anchor,
                    assigns: subject.assigns,
                    span: subject.span,
                }));
            } else {
                existing_snaps
                    .entry(snapshot_id.clone())
                    .or_insert_with(|| (snap.extends.clone(), std::collections::BTreeMap::new()))
                    .1
                    .insert(
                        subject.id.clone(),
                        Some((subject.ty.clone(), subject.owned_by.clone())),
                    );
                snap.items.push(SnapshotItem::Subject(subject));
            }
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
            let extends = snap.extends.clone();
            if let RemoveDecl::Subject { ref subject, .. } = remove {
                snap.items.push(SnapshotItem::Remove(remove.clone()));
                existing_snaps
                    .entry(snapshot_id)
                    .or_insert_with(|| (extends, std::collections::BTreeMap::new()))
                    .1
                    .insert(subject.clone(), None);
            } else {
                snap.items.push(SnapshotItem::Remove(remove));
            }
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
            anchor,
            entry,
        } => {
            if let Some(tr) = module.items.iter_mut().find_map(|it| match it {
                ArchMapItem::Trace(decl) if decl.id == trace_id => Some(decl),
                _ => None,
            }) {
                if tr.anchor.is_none() {
                    tr.anchor = anchor;
                }
                tr.entries.push(entry);
            } else {
                module.items.push(ArchMapItem::Trace(TraceDecl {
                    doc_comments: Vec::new(),
                    id: trace_id,
                    on_types,
                    subject,
                    observing,
                    by_origin,
                    anchor,
                    entries: vec![entry],
                    span: Span::new(0, 0, 0),
                }));
            }
        }
        RecordAction::AddComplete {
            snapshot_id,
            complete,
        } => {
            let snap = find_snapshot_mut(&mut module.items, &snapshot_id)?;
            snap.items.retain(|it| {
                !matches!(
                    it,
                    SnapshotItem::Complete(existing)
                        if existing.ty.segments == complete.ty.segments
                            && existing.filter_field == complete.filter_field
                            && existing.filter_subject == complete.filter_subject
                )
            });
            snap.items.push(SnapshotItem::Complete(complete));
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
    let anchor_same = match (&existing.anchor, &orig.anchor) {
        (_, None) => true,
        (Some(ea), Some(oa)) => ea.raw == oa.raw,
        (None, Some(_)) => false,
    };
    let note_same = match (&existing.note, &orig.note) {
        (_, None) => true,
        (None, Some(_)) => orig.anchor.is_none(),
        (Some(en), Some(on)) => en == on,
    };
    existing.mode == orig.mode && existing.kind == orig.kind && anchor_same && note_same
}

fn insert_origin_before_snapshots(
    items: &mut Vec<ArchMapItem>,
    orig: OriginDecl,
    reuse_if_identical: bool,
) -> LangResult<()> {
    if let Some(existing) = items.iter_mut().find_map(|it| match it {
        ArchMapItem::Origin(o) if o.id == orig.id => Some(o),
        _ => None,
    }) {
        if reuse_if_identical && origin_decl_identical(existing, &orig) {
            if existing.note.is_none() && orig.note.is_some() {
                existing.note = orig.note;
            }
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
