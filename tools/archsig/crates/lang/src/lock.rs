//! `archsig.lock` 生成・鮮度検証・行移動追従（`--relocate`）・再ハッシュ（`inputs.md §4.1–§4.2`）。

use crate::ast::archmap::{ArchMapFile, ArchMapItem, SourceAnchor};
use crate::ast::lock::{LockAnchorEntry, LockFile, LockSchemaEntry, LockSourceEntry};
use crate::check::{CheckedBundle, resolve_rel_path, resolve_ws_root};
use crate::digest::compute_schema_digests;
use crate::error::{LangError, LangResult};
use crate::fmt::archmap::format_archmap_file;
use crate::fmt::lock::format_lock_file;
use crate::fs_io::{
    read_bounded_opt_no_symlink, read_no_symlink, reject_symlink_if_exists, reject_symlink_rel,
    write_atomic_no_symlink_opts,
};
use crate::parser::archmap::parse_archmap_file;
use crate::parser::lock::parse_lock_file;
use crate::source_cache::SourceFileCache;
use crate::span::SourceFile;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AnchorStatus {
    Fresh,
    LineShifted {
        new_start_line: usize,
        new_end_line: usize,
        new_byte_start: usize,
        new_byte_end: usize,
    },
    StaleContent {
        ambiguous_matches: usize,
    },
    MissingFile,
    Unlocked,
}

impl AnchorStatus {
    pub fn human_label(&self) -> String {
        match self {
            Self::Fresh => "fresh".to_owned(),
            Self::LineShifted {
                new_start_line,
                new_end_line,
                ..
            } => format!("line shifted to {new_start_line}-{new_end_line}"),
            Self::StaleContent {
                ambiguous_matches: 0,
            } => "stale content".to_owned(),
            Self::StaleContent { ambiguous_matches } => {
                format!("stale content (ambiguous_matches={ambiguous_matches})")
            }
            Self::MissingFile => "missing file".to_owned(),
            Self::Unlocked => "unlocked".to_owned(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnchorCheckEntry {
    pub origin_id: String,
    pub path: String,
    pub range_label: String,
    pub line_start: Option<usize>,
    pub line_end: Option<usize>,
    pub status: AnchorStatus,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LockCheckReport {
    pub lock_present: bool,
    pub schema_mismatches: Vec<String>,
    pub source_metadata_mismatches: Vec<String>,
    pub anchors: Vec<AnchorCheckEntry>,
    pub stale_lock_only_anchors: Vec<(String, String)>,
}

impl LockCheckReport {
    pub fn is_all_fresh(&self) -> bool {
        self.lock_present
            && self.schema_mismatches.is_empty()
            && self.source_metadata_mismatches.is_empty()
            && self.stale_lock_only_anchors.is_empty()
            && self
                .anchors
                .iter()
                .all(|a| matches!(a.status, AnchorStatus::Fresh))
    }

    pub fn has_drift_on_locked(&self) -> bool {
        !self.schema_mismatches.is_empty()
            || !self.source_metadata_mismatches.is_empty()
            || !self.stale_lock_only_anchors.is_empty()
            || self.anchors.iter().any(|a| {
                matches!(
                    a.status,
                    AnchorStatus::LineShifted { .. }
                        | AnchorStatus::StaleContent { .. }
                        | AnchorStatus::MissingFile
                )
            })
    }
}

pub(crate) fn anchor_label(anc: &SourceAnchor) -> String {
    match (anc.line_start, anc.line_end) {
        (Some(l1), Some(l2)) => format!("{l1}-{l2}"),
        (Some(l1), None) => format!("{l1}-{l1}"),
        (None, _) => "file".to_owned(),
    }
}

/// ロック検査の厳密モード。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LockCheckMode {
    /// 行移動窓スキャン（`LineShifted` vs `StaleContent` の区別）まで実行する。
    Full,
    /// ドリフト有無の判定のみを行えばよい計算コマンド向け高速パス。
    FastFreshness,
}

/// ワークスペースの `archsig.lock` を読取専用で鮮度検査する。
pub fn check_lock(workspace_path: &Path, bundle: &CheckedBundle) -> LangResult<LockCheckReport> {
    let ws_dir = workspace_path.parent().unwrap_or_else(|| Path::new("."));
    let root_dir = resolve_ws_root(ws_dir, &bundle.workspace.root)?;
    check_lock_with_root(&root_dir, bundle)
}

pub fn check_lock_with_root(
    root_dir: &Path,
    bundle: &CheckedBundle,
) -> LangResult<LockCheckReport> {
    let mut cache = SourceFileCache::default();
    check_lock_with_root_opts(root_dir, bundle, LockCheckMode::Full, &mut cache)
}

pub fn check_lock_with_root_opts(
    root_dir: &Path,
    bundle: &CheckedBundle,
    mode: LockCheckMode,
    cache: &mut SourceFileCache,
) -> LangResult<LockCheckReport> {
    check_lock_with_root_opts_for_snapshot(root_dir, bundle, mode, None, cache)
}

/// 対象スナップショットを指定したロック鮮度検査。
///
/// `target_snapshot` が `Some(snap_id)` かつワークスペース内にそのスナップショットが存在する場合、
/// `snap_id` の有効アンカー（`extends` で継承され上書きされていないアンカーおよび参照 origin を含む）のみを
/// 検査対象とし、上書き済みの旧履歴スナップショット専用アンカーで誤って `lock_stale` にしない。
pub fn check_lock_with_root_opts_for_snapshot(
    root_dir: &Path,
    bundle: &CheckedBundle,
    mode: LockCheckMode,
    target_snapshot: Option<&str>,
    cache: &mut SourceFileCache,
) -> LangResult<LockCheckReport> {
    let digests = compute_schema_digests(&bundle.schemas);
    let lock_opt = &bundle.lock;

    let mut schema_mismatches = Vec::new();
    if let Some(lock) = lock_opt {
        let lock_schemas: BTreeMap<&str, &LockSchemaEntry> =
            lock.schemas.iter().map(|s| (s.name.as_str(), s)).collect();
        for (name, dig) in &digests {
            let ver = bundle.schemas.schemas[name].version;
            match lock_schemas.get(name.as_str()) {
                Some(e) if e.version == ver && &e.digest == dig => {}
                _ => schema_mismatches.push(name.clone()),
            }
        }
        for s in &lock.schemas {
            if !digests.contains_key(&s.name) {
                schema_mismatches.push(s.name.clone());
            }
        }
    }

    let lock_map = index_lock_anchors(lock_opt.as_ref());
    let scoped_snap = target_snapshot.filter(|s| bundle.archmap.snapshots.contains_key(*s));
    let origins = match scoped_snap {
        Some(snap_id) => collect_anchors_for_snapshot(root_dir, bundle, snap_id)?,
        None => collect_all_anchors(root_dir, bundle)?,
    };

    let mut anchors = Vec::new();
    let mut seen_lock_keys = BTreeSet::new();
    let mut active_paths = BTreeSet::new();
    for (origin_id, anc) in origins {
        let label = anchor_label(&anc);
        let key = (anc.path.clone(), label.clone());
        active_paths.insert(anc.path.clone());
        let locked = lock_map.get(&key).copied();
        if locked.is_some() {
            seen_lock_keys.insert(key.clone());
        }
        let status = classify_anchor(root_dir, &anc, locked, mode, cache)?;
        anchors.push(AnchorCheckEntry {
            origin_id,
            path: anc.path,
            range_label: label,
            line_start: anc.line_start,
            line_end: anc.line_end,
            status,
        });
    }

    if scoped_snap.is_some() {
        // 履歴スナップショット専用のロックエントリを孤立扱いしないよう、全アンカーのキーも記録する。
        for (_, anc) in collect_all_anchors(root_dir, bundle)? {
            let key = (anc.path.clone(), anchor_label(&anc));
            if lock_map.contains_key(&key) {
                seen_lock_keys.insert(key);
            }
        }
    }

    let mut source_metadata_mismatches = Vec::new();
    if let Some(lock) = lock_opt {
        for src in &lock.sources {
            if scoped_snap.is_some() && !active_paths.contains(&src.path) {
                continue;
            }
            if let Some(cached) = cache.get_or_load_opt(root_dir, &src.path)?
                && (cached.file_digest != src.digest || cached.file_bytes != src.bytes)
            {
                source_metadata_mismatches.push(src.path.clone());
            }
        }
    }

    let mut stale_lock_only_anchors = Vec::new();
    for key in lock_map.keys() {
        if !seen_lock_keys.contains(key) {
            stale_lock_only_anchors.push(key.clone());
        }
    }

    Ok(LockCheckReport {
        lock_present: lock_opt.is_some(),
        schema_mismatches,
        source_metadata_mismatches,
        anchors,
        stale_lock_only_anchors,
    })
}

/// `--locked` モード検証: 未ロック・1 バイトでも鮮度不一致・スキーマ差分があれば exit `65` (`lock_stale`)。
pub fn verify_locked(workspace_path: &Path, bundle: &CheckedBundle) -> LangResult<()> {
    let ws_dir = workspace_path.parent().unwrap_or_else(|| Path::new("."));
    let root_dir = resolve_ws_root(ws_dir, &bundle.workspace.root)?;
    verify_locked_with_root(&root_dir, bundle)
}

/// 既存の `LockCheckReport` に対して `--locked` 鮮度要件を検証する。
pub fn verify_locked_report(report: &LockCheckReport) -> LangResult<()> {
    if !report.lock_present {
        return Err(LangError::invalid(
            "lock_stale",
            "`--locked` requires an existing `archsig.lock`",
        )
        .with_path("archsig.lock"));
    }
    if !report.schema_mismatches.is_empty() {
        return Err(LangError::invalid(
            "lock_stale",
            format!(
                "schema digest mismatch under `--locked`: {}",
                report.schema_mismatches.join(", ")
            ),
        )
        .with_path("archsig.lock"));
    }
    if let Some(bad) = report
        .anchors
        .iter()
        .find(|a| !matches!(a.status, AnchorStatus::Fresh))
    {
        return Err(LangError::invalid(
            "lock_stale",
            format!(
                "source anchor `{}:{}` is not fresh ({})",
                bad.path,
                bad.range_label,
                bad.status.human_label()
            ),
        )
        .with_path(&bad.path));
    }
    if let Some(path) = report.source_metadata_mismatches.first() {
        return Err(LangError::invalid(
            "lock_stale",
            format!("source file metadata (digest/bytes) mismatch for `{path}` under `--locked`"),
        )
        .with_path(path));
    }
    if let Some((p, r)) = report.stale_lock_only_anchors.first() {
        return Err(LangError::invalid(
            "lock_stale",
            format!("orphaned anchor `{p}:{r}` in `archsig.lock` under `--locked`"),
        )
        .with_path("archsig.lock"));
    }
    Ok(())
}

/// ルート明示指定版の `--locked` 鮮度検証。
pub fn verify_locked_with_root(root_dir: &Path, bundle: &CheckedBundle) -> LangResult<()> {
    let report = check_lock_with_root(root_dir, bundle)?;
    verify_locked_report(&report)
}

/// 既定の安全ロック更新（`archsig lock`）: 既存ロック済みアンカーが 1 件でも不一致なら exit `1` (`refuted`) で停止。
pub fn update_lock_safe(workspace_path: &Path) -> LangResult<LockFile> {
    update_lock_safe_opts(workspace_path, None, false)
}

/// `--root` / `--no-fsync` 指定対応の安全ロック更新。
pub fn update_lock_safe_opts(
    workspace_path: &Path,
    root_override: Option<&Path>,
    no_fsync: bool,
) -> LangResult<LockFile> {
    update_lock_safe_with_limits(workspace_path, root_override, no_fsync, None)
}

/// `--max-file-bytes` 対応の安全ロック更新。
pub fn update_lock_safe_with_limits(
    workspace_path: &Path,
    root_override: Option<&Path>,
    no_fsync: bool,
    max_file_bytes: Option<u64>,
) -> LangResult<LockFile> {
    let ws_dir = workspace_path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let _guard = crate::record::WriteLockGuard::acquire(ws_dir)?;
    let bundle = crate::check::load_workspace_with_limit(workspace_path, max_file_bytes)?;
    let root_dir = match root_override {
        Some(r) => r.to_path_buf(),
        None => resolve_ws_root(ws_dir, &bundle.workspace.root)?,
    };
    let mut cache = SourceFileCache::for_limit(max_file_bytes);
    let report = check_lock_with_root_opts(&root_dir, &bundle, LockCheckMode::Full, &mut cache)?;

    if report.has_drift_on_locked() {
        return Err(LangError::refuted(
            "lock_mismatch",
            "existing locked anchor or schema digest drifted; refusing to overwrite (use `archsig lock --relocate` or `--rehash`)",
        ));
    }

    let lock = build_full_lock_with_cache(&root_dir, &bundle, &mut cache)?;
    write_lock_atomic_opts(&ws_dir.join("archsig.lock"), &lock, no_fsync)?;
    Ok(lock)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RelocateReport {
    pub relocated: Vec<(String, String, String)>,
    pub skipped: Vec<(String, String, AnchorStatus)>,
}

/// `archsig lock --relocate`: 元の `excerpt_digest` が同一ファイル内で一意に 1 箇所だけ移動した場合のみ原子的に更新。
pub fn relocate_lock(workspace_path: &Path) -> LangResult<RelocateReport> {
    relocate_lock_opts(workspace_path, None, false)
}

/// `--root` / `--no-fsync` 指定対応の `relocate_lock`。
pub fn relocate_lock_opts(
    workspace_path: &Path,
    root_override: Option<&Path>,
    no_fsync: bool,
) -> LangResult<RelocateReport> {
    relocate_lock_with_limits(workspace_path, root_override, no_fsync, None)
}

/// `--max-file-bytes` 対応の `relocate_lock`。
pub fn relocate_lock_with_limits(
    workspace_path: &Path,
    root_override: Option<&Path>,
    no_fsync: bool,
    max_file_bytes: Option<u64>,
) -> LangResult<RelocateReport> {
    let ws_dir = workspace_path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let _guard = crate::record::WriteLockGuard::acquire(ws_dir)?;
    let bundle = crate::check::load_workspace_with_limit(workspace_path, max_file_bytes)?;
    let root_dir = match root_override {
        Some(r) => r.to_path_buf(),
        None => resolve_ws_root(ws_dir, &bundle.workspace.root)?,
    };
    let mut cache = SourceFileCache::for_limit(max_file_bytes);
    let report = check_lock_with_root_opts(&root_dir, &bundle, LockCheckMode::Full, &mut cache)?;

    if !report.lock_present || !report.schema_mismatches.is_empty() {
        return Err(LangError::refuted(
            "lock_schema_mismatch",
            "cannot run `--relocate` when `archsig.lock` is missing or has schema digest drift",
        )
        .with_path("archsig.lock"));
    }

    struct RelocTarget {
        new_l1: usize,
        new_l2: usize,
        new_byte_start: usize,
        new_byte_end: usize,
    }

    let mut relocations: BTreeMap<(String, String), (usize, usize)> = BTreeMap::new();
    let mut reloc_details: BTreeMap<(String, String), RelocTarget> = BTreeMap::new();
    let mut out_rep = RelocateReport {
        relocated: Vec::new(),
        skipped: Vec::new(),
    };

    for entry in &report.anchors {
        match &entry.status {
            AnchorStatus::LineShifted {
                new_start_line,
                new_end_line,
                new_byte_start,
                new_byte_end,
            } => {
                let key = (entry.path.clone(), entry.range_label.clone());
                relocations.insert(key.clone(), (*new_start_line, *new_end_line));
                reloc_details.insert(
                    key,
                    RelocTarget {
                        new_l1: *new_start_line,
                        new_l2: *new_end_line,
                        new_byte_start: *new_byte_start,
                        new_byte_end: *new_byte_end,
                    },
                );
                out_rep.relocated.push((
                    entry.path.clone(),
                    entry.range_label.clone(),
                    format!("{new_start_line}-{new_end_line}"),
                ));
            }
            AnchorStatus::StaleContent { .. }
            | AnchorStatus::MissingFile
            | AnchorStatus::Unlocked => {
                out_rep.skipped.push((
                    entry.path.clone(),
                    entry.range_label.clone(),
                    entry.status.clone(),
                ));
            }
            AnchorStatus::Fresh => {}
        }
    }

    if !out_rep.skipped.is_empty() && relocations.is_empty() {
        return Err(LangError::refuted(
            "relocate_failed",
            "could not uniquely relocate drifted anchors",
        ));
    }

    // 先にメモリ上で全 `.archmap` と `archsig.lock` を組み立て・検証（他アンカー欠損でも失敗しない）
    let mut pending_maps: Vec<(String, PathBuf, String)> = Vec::new();
    if !relocations.is_empty() {
        for map_rel in &bundle.workspace.maps {
            let map_path = resolve_rel_path(ws_dir, map_rel)?;
            reject_symlink_rel(ws_dir, map_rel)?;
            let src_text = read_bounded_opt_no_symlink(&map_path, max_file_bytes)?;
            let src = SourceFile::new(0, map_path.display().to_string(), src_text);
            let mut ast = parse_archmap_file(&src)?;
            if rewrite_archmap_anchors(&mut ast, &relocations) {
                let formatted = format_archmap_file(&ast);
                pending_maps.push((map_rel.clone(), map_path, formatted));
            }
        }
    }

    let mut next_lock = bundle.lock.clone().ok_or_else(|| {
        LangError::invalid("missing_lock", "`archsig.lock` is missing").with_path("archsig.lock")
    })?;

    // 同一ファイル内の複数アンカーが連鎖シフト（例: 1-1 -> 2-2 かつ 2-2 -> 3-3）しても
    // 元の range_label で一括解決できるよう、ファイルごとに非破壊走査してからソートする。
    let mut paths_to_update: BTreeSet<String> = BTreeSet::new();
    for (path, _) in reloc_details.keys() {
        paths_to_update.insert(path.clone());
    }
    for path in paths_to_update {
        let cached = cache.get_or_load(&root_dir, &path)?;
        if let Some(src_entry) = next_lock.sources.iter_mut().find(|s| s.path == path) {
            src_entry.digest = cached.file_digest;
            src_entry.bytes = cached.file_bytes;
            let mut merged: BTreeMap<String, LockAnchorEntry> = BTreeMap::new();
            let mut relocated = Vec::new();
            for mut anc in std::mem::take(&mut src_entry.anchors) {
                if let Some(detail) = reloc_details.get(&(path.clone(), anc.range_label.clone())) {
                    anc.range_label = format!("{}-{}", detail.new_l1, detail.new_l2);
                    anc.start = detail.new_byte_start;
                    anc.end = detail.new_byte_end;
                    relocated.push(anc);
                } else {
                    merged.insert(anc.range_label.clone(), anc);
                }
            }
            for anc in relocated {
                merged.insert(anc.range_label.clone(), anc);
            }
            src_entry.anchors = merged.into_values().collect();
        }
    }
    let lock_path = ws_dir.join("archsig.lock");
    reject_symlink_if_exists(&lock_path)?;
    let lock_bytes = format_lock_file(&next_lock);

    for (rel, map_path, formatted) in &pending_maps {
        reject_symlink_rel(ws_dir, rel)?;
        write_atomic_no_symlink_opts(map_path, formatted.as_bytes(), no_fsync)?;
    }
    write_atomic_no_symlink_opts(&lock_path, lock_bytes.as_bytes(), no_fsync)?;
    Ok(out_rep)
}

/// `archsig lock --rehash`: 対象（または全）アンカー・スキーマのダイジェストを現在の実ファイルで更新する。
pub fn rehash_lock(workspace_path: &Path, anchor_filter: Option<&str>) -> LangResult<LockFile> {
    rehash_lock_opts(workspace_path, anchor_filter, None, false)
}

/// `--root` / `--no-fsync` 指定対応の `rehash_lock`。
pub fn rehash_lock_opts(
    workspace_path: &Path,
    anchor_filter: Option<&str>,
    root_override: Option<&Path>,
    no_fsync: bool,
) -> LangResult<LockFile> {
    rehash_lock_with_limits(workspace_path, anchor_filter, root_override, no_fsync, None)
}

/// `--max-file-bytes` 対応の `rehash_lock`。
pub fn rehash_lock_with_limits(
    workspace_path: &Path,
    anchor_filter: Option<&str>,
    root_override: Option<&Path>,
    no_fsync: bool,
    max_file_bytes: Option<u64>,
) -> LangResult<LockFile> {
    let ws_dir = workspace_path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let _guard = crate::record::WriteLockGuard::acquire(ws_dir)?;
    let bundle = crate::check::load_workspace_with_limit(workspace_path, max_file_bytes)?;
    let root_dir = match root_override {
        Some(r) => r.to_path_buf(),
        None => resolve_ws_root(ws_dir, &bundle.workspace.root)?,
    };
    let mut cache = SourceFileCache::for_limit(max_file_bytes);

    let next_lock = if let Some(filter) = anchor_filter {
        let Some(mut cur) = bundle.lock.clone() else {
            return Err(LangError::invalid(
                "missing_lock",
                "`archsig lock --rehash --anchor ...` requires an existing `archsig.lock`",
            ));
        };
        let (fpath, flabel) = parse_anchor_filter(filter)?;
        let origins = collect_all_anchors(&root_dir, &bundle)?;
        let matching_anchors: Vec<&SourceAnchor> = origins
            .iter()
            .filter_map(|(_, anc)| {
                if anc.path == fpath && flabel.as_deref().is_none_or(|lbl| anchor_label(anc) == lbl)
                {
                    Some(anc)
                } else {
                    None
                }
            })
            .collect();
        if matching_anchors.is_empty() {
            return Err(LangError::invalid(
                "unknown_anchor",
                format!("anchor `{filter}` not found in workspace"),
            ));
        }
        let mut fdig = String::new();
        let mut fbytes = 0u64;
        let mut updated_entries = Vec::new();
        for anc in matching_anchors {
            let (d, b, e) = compute_anchor_entry_cached(&root_dir, anc, &mut cache)?;
            fdig = d;
            fbytes = b;
            updated_entries.push(e);
        }
        if let Some(src_entry) = cur.sources.iter_mut().find(|s| s.path == fpath) {
            src_entry.digest = fdig;
            src_entry.bytes = fbytes;
            for fresh_anc in updated_entries {
                if let Some(anc) = src_entry
                    .anchors
                    .iter_mut()
                    .find(|a| a.range_label == fresh_anc.range_label)
                {
                    *anc = fresh_anc;
                } else {
                    src_entry.anchors.push(fresh_anc);
                }
            }
            src_entry
                .anchors
                .sort_by(|a, b| a.range_label.cmp(&b.range_label));
        } else {
            cur.sources.push(LockSourceEntry {
                path: fpath,
                digest: fdig,
                bytes: fbytes,
                anchors: updated_entries,
                span: crate::span::Span::new(0, 0, 0),
            });
            cur.sources.sort_by(|a, b| a.path.cmp(&b.path));
        }
        cur.schemas = compute_schema_lock_entries(&bundle.schemas);
        cur
    } else {
        build_full_lock_with_cache(&root_dir, &bundle, &mut cache)?
    };

    write_lock_atomic_opts(&ws_dir.join("archsig.lock"), &next_lock, no_fsync)?;
    Ok(next_lock)
}

fn parse_anchor_filter(raw: &str) -> LangResult<(String, Option<String>)> {
    if let Some((path, range)) = raw.rsplit_once(':') {
        let lbl = if range == "file" || range.contains('-') {
            range.to_owned()
        } else {
            format!("{range}-{range}")
        };
        Ok((path.to_owned(), Some(lbl)))
    } else {
        Ok((raw.to_owned(), None))
    }
}

pub fn compute_anchor_entry(
    root_dir: &Path,
    anc: &SourceAnchor,
) -> LangResult<(String, u64, LockAnchorEntry)> {
    let mut cache = SourceFileCache::default();
    compute_anchor_entry_cached(root_dir, anc, &mut cache)
}

pub fn compute_anchor_entry_cached(
    root_dir: &Path,
    anc: &SourceAnchor,
    cache: &mut SourceFileCache,
) -> LangResult<(String, u64, LockAnchorEntry)> {
    let cached = cache.get_or_load(root_dir, &anc.path)?;
    let sf = &cached.source;
    let bytes = sf.text.as_bytes();
    let (start, end) = match (anc.line_start, anc.line_end) {
        (Some(l1), Some(l2)) => sf
            .line_range_byte_span(l1, l2)
            .map_err(|msg| LangError::invalid("invalid_source_anchor", msg))?,
        (Some(l1), None) => sf
            .line_range_byte_span(l1, l1)
            .map_err(|msg| LangError::invalid("invalid_source_anchor", msg))?,
        (None, _) => (0, bytes.len()),
    };
    let excerpt_digest = archsig_common::canonical::sha256_digest(&bytes[start..end]);
    Ok((
        cached.file_digest,
        cached.file_bytes,
        LockAnchorEntry {
            range_label: anchor_label(anc),
            start,
            end,
            excerpt_digest,
            span: anc.span,
        },
    ))
}

pub fn compute_schema_lock_entries(
    schemas: &crate::check::schema::CheckedSchemaCatalog,
) -> Vec<LockSchemaEntry> {
    let digests = compute_schema_digests(schemas);
    let fallback_span = schemas
        .schemas
        .values()
        .next()
        .map_or(crate::span::Span::new(0, 0, 0), |s| s.span);
    digests
        .into_iter()
        .map(|(name, digest)| {
            let version = schemas.schemas[&name].version;
            LockSchemaEntry {
                name,
                version,
                digest,
                span: fallback_span,
            }
        })
        .collect()
}

pub fn build_full_lock(root_dir: &Path, bundle: &CheckedBundle) -> LangResult<LockFile> {
    let mut cache = SourceFileCache::default();
    build_full_lock_with_cache(root_dir, bundle, &mut cache)
}

pub fn build_full_lock_with_cache(
    root_dir: &Path,
    bundle: &CheckedBundle,
    cache: &mut SourceFileCache,
) -> LangResult<LockFile> {
    let schemas = compute_schema_lock_entries(&bundle.schemas);

    let anchors = collect_all_anchors(root_dir, bundle)?;
    let mut by_path: BTreeMap<String, Vec<SourceAnchor>> = BTreeMap::new();
    for (_, anc) in anchors {
        by_path.entry(anc.path.clone()).or_default().push(anc);
    }

    let mut sources = Vec::new();
    let mut anchor_errors = Vec::new();
    for (path, anc_list) in by_path {
        let mut fdig = String::new();
        let mut fbytes = 0;
        let mut seen_labels = BTreeSet::new();
        let mut entries = Vec::new();
        for anc in anc_list {
            match compute_anchor_entry_cached(root_dir, &anc, cache) {
                Ok((d, b, e)) => {
                    fdig = d;
                    fbytes = b;
                    if seen_labels.insert(e.range_label.clone()) {
                        entries.push(e);
                    }
                }
                Err(mut err) => {
                    if err.path.is_none()
                        && let Some(sf) = bundle.files.get(anc.span.file_id)
                    {
                        let lc = sf.line_col(anc.span.start);
                        err =
                            err.with_span(anc.span)
                                .with_location(sf.path.clone(), lc.line, lc.col);
                    }
                    anchor_errors.push(err);
                }
            }
        }
        entries.sort_by(|a, b| a.range_label.cmp(&b.range_label));
        sources.push(LockSourceEntry {
            path,
            digest: fdig,
            bytes: fbytes,
            anchors: entries,
            span: crate::span::Span::new(0, 0, 0),
        });
    }
    if let Some(combined) = LangError::combine(anchor_errors) {
        return Err(combined);
    }

    Ok(LockFile {
        version: 1,
        schemas,
        sources,
        span: crate::span::Span::new(0, 0, 0),
    })
}

fn classify_anchor(
    root_dir: &Path,
    anc: &SourceAnchor,
    locked: Option<&LockAnchorEntry>,
    mode: LockCheckMode,
    cache: &mut SourceFileCache,
) -> LangResult<AnchorStatus> {
    let Some(cached) = cache.get_or_load_opt(root_dir, &anc.path)? else {
        return Ok(AnchorStatus::MissingFile);
    };
    let Some(locked) = locked else {
        return Ok(AnchorStatus::Unlocked);
    };
    let sf = &cached.source;
    let bytes = sf.text.as_bytes();
    let curr_span = match (anc.line_start, anc.line_end) {
        (Some(l1), Some(l2)) => sf.line_range_byte_span(l1, l2).ok(),
        (Some(l1), None) => sf.line_range_byte_span(l1, l1).ok(),
        (None, _) => Some((0, bytes.len())),
    };
    if let Some((s, e)) = curr_span
        && archsig_common::canonical::sha256_digest(&bytes[s..e]) == locked.excerpt_digest
    {
        if s == locked.start && e == locked.end {
            return Ok(AnchorStatus::Fresh);
        }
        return Ok(AnchorStatus::StaleContent {
            ambiguous_matches: 0,
        });
    }
    if mode == LockCheckMode::FastFreshness {
        return Ok(AnchorStatus::StaleContent {
            ambiguous_matches: 0,
        });
    }

    let window_lines = match (anc.line_start, anc.line_end) {
        (Some(l1), Some(l2)) => l2.saturating_sub(l1) + 1,
        (Some(_), None) => 1,
        (None, _) => {
            return Ok(AnchorStatus::StaleContent {
                ambiguous_matches: 0,
            });
        }
    };
    let matches =
        cache.find_window_matches(root_dir, &anc.path, window_lines, &locked.excerpt_digest)?;
    if matches.len() == 1 {
        let (nl1, nl2, nbs, nbe) = matches[0];
        Ok(AnchorStatus::LineShifted {
            new_start_line: nl1,
            new_end_line: nl2,
            new_byte_start: nbs,
            new_byte_end: nbe,
        })
    } else {
        Ok(AnchorStatus::StaleContent {
            ambiguous_matches: matches.len(),
        })
    }
}

fn index_lock_anchors(lock: Option<&LockFile>) -> BTreeMap<(String, String), &LockAnchorEntry> {
    let mut map = BTreeMap::new();
    if let Some(lf) = lock {
        for s in &lf.sources {
            for a in &s.anchors {
                map.insert((s.path.clone(), a.range_label.clone()), a);
            }
        }
    }
    map
}

fn collect_all_anchors(
    root_dir: &Path,
    bundle: &CheckedBundle,
) -> LangResult<Vec<(String, SourceAnchor)>> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    let mut push_anc = |origin_id: &str, anc: &SourceAnchor| -> LangResult<()> {
        let _ = resolve_rel_path(root_dir, &anc.path)?;
        let key = (anc.path.clone(), anchor_label(anc));
        if seen.insert(key) {
            out.push((origin_id.to_owned(), anc.clone()));
        }
        Ok(())
    };
    for (id, orig) in &bundle.archmap.origins {
        if let Some(anc) = &orig.anchor {
            push_anc(id, anc)?;
        }
    }
    for snap in bundle.archmap.snapshots.values() {
        for subj in snap.subjects.values() {
            if let Some(anc) = &subj.anchor {
                push_anc(&subj.origin_id, anc)?;
            }
            for mf in subj.fields.values() {
                if let Some(anc) = &mf.anchor {
                    push_anc(&mf.origin_id, anc)?;
                }
            }
        }
        for mc in &snap.candidates {
            if let Some(anc) = &mc.anchor {
                push_anc(&mc.origin_id, anc)?;
            }
        }
        for ma in &snap.aliases {
            if let Some(anc) = &ma.anchor {
                push_anc(&ma.origin_id, anc)?;
            }
        }
        for mc in &snap.completes {
            if let Some(anc) = &mc.anchor {
                push_anc(&mc.origin_id, anc)?;
            }
        }
    }
    for interp in bundle.archmap.interpretations.values() {
        for b in &interp.branches {
            if let Some(anc) = &b.anchor {
                push_anc(&b.by_origin, anc)?;
            }
            for (_, _, _, a_anc, _) in &b.assigns {
                if let Some(anc) = a_anc {
                    push_anc(&b.by_origin, anc)?;
                }
            }
        }
    }
    for tr in bundle.archmap.traces.values() {
        if let Some(anc) = &tr.anchor {
            push_anc(&tr.by_origin, anc)?;
        }
    }
    Ok(out)
}

fn collect_anchors_for_snapshot(
    root_dir: &Path,
    bundle: &CheckedBundle,
    snap_id: &str,
) -> LangResult<Vec<(String, SourceAnchor)>> {
    let Some(snap) = bundle.archmap.snapshots.get(snap_id) else {
        return collect_all_anchors(root_dir, bundle);
    };
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    let mut referenced_origins = BTreeSet::new();
    let mut push_anc = |origin_id: &str, anc: &SourceAnchor| -> LangResult<()> {
        let _ = resolve_rel_path(root_dir, &anc.path)?;
        let key = (anc.path.clone(), anchor_label(anc));
        if seen.insert(key) {
            out.push((origin_id.to_owned(), anc.clone()));
        }
        Ok(())
    };
    let parent_snap = snap
        .extends
        .as_deref()
        .and_then(|pid| bundle.archmap.snapshots.get(pid));
    for (sid, subj) in &snap.subjects {
        let inherited_origin = parent_snap
            .and_then(|ps| ps.subjects.get(sid))
            .is_some_and(|parent_subj| parent_subj.origin_id == subj.origin_id);
        let subj_origin_active = !inherited_origin
            || subj.fields.is_empty()
            || subj
                .fields
                .values()
                .any(|mf| mf.origin_id == subj.origin_id);
        if subj_origin_active {
            referenced_origins.insert(subj.origin_id.clone());
            if let Some(anc) = &subj.anchor {
                push_anc(&subj.origin_id, anc)?;
            }
        }
        for mf in subj.fields.values() {
            referenced_origins.insert(mf.origin_id.clone());
            if let Some(anc) = &mf.anchor {
                push_anc(&mf.origin_id, anc)?;
            }
        }
    }
    for mc in &snap.candidates {
        referenced_origins.insert(mc.origin_id.clone());
        if let Some(anc) = &mc.anchor {
            push_anc(&mc.origin_id, anc)?;
        }
    }
    for ma in &snap.aliases {
        referenced_origins.insert(ma.origin_id.clone());
        if let Some(anc) = &ma.anchor {
            push_anc(&ma.origin_id, anc)?;
        }
    }
    for mc in &snap.completes {
        referenced_origins.insert(mc.origin_id.clone());
        if let Some(anc) = &mc.anchor {
            push_anc(&mc.origin_id, anc)?;
        }
    }
    for orig_id in &referenced_origins {
        if let Some(orig) = bundle.archmap.origins.get(orig_id)
            && let Some(anc) = &orig.anchor
        {
            push_anc(orig_id, anc)?;
        }
    }
    Ok(out)
}

fn rewrite_single_anchor(
    anc: &mut Option<SourceAnchor>,
    relocations: &BTreeMap<(String, String), (usize, usize)>,
) -> bool {
    let Some(a) = anc else {
        return false;
    };
    let key = (a.path.clone(), anchor_label(a));
    if let Some(&(nl1, nl2)) = relocations.get(&key) {
        a.line_start = Some(nl1);
        a.line_end = Some(nl2);
        a.raw = format!("{}:{nl1}-{nl2}", a.path);
        true
    } else {
        false
    }
}

fn rewrite_archmap_anchors(
    ast: &mut ArchMapFile,
    relocations: &BTreeMap<(String, String), (usize, usize)>,
) -> bool {
    let mut changed = false;
    for m in &mut ast.modules {
        for item in &mut m.items {
            match item {
                ArchMapItem::Origin(orig) => {
                    changed |= rewrite_single_anchor(&mut orig.anchor, relocations);
                }
                ArchMapItem::Snapshot(snap) => {
                    for sitem in &mut snap.items {
                        match sitem {
                            crate::ast::archmap::SnapshotItem::Subject(sub) => {
                                changed |= rewrite_single_anchor(&mut sub.anchor, relocations);
                                for fa in &mut sub.assigns {
                                    changed |= rewrite_single_anchor(&mut fa.anchor, relocations);
                                }
                            }
                            crate::ast::archmap::SnapshotItem::Update(upd) => {
                                changed |= rewrite_single_anchor(&mut upd.anchor, relocations);
                                for fa in &mut upd.assigns {
                                    changed |= rewrite_single_anchor(&mut fa.anchor, relocations);
                                }
                            }
                            crate::ast::archmap::SnapshotItem::Candidate(cand) => match cand {
                                crate::ast::archmap::CandidateDecl::Field { anchor, .. }
                                | crate::ast::archmap::CandidateDecl::Alias { anchor, .. } => {
                                    changed |= rewrite_single_anchor(anchor, relocations);
                                }
                            },
                            crate::ast::archmap::SnapshotItem::Complete(comp) => {
                                changed |= rewrite_single_anchor(&mut comp.anchor, relocations);
                            }
                            crate::ast::archmap::SnapshotItem::Remove(_) => {}
                        }
                    }
                }
                ArchMapItem::Interpretation(interp) => {
                    for b in &mut interp.branches {
                        changed |= rewrite_single_anchor(&mut b.anchor, relocations);
                        for ba in &mut b.assigns {
                            changed |= rewrite_single_anchor(&mut ba.anchor, relocations);
                        }
                    }
                }
                ArchMapItem::Trace(tr) => {
                    changed |= rewrite_single_anchor(&mut tr.anchor, relocations);
                }
            }
        }
    }
    changed
}

pub fn write_lock_atomic(path: &Path, lock: &LockFile) -> LangResult<()> {
    write_lock_atomic_opts(path, lock, false)
}

pub fn write_lock_atomic_opts(path: &Path, lock: &LockFile, no_fsync: bool) -> LangResult<()> {
    let text = format_lock_file(lock);
    write_atomic_no_symlink_opts(path, text.as_bytes(), no_fsync)
}

/// 既存の `LockFile` パース用公開ラッパ（診断・テスト用）。
pub fn parse_lock_path(path: &Path) -> LangResult<LockFile> {
    let text = read_no_symlink(path)?;
    let src = SourceFile::new(0, path.display().to_string(), text);
    parse_lock_file(&src)
}
