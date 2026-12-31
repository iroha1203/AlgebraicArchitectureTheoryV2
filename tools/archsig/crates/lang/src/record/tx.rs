//! 共通 `.archmap` / `archsig.lock` 記録トランザクション（Open → Mutate → Prepare → Commit）。

use crate::ast::archmap::{ArchMapFile, SourceAnchor};
use crate::ast::lock::LockFile;
use crate::check::{
    CheckedBundle, WorkspaceLoadOptions, check_bundle, parse_workspace_with_options,
    resolve_rel_path,
};
use crate::error::{LangError, LangResult, fs_err_to_lang};
use crate::fmt::archmap::format_archmap_file;
use crate::fs_io::{
    read_bounded_opt_no_symlink, reject_symlink_if_exists, reject_symlink_rel,
    write_atomic_no_symlink_opts,
};
use crate::lock::{
    AnchorStatus, LockCheckMode, anchor_label, build_full_lock_with_cache,
    check_lock_with_root_opts, compute_anchor_entry_cached, compute_schema_lock_entries,
    write_lock_atomic_opts,
};
use crate::parser::archmap::parse_archmap_file;
use crate::source_cache::SourceFileCache;
use crate::span::{SourceFile, Span};
use archsig_common::fs as cfs;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Component, Path, PathBuf};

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
    pub schema_mismatches: Vec<String>,
    pub has_source_drift: bool,
}

pub struct WriteLockGuard(#[allow(dead_code)] cfs::WriteLockGuard);

impl WriteLockGuard {
    pub fn acquire(root_dir: &Path) -> LangResult<Self> {
        cfs::WriteLockGuard::acquire(root_dir)
            .map(Self)
            .map_err(fs_err_to_lang)
    }
}

/// ワークスペース内の記録対象 `.archmap` 指定方法。
#[derive(Clone, Copy, Debug)]
pub enum WorkspaceMapTarget<'a> {
    /// 相対表記または実パスで特定する。
    Exact(&'a Path),
    /// ワークスペース宣言の単一 `.archmap` を自動選択する（0 個/複数個はエラー）。
    AutoSingle,
    /// `cwd` 基準の相対または実パス指定をワークスペース内候補と照合して特定する。
    ResolveCli {
        cwd: &'a Path,
        raw_map: Option<&'a Path>,
    },
}

/// 記録トランザクションの対象（ワークスペース全体整合または単独 `.archmap`）。
#[derive(Clone, Copy, Debug)]
pub enum RecordTarget<'a> {
    Workspace {
        workspace_path: &'a Path,
        map_target: WorkspaceMapTarget<'a>,
    },
    Standalone {
        map_path: &'a Path,
        lock_base: Option<&'a Path>,
    },
}

/// 記録トランザクションの設定オプション。
#[derive(Clone, Debug, Default)]
pub struct RecordTxOptions<'a> {
    pub root_override: Option<&'a Path>,
    pub skip_lock: bool,
    pub no_fsync: bool,
    pub max_file_bytes: Option<u64>,
    pub limits_override: Option<&'a BTreeMap<String, u64>>,
    /// `true` のとき `open` 時に変更前 `CheckedBundle` を構築する。
    pub build_pre_bundle: bool,
    /// `true` のとき明示的に渡された `new_anchors` で既存ロック済みアンカーの `excerpt_digest` 等を同期更新する（`archsig record` 向け）。
    /// `false`（既定）のときは既存ロック済みアンカーの競合上書きを抑制し、`existing_anchor_drift_preserved` を維持する（`tla ingest` 向け）。
    pub sync_existing_anchors: bool,
}

enum OpenState {
    Workspace(Box<WorkspaceOpenState>),
    Standalone(Box<StandaloneOpenState>),
}

struct StandaloneOpenState {
    map_path: PathBuf,
    root_dir: Option<PathBuf>,
    map_ast: ArchMapFile,
    orig_map_bytes: String,
    source_cache: SourceFileCache,
}

struct WorkspaceOpenState {
    parsed: crate::check::ParsedWorkspace,
    target_idx: usize,
    target_map_rel: String,
    target_map_path: PathBuf,
    orig_map_bytes: String,
    pre_bundle: Option<CheckedBundle>,
    skip_lock: bool,
    sync_existing_anchors: bool,
}

/// Phase 1: `.archsig/write.lock` を保持した記録トランザクション。
pub struct RecordTransaction {
    _guard: WriteLockGuard,
    state: OpenState,
    no_fsync: bool,
}

impl RecordTransaction {
    pub fn open(target: RecordTarget<'_>, opts: RecordTxOptions<'_>) -> LangResult<Self> {
        match target {
            RecordTarget::Workspace {
                workspace_path,
                map_target,
            } => Self::open_workspace(workspace_path, map_target, opts),
            RecordTarget::Standalone {
                map_path,
                lock_base,
            } => Self::open_standalone(map_path, lock_base, opts),
        }
    }

    fn open_workspace(
        workspace_path: &Path,
        map_target: WorkspaceMapTarget<'_>,
        opts: RecordTxOptions<'_>,
    ) -> LangResult<Self> {
        let ws_dir = workspace_path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        let guard = WriteLockGuard::acquire(ws_dir)?;

        let mut parsed = parse_workspace_with_options(
            workspace_path,
            &WorkspaceLoadOptions {
                max_file_bytes: opts.max_file_bytes,
                root_override: opts.root_override.map(Path::to_path_buf),
                load_lock: !opts.skip_lock,
                limits_override: opts.limits_override.cloned().unwrap_or_default(),
                schema_overrides: None,
                law_overrides: None,
                map_overrides: None,
            },
        )?;

        let requested_path = match map_target {
            WorkspaceMapTarget::Exact(p) => p.to_path_buf(),
            WorkspaceMapTarget::AutoSingle => {
                select_single_ws_map(&parsed.ws_dir, &parsed.ws_ast.maps)?
            }
            WorkspaceMapTarget::ResolveCli {
                cwd: _,
                raw_map: None,
            } => select_single_ws_map(&parsed.ws_dir, &parsed.ws_ast.maps)?,
            WorkspaceMapTarget::ResolveCli {
                cwd,
                raw_map: Some(raw),
            } => resolve_cli_ws_map_candidate(cwd, raw, &parsed.ws_dir, &parsed.ws_ast.maps)?,
        };

        let target_idx =
            match_ws_map_index(&requested_path, &parsed.ws_ast.maps, &parsed.map_paths)?;
        let target_map_rel = parsed.ws_ast.maps[target_idx].clone();
        let target_map_path = parsed.map_paths[target_idx].clone();
        let orig_map_bytes = read_bounded_opt_no_symlink(&target_map_path, opts.max_file_bytes)?;
        let pre_bundle = if opts.build_pre_bundle {
            Some(parsed.check_bundle_cloned()?)
        } else {
            None
        };
        // ロック・パース済みソース整合を確実に保つ。
        let _ = &mut parsed;

        Ok(Self {
            _guard: guard,
            state: OpenState::Workspace(Box::new(WorkspaceOpenState {
                parsed,
                target_idx,
                target_map_rel,
                target_map_path,
                orig_map_bytes,
                pre_bundle,
                skip_lock: opts.skip_lock,
                sync_existing_anchors: opts.sync_existing_anchors,
            })),
            no_fsync: opts.no_fsync,
        })
    }

    fn open_standalone(
        map_path: &Path,
        lock_base: Option<&Path>,
        opts: RecordTxOptions<'_>,
    ) -> LangResult<Self> {
        let lock_dir = lock_base
            .or(opts.root_override)
            .or_else(|| map_path.parent())
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        let guard = WriteLockGuard::acquire(lock_dir)?;
        reject_symlink_if_exists(map_path)?;
        let orig_map_bytes = read_bounded_opt_no_symlink(map_path, opts.max_file_bytes)?;
        let src = SourceFile::new(0, map_path.display().to_string(), orig_map_bytes.clone());
        let map_ast = parse_archmap_file(&src)?;
        Ok(Self {
            _guard: guard,
            state: OpenState::Standalone(Box::new(StandaloneOpenState {
                map_path: map_path.to_path_buf(),
                root_dir: opts.root_override.map(Path::to_path_buf),
                map_ast,
                orig_map_bytes,
                source_cache: SourceFileCache::for_limit(opts.max_file_bytes),
            })),
            no_fsync: opts.no_fsync,
        })
    }

    pub fn ws_dir(&self) -> Option<&Path> {
        match &self.state {
            OpenState::Workspace(w) => Some(&w.parsed.ws_dir),
            OpenState::Standalone { .. } => None,
        }
    }

    pub fn root_dir(&self) -> Option<&Path> {
        match &self.state {
            OpenState::Workspace(w) => Some(&w.parsed.root_dir),
            OpenState::Standalone(s) => s.root_dir.as_deref(),
        }
    }

    pub fn map_path(&self) -> &Path {
        match &self.state {
            OpenState::Workspace(w) => &w.target_map_path,
            OpenState::Standalone(s) => &s.map_path,
        }
    }

    pub fn pre_bundle(&self) -> Option<&CheckedBundle> {
        match &self.state {
            OpenState::Workspace(w) => w.pre_bundle.as_ref(),
            OpenState::Standalone(_) => None,
        }
    }

    pub fn all_maps(&self) -> &[ArchMapFile] {
        match &self.state {
            OpenState::Workspace(w) => &w.parsed.map_asts,
            OpenState::Standalone(s) => std::slice::from_ref(&s.map_ast),
        }
    }

    pub fn target_map(&self) -> &ArchMapFile {
        match &self.state {
            OpenState::Workspace(w) => &w.parsed.map_asts[w.target_idx],
            OpenState::Standalone(s) => &s.map_ast,
        }
    }

    pub fn target_map_mut(&mut self) -> &mut ArchMapFile {
        match &mut self.state {
            OpenState::Workspace(w) => &mut w.parsed.map_asts[w.target_idx],
            OpenState::Standalone(s) => &mut s.map_ast,
        }
    }

    pub fn source_cache_mut(&mut self) -> &mut SourceFileCache {
        match &mut self.state {
            OpenState::Workspace(w) => &mut w.parsed.source_cache,
            OpenState::Standalone(s) => &mut s.source_cache,
        }
    }

    pub fn validate_anchor(&mut self, anc: &SourceAnchor) -> LangResult<()> {
        match &mut self.state {
            OpenState::Workspace(w) => {
                let _ = compute_anchor_entry_cached(
                    &w.parsed.root_dir,
                    anc,
                    &mut w.parsed.source_cache,
                )?;
            }
            OpenState::Standalone(s) => {
                if let Some(rd) = &s.root_dir {
                    let _ = compute_anchor_entry_cached(rd, anc, &mut s.source_cache)?;
                }
            }
        }
        Ok(())
    }

    /// Phase 2: フォーマット・再パース・`check_bundle`・ロック差分計算をすべてメモリ上で完結させる。
    pub fn prepare(self, new_anchors: &[SourceAnchor]) -> LangResult<PreparedRecordTx> {
        let guard = self._guard;
        let no_fsync = self.no_fsync;
        match self.state {
            OpenState::Standalone(s) => {
                let StandaloneOpenState {
                    map_path,
                    root_dir,
                    map_ast,
                    orig_map_bytes,
                    source_cache,
                } = *s;
                let formatted_map = format_archmap_file(&map_ast);
                let _reparsed = parse_archmap_file(&SourceFile::new(
                    0,
                    map_path.display().to_string(),
                    formatted_map.clone(),
                ))?;
                Ok(PreparedRecordTx {
                    _guard: guard,
                    ws_dir: None,
                    target_map_rel: None,
                    map_path,
                    root_dir,
                    orig_map_bytes,
                    formatted_map,
                    lock_write: None,
                    post_bundle: None,
                    warnings: Vec::new(),
                    schema_mismatches: Vec::new(),
                    has_source_drift: false,
                    source_cache,
                    no_fsync,
                })
            }
            OpenState::Workspace(mut w) => {
                let formatted_map = format_archmap_file(&w.parsed.map_asts[w.target_idx]);
                let mut new_lock_entries = Vec::new();
                let mut reobserved_keys: BTreeSet<(String, String)> = BTreeSet::new();
                let mut seen_new_anchor_keys: BTreeSet<(String, String)> = BTreeSet::new();
                if !w.skip_lock {
                    for anc in new_anchors {
                        let label = anchor_label(anc);
                        if !seen_new_anchor_keys.insert((anc.path.clone(), label.clone())) {
                            continue;
                        }
                        let (fdig, fbytes, lentry) = compute_anchor_entry_cached(
                            &w.parsed.root_dir,
                            anc,
                            &mut w.parsed.source_cache,
                        )?;
                        let conflicts_locked = !w.sync_existing_anchors
                            && w.parsed.lock_ast.as_ref().is_some_and(|lf| {
                                lf.sources.iter().any(|s| {
                                    s.path == anc.path
                                        && s.anchors.iter().any(|old| {
                                            old.range_label == lentry.range_label
                                                && old.excerpt_digest != lentry.excerpt_digest
                                        })
                                })
                            });
                        if !conflicts_locked {
                            reobserved_keys.insert((anc.path.clone(), lentry.range_label.clone()));
                            new_lock_entries.push((anc.path.clone(), fdig, fbytes, lentry));
                        }
                    }
                }

                let reparsed_src = SourceFile::new(
                    w.parsed.files.len(),
                    w.target_map_path.display().to_string(),
                    formatted_map.clone(),
                );
                w.parsed.map_asts[w.target_idx] = parse_archmap_file(&reparsed_src)?;
                w.parsed.files.push(reparsed_src);

                let orig_lock = w.parsed.lock_ast.clone();
                let mut post_bundle = check_bundle(
                    w.parsed.files,
                    &w.parsed.ws_ast,
                    &w.parsed.schema_asts,
                    &w.parsed.law_asts,
                    &w.parsed.map_asts,
                    orig_lock.clone(),
                )?;

                let mut warnings = Vec::new();
                let mut schema_mismatches = Vec::new();
                let mut has_source_drift = false;
                let mut drifted_paths: BTreeSet<String> = BTreeSet::new();
                if !w.skip_lock && orig_lock.is_some() {
                    let rep = check_lock_with_root_opts(
                        &w.parsed.root_dir,
                        &post_bundle,
                        LockCheckMode::Full,
                        &mut w.parsed.source_cache,
                    )?;
                    schema_mismatches = rep.schema_mismatches;
                    if !rep.source_metadata_mismatches.is_empty()
                        || !rep.stale_lock_only_anchors.is_empty()
                    {
                        has_source_drift = true;
                    }
                    for (path, range_label) in &rep.stale_lock_only_anchors {
                        if !reobserved_keys.contains(&(path.clone(), range_label.clone())) {
                            drifted_paths.insert(path.clone());
                        }
                    }
                    for entry in rep.anchors {
                        if reobserved_keys
                            .contains(&(entry.path.clone(), entry.range_label.clone()))
                        {
                            continue;
                        }
                        if matches!(
                            entry.status,
                            AnchorStatus::LineShifted { .. }
                                | AnchorStatus::StaleContent { .. }
                                | AnchorStatus::MissingFile
                        ) {
                            drifted_paths.insert(entry.path.clone());
                            has_source_drift = true;
                        }
                        push_drift_warning(&entry, &mut warnings);
                    }
                }

                let lock_write = if w.skip_lock {
                    post_bundle.lock = None;
                    None
                } else if let Some(mut existing) = orig_lock {
                    let mut lock_mutated = false;
                    let computed_schemas = compute_schema_lock_entries(&post_bundle.schemas);
                    for s in computed_schemas {
                        if !existing.schemas.iter().any(|es| es.name == s.name) {
                            schema_mismatches.retain(|m| m != &s.name);
                            existing.schemas.push(s);
                            lock_mutated = true;
                        }
                    }
                    if lock_mutated {
                        existing.schemas.sort_by(|a, b| a.name.cmp(&b.name));
                    }
                    if existing.version == 0 {
                        existing.version = 1;
                        lock_mutated = true;
                    }
                    for (path, fdig, fbytes, lentry) in new_lock_entries {
                        let is_drifted_file = drifted_paths.contains(&path);
                        if let Some(src_entry) =
                            existing.sources.iter_mut().find(|s| s.path == path)
                        {
                            if let Some(prev_anc) = src_entry
                                .anchors
                                .iter_mut()
                                .find(|a| a.range_label == lentry.range_label)
                            {
                                if prev_anc.start != lentry.start
                                    || prev_anc.end != lentry.end
                                    || prev_anc.excerpt_digest != lentry.excerpt_digest
                                {
                                    *prev_anc = lentry;
                                    lock_mutated = true;
                                }
                            } else {
                                src_entry.anchors.push(lentry);
                                src_entry
                                    .anchors
                                    .sort_by(|a, b| a.range_label.cmp(&b.range_label));
                                lock_mutated = true;
                            }
                            if !is_drifted_file
                                && (src_entry.digest != fdig || src_entry.bytes != fbytes)
                            {
                                src_entry.digest = fdig;
                                src_entry.bytes = fbytes;
                                lock_mutated = true;
                            }
                        } else if !is_drifted_file {
                            existing.sources.push(crate::ast::lock::LockSourceEntry {
                                path,
                                digest: fdig,
                                bytes: fbytes,
                                anchors: vec![lentry],
                                span: Span::new(0, 0, 0),
                            });
                            existing.sources.sort_by(|a, b| a.path.cmp(&b.path));
                            lock_mutated = true;
                        }
                    }
                    post_bundle.lock = Some(existing.clone());
                    lock_mutated.then_some((w.parsed.lock_path, existing))
                } else {
                    let mut next_lock = build_full_lock_with_cache(
                        &w.parsed.root_dir,
                        &post_bundle,
                        &mut w.parsed.source_cache,
                    )?;
                    if next_lock.version == 0 {
                        next_lock.version = 1;
                    }
                    post_bundle.lock = Some(next_lock.clone());
                    Some((w.parsed.lock_path, next_lock))
                };

                Ok(PreparedRecordTx {
                    _guard: guard,
                    ws_dir: Some(w.parsed.ws_dir),
                    target_map_rel: Some(w.target_map_rel),
                    map_path: w.target_map_path,
                    root_dir: Some(w.parsed.root_dir),
                    orig_map_bytes: w.orig_map_bytes,
                    formatted_map,
                    lock_write,
                    post_bundle: Some(post_bundle),
                    warnings,
                    schema_mismatches,
                    has_source_drift,
                    source_cache: w.parsed.source_cache,
                    no_fsync,
                })
            }
        }
    }
}

/// Phase 2 完了状態（`commit` 前に `bundle` や中断チェックを実行可能）。
pub struct PreparedRecordTx {
    _guard: WriteLockGuard,
    ws_dir: Option<PathBuf>,
    target_map_rel: Option<String>,
    map_path: PathBuf,
    root_dir: Option<PathBuf>,
    orig_map_bytes: String,
    formatted_map: String,
    lock_write: Option<(PathBuf, LockFile)>,
    post_bundle: Option<CheckedBundle>,
    warnings: Vec<RecordWarning>,
    schema_mismatches: Vec<String>,
    has_source_drift: bool,
    source_cache: SourceFileCache,
    no_fsync: bool,
}

impl PreparedRecordTx {
    pub fn root_dir(&self) -> Option<&Path> {
        self.root_dir.as_deref()
    }

    pub fn bundle(&self) -> Option<&CheckedBundle> {
        self.post_bundle.as_ref()
    }

    pub fn warnings(&self) -> &[RecordWarning] {
        &self.warnings
    }

    pub fn source_cache_mut(&mut self) -> &mut SourceFileCache {
        &mut self.source_cache
    }

    pub fn commit(self) -> LangResult<CommittedRecordTx> {
        if let (Some(ws_dir), Some(rel)) = (&self.ws_dir, &self.target_map_rel) {
            reject_symlink_rel(ws_dir, rel)?;
        } else {
            reject_symlink_if_exists(&self.map_path)?;
        }
        if let Some((lock_path, _)) = &self.lock_write {
            reject_symlink_if_exists(lock_path)?;
        }

        write_atomic_no_symlink_opts(&self.map_path, self.formatted_map.as_bytes(), self.no_fsync)?;
        if let Some((lock_path, next_lock)) = &self.lock_write
            && let Err(e) = write_lock_atomic_opts(lock_path, next_lock, self.no_fsync)
        {
            // 2 ファイル目の書込み失敗時は `.archmap` を変更前バイト列へ補償復元する。
            let _ = write_atomic_no_symlink_opts(
                &self.map_path,
                self.orig_map_bytes.as_bytes(),
                self.no_fsync,
            );
            return Err(e);
        }

        Ok(CommittedRecordTx {
            map_path: self.map_path,
            root_dir: self.root_dir,
            bundle: self.post_bundle,
            source_cache: self.source_cache,
            warnings: self.warnings,
            schema_mismatches: self.schema_mismatches,
            has_source_drift: self.has_source_drift,
        })
    }
}

pub struct CommittedRecordTx {
    pub map_path: PathBuf,
    pub root_dir: Option<PathBuf>,
    pub bundle: Option<CheckedBundle>,
    pub source_cache: SourceFileCache,
    pub warnings: Vec<RecordWarning>,
    pub schema_mismatches: Vec<String>,
    pub has_source_drift: bool,
}

fn push_drift_warning(entry: &crate::lock::AnchorCheckEntry, warnings: &mut Vec<RecordWarning>) {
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
        AnchorStatus::StaleContent { .. } => warnings.push(RecordWarning {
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
        }),
        AnchorStatus::MissingFile => warnings.push(RecordWarning {
            path: entry.path.clone(),
            range_label: entry.range_label.clone(),
            status: entry.status.clone(),
            message: format!(
                "existing anchor `{}:{}` drifted ({}); locked digest preserved (restore missing file or run `archsig status`)",
                entry.path,
                entry.range_label,
                entry.status.human_label()
            ),
        }),
        AnchorStatus::Fresh | AnchorStatus::Unlocked => {}
    }
}

fn select_single_ws_map(ws_dir: &Path, ws_maps: &[String]) -> LangResult<PathBuf> {
    match ws_maps {
        [single] => {
            reject_symlink_rel(ws_dir, single)?;
            resolve_rel_path(ws_dir, single)
        }
        [] => Err(LangError::usage(
            "missing_map",
            "`archsig tla ingest` requires `--map <PATH>` (workspace declares no maps)",
        )),
        _ => Err(LangError::usage(
            "ambiguous_map",
            "`archsig tla ingest` requires `--map <PATH>` when workspace declares multiple maps",
        )),
    }
}

/// `base` からの相対パス配下の親ディレクトリ移動（`..`）を含む各コンポーネントが symlink でないことを検査する。
pub fn reject_symlink_rel_components(base: &Path, rel: &Path) -> LangResult<()> {
    let mut cur = base.to_path_buf();
    for comp in rel.components() {
        match comp {
            Component::CurDir => continue,
            Component::Normal(seg) => {
                cur.push(seg);
                reject_symlink_if_exists(&cur)?;
            }
            Component::ParentDir => {
                cur.push("..");
                reject_symlink_if_exists(&cur)?;
            }
            Component::RootDir | Component::Prefix(_) => {
                return Err(LangError::invalid(
                    "invalid_path",
                    format!("expected relative path, got `{}`", rel.display()),
                ));
            }
        }
    }
    Ok(())
}

fn resolve_cli_ws_map_candidate(
    cwd: &Path,
    raw: &Path,
    ws_dir: &Path,
    ws_maps: &[String],
) -> LangResult<PathBuf> {
    if raw.is_absolute() {
        reject_symlink_if_exists(raw)?;
        return Ok(raw.to_path_buf());
    }
    let cwd_cand = cwd.join(raw);
    let cwd_exists = if let Ok(meta) = std::fs::symlink_metadata(&cwd_cand) {
        if meta.file_type().is_symlink() {
            return Err(LangError::invalid(
                "symlink_forbidden",
                format!("symlink `{}` is forbidden", cwd_cand.display()),
            )
            .with_path(cwd_cand.display().to_string()));
        }
        reject_symlink_rel_components(cwd, raw)?;
        true
    } else {
        false
    };
    let mut ws_maps_canon = Vec::with_capacity(ws_maps.len());
    for rel in ws_maps {
        if let Ok(resolved) = resolve_rel_path(ws_dir, rel)
            && let Ok(canon) = std::fs::canonicalize(&resolved)
        {
            ws_maps_canon.push(canon);
        }
    }
    if cwd_exists {
        if std::fs::symlink_metadata(&cwd_cand).is_ok_and(|m| m.file_type().is_symlink()) {
            return Ok(cwd_cand);
        }
        if let Ok(canon_cwd) = std::fs::canonicalize(&cwd_cand)
            && ws_maps_canon.contains(&canon_cwd)
        {
            return Ok(cwd_cand);
        }
        if let Some(raw_str) = raw.to_str()
            && let Ok(ws_cand) = resolve_rel_path(ws_dir, raw_str)
            && std::fs::symlink_metadata(&ws_cand).is_ok()
        {
            reject_symlink_rel(ws_dir, raw_str)?;
            return Ok(ws_cand);
        }
        return Ok(cwd_cand);
    }
    if let Some(raw_str) = raw.to_str()
        && let Ok(ws_cand) = resolve_rel_path(ws_dir, raw_str)
    {
        reject_symlink_rel(ws_dir, raw_str)?;
        if std::fs::symlink_metadata(&ws_cand).is_ok() {
            return Ok(ws_cand);
        }
    }
    Ok(cwd_cand)
}

fn match_ws_map_index(
    requested: &Path,
    ws_rels: &[String],
    resolved_paths: &[PathBuf],
) -> LangResult<usize> {
    let req_norm = normalize_rel_match(&requested.to_string_lossy());
    if let Some(idx) = ws_rels
        .iter()
        .position(|r| normalize_rel_match(r) == req_norm)
    {
        return Ok(idx);
    }
    if let Some(idx) = resolved_paths.iter().position(|p| p == requested) {
        return Ok(idx);
    }
    let req_canon = std::fs::canonicalize(requested).ok();
    if let Some(ref rc) = req_canon
        && let Some(idx) = resolved_paths
            .iter()
            .position(|p| std::fs::canonicalize(p).ok().as_ref() == Some(rc))
    {
        return Ok(idx);
    }
    Err(LangError::invalid(
        "unknown_archmap_path",
        format!(
            "map `{}` is not listed in `archsig.workspace`",
            requested.display()
        ),
    ))
}

fn normalize_rel_match(p: &str) -> String {
    p.strip_prefix("./").unwrap_or(p).to_owned()
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    #[test]
    fn tx_backfills_missing_schemas_preserves_existing_and_protects_drifted_source() {
        let dir = archsig_common::test_support::TempDir::new("record_tx_drift");
        fs::create_dir_all(dir.path.join("src")).unwrap();
        fs::write(dir.path.join("src/a.rs"), "line1\nline2\nline3\n").unwrap();
        fs::write(
            dir.path.join("s1.atoms"),
            "schema S1 version 1 { entity E \"e\" { v: Z \"v\"; } }\n",
        )
        .unwrap();
        fs::write(
            dir.path.join("s2.atoms"),
            "schema S2 version 1 { entity F \"f\" { w: Z \"w\"; } }\n",
        )
        .unwrap();
        fs::write(dir.path.join("l.law"), "law L using S1 {}\n").unwrap();
        fs::write(
            dir.path.join("m.archmap"),
            "archmap M using S1 {\n  origin o1 observed via static_analysis @ \"src/a.rs:1-1\";\n  snapshot s1 by o1 { subject e1: E { v = 1; } }\n}\n",
        )
        .unwrap();
        fs::write(
            dir.path.join("archsig.workspace"),
            "workspace W {\n  root \".\";\n  schemas [\"s1.atoms\"];\n  laws [\"l.law\"];\n  maps [\"m.archmap\"];\n}\n",
        )
        .unwrap();

        let lock_v1 = crate::lock::build_full_lock(
            &dir.path,
            &crate::check::load_workspace(&dir.path.join("archsig.workspace")).unwrap(),
        )
        .unwrap();
        crate::lock::write_lock_atomic(&dir.path.join("archsig.lock"), &lock_v1).unwrap();
        let before_src = lock_v1.sources[0].clone();

        // ワークスペースに S2 を追加し、既存 src/a.rs:1-1 はドリフトさせる
        fs::write(
            dir.path.join("archsig.workspace"),
            "workspace W {\n  root \".\";\n  schemas [\"s1.atoms\", \"s2.atoms\"];\n  laws [\"l.law\"];\n  maps [\"m.archmap\"];\n}\n",
        )
        .unwrap();
        fs::write(dir.path.join("src/a.rs"), "MODIFIED\nline2\nline3\n").unwrap();

        let mut tx = RecordTransaction::open(
            RecordTarget::Workspace {
                workspace_path: &dir.path.join("archsig.workspace"),
                map_target: WorkspaceMapTarget::AutoSingle,
            },
            RecordTxOptions::default(),
        )
        .unwrap();

        // 新規アンカー src/a.rs:3-3 を追記しようとしても同一ファイル既存アンカーがドリフト済みなので digest/bytes/anchors は保護される
        let new_anc = crate::parser::parse_source_anchor_fragment("src/a.rs:3-3").unwrap();
        if let Some(crate::ast::archmap::ArchMapItem::Snapshot(s)) =
            tx.target_map_mut().modules[0].items.iter_mut().find(
                |it| matches!(it, crate::ast::archmap::ArchMapItem::Snapshot(sn) if sn.id == "s1"),
            )
        {
            s.items.push(crate::ast::archmap::SnapshotItem::Update(
                crate::ast::archmap::UpdateDecl {
                    subject: "e1".to_owned(),
                    by_origin: Some("o1".to_owned()),
                    anchor: Some(new_anc.clone()),
                    assigns: vec![crate::ast::archmap::FieldAssign {
                        field: "v".to_owned(),
                        value: crate::ast::archmap::ValueExpr {
                            kind: crate::ast::archmap::ValueExprKind::Int(
                                num_bigint::BigInt::from(2),
                            ),
                            span: Span::new(0, 0, 0),
                        },
                        by_origin: Some("o1".to_owned()),
                        anchor: Some(new_anc.clone()),
                        span: Span::new(0, 0, 0),
                    }],
                    span: Span::new(0, 0, 0),
                },
            ));
        }
        let prep = tx.prepare(&[new_anc]).unwrap();
        assert!(!prep.warnings().is_empty());
        let committed = prep.commit().unwrap();
        let after_lock = committed.bundle.unwrap().lock.unwrap();
        // S2 は補完され、S1 は既存ダイジェスト保持
        assert_eq!(after_lock.schemas.len(), 2);
        assert_eq!(
            after_lock
                .schemas
                .iter()
                .find(|s| s.name == "S1")
                .map(|s| (&s.name, s.version, &s.digest)),
            lock_v1
                .schemas
                .first()
                .map(|s| (&s.name, s.version, &s.digest))
        );
        // src/a.rs の digest・bytes・既存アンカー(1-1)はドリフト保護により変更されず、新規アンカー(3-3)のみ追記される
        assert_eq!(after_lock.sources[0].digest, before_src.digest);
        assert_eq!(after_lock.sources[0].bytes, before_src.bytes);
        fn anchor_proj(v: &[crate::ast::lock::LockAnchorEntry]) -> Vec<(&str, usize, usize, &str)> {
            v.iter()
                .map(|a| {
                    (
                        a.range_label.as_str(),
                        a.start,
                        a.end,
                        a.excerpt_digest.as_str(),
                    )
                })
                .collect()
        }
        let after_anchors = anchor_proj(&after_lock.sources[0].anchors);
        assert_eq!(after_anchors.len(), 2);
        assert_eq!(after_anchors[0], anchor_proj(&before_src.anchors)[0]);
        assert_eq!(after_anchors[1].0, "3-3");
    }

    #[test]
    fn tx_standalone_updates_map_without_writing_lock() {
        let dir = archsig_common::test_support::TempDir::new("record_tx_standalone");
        fs::write(
            dir.path.join("m.archmap"),
            "archmap M using S {\n  origin o observed via static_analysis @ \"a.rs:1\";\n  snapshot s1 by o {}\n}\n",
        )
        .unwrap();
        let tx = RecordTransaction::open(
            RecordTarget::Standalone {
                map_path: &dir.path.join("m.archmap"),
                lock_base: Some(&dir.path),
            },
            RecordTxOptions::default(),
        )
        .unwrap();
        let committed = tx.prepare(&[]).unwrap().commit().unwrap();
        assert!(committed.bundle.is_none());
        assert!(!dir.path.join("archsig.lock").exists());
    }
}
