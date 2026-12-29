//! 統一ワークスペース／単独ファイル読込・上限検査・symlink 拒否・`--locked`・IR ローワリング。

use crate::args::GlobalOpts;
use archsig_common::control::Control;
use archsig_common::fs::{read_bounded_no_symlink, reject_symlink_if_exists};
use archsig_ir::error::fs_err_to_ir;
use archsig_ir::{
    IrError, IrResult, LowerOptions, SourceFreshness, UnifiedIr, lower_bundle_with_options,
};
use archsig_lang::check::{
    CheckedBundle, WorkspaceLoadOptions, load_workspace_with_options, parse_adhoc_workspace,
};
use archsig_lang::lock::{
    LockCheckMode, LockCheckReport, check_lock_with_root_opts_for_snapshot, verify_locked_report,
};
use archsig_lang::source_cache::SourceFileCache;
use std::path::{Path, PathBuf};

pub(crate) struct LoadedContext {
    pub(crate) ws_path: Option<PathBuf>,
    pub(crate) root_dir: PathBuf,
    pub(crate) state_dir: PathBuf,
    pub(crate) bundle: CheckedBundle,
    pub(crate) lock_report: Option<LockCheckReport>,
    pub(crate) source_freshness: SourceFreshness,
    pub(crate) source_cache: SourceFileCache,
}

impl LoadedContext {
    /// `CheckedBundle` を `UnifiedIr` へ lowering する one-shot メソッド。
    ///
    /// ピーク RSS 重畳を抑えるため、lowering 完了直後に `self.bundle.archmap` 内の
    /// `snapshots` / `interpretations` / `traces` を解放する（`bundle.schemas` と
    /// `bundle.workspace` は後続処理向けに保持する）。同一 `LoadedContext` に対して
    /// 2 回呼び出さないこと。
    pub(crate) fn lower_ir(&mut self, control: &Control) -> IrResult<UnifiedIr> {
        self.lower_ir_with_options(control, LowerOptions::default())
    }

    pub(crate) fn lower_ir_with_options(
        &mut self,
        control: &Control,
        options: LowerOptions,
    ) -> IrResult<UnifiedIr> {
        let ir = lower_bundle_with_options(
            &self.bundle,
            Some(&self.root_dir),
            &mut self.source_cache,
            control,
            options,
        )?;
        self.bundle.archmap.snapshots.clear();
        self.bundle.archmap.interpretations.clear();
        self.bundle.archmap.traces.clear();
        Ok(ir)
    }
}

pub(crate) fn resolve_cli_path(cwd: &Path, raw: &Path) -> PathBuf {
    if raw.is_absolute() {
        raw.to_path_buf()
    } else {
        cwd.join(raw)
    }
}

pub(crate) fn read_bounded_utf8(path: &Path, max_bytes: u64) -> IrResult<String> {
    let bytes = read_bounded_no_symlink(path, max_bytes).map_err(fs_err_to_ir)?;
    String::from_utf8(bytes).map_err(|e| {
        IrError::invalid(
            "invalid_utf8",
            format!("file `{}` is not valid UTF-8: {e}", path.display()),
        )
        .with_path(path.display().to_string())
    })
}

pub(crate) fn classify_source_freshness(rep: &LockCheckReport) -> SourceFreshness {
    if rep.has_drift_on_locked() {
        SourceFreshness::Stale
    } else if rep.is_all_fresh() {
        SourceFreshness::Fresh
    } else {
        SourceFreshness::Unchecked
    }
}

pub(crate) fn load_workspace_context(
    global: &GlobalOpts,
    cwd: &Path,
    stderr_buf: &mut String,
) -> IrResult<LoadedContext> {
    load_workspace_context_with_mode(global, cwd, stderr_buf, LockCheckMode::Full)
}

fn cli_override_paths(cwd: &Path, raw: &[PathBuf]) -> Option<Vec<PathBuf>> {
    if raw.is_empty() {
        None
    } else {
        Some(raw.iter().map(|p| resolve_cli_path(cwd, p)).collect())
    }
}

pub(crate) fn load_workspace_context_with_mode(
    global: &GlobalOpts,
    cwd: &Path,
    stderr_buf: &mut String,
    lock_mode: LockCheckMode,
) -> IrResult<LoadedContext> {
    load_workspace_context_with_mode_and_snapshot(global, cwd, stderr_buf, lock_mode, None)
}

pub(crate) fn load_workspace_context_with_mode_and_snapshot(
    global: &GlobalOpts,
    cwd: &Path,
    stderr_buf: &mut String,
    lock_mode: LockCheckMode,
    target_snapshot: Option<&str>,
) -> IrResult<LoadedContext> {
    if global.locked && global.no_root {
        return Err(IrError::usage(
            "conflicting_flags",
            "cannot combine `--locked` with `--no-root`",
        ));
    }

    let explicit_inputs =
        !global.schemas.is_empty() || !global.laws.is_empty() || !global.maps.is_empty();
    let default_ws = cwd.join("archsig.workspace");
    let use_ws_file = if let Some(ws) = &global.workspace {
        Some(resolve_cli_path(cwd, ws))
    } else if !explicit_inputs {
        reject_symlink_if_exists(&default_ws).map_err(fs_err_to_ir)?;
        if default_ws.exists() {
            Some(default_ws)
        } else {
            None
        }
    } else {
        None
    };

    let ws_opts = WorkspaceLoadOptions {
        max_file_bytes: Some(global.max_file_bytes),
        root_override: global.root.as_ref().map(|r| resolve_cli_path(cwd, r)),
        load_lock: !global.no_root,
        limits_override: global.limits.clone(),
        schema_overrides: cli_override_paths(cwd, &global.schemas),
        law_overrides: cli_override_paths(cwd, &global.laws),
        map_overrides: cli_override_paths(cwd, &global.maps),
    };

    let mut loaded = match use_ws_file {
        Some(wp) => load_workspace_with_options(&wp, &ws_opts)?,
        None => parse_adhoc_workspace(cwd, &ws_opts)?.check()?,
    };

    let (lock_report, source_freshness) = if global.no_root {
        (None, SourceFreshness::Unchecked)
    } else {
        let rep = check_lock_with_root_opts_for_snapshot(
            &loaded.root_dir,
            &loaded.bundle,
            lock_mode,
            target_snapshot,
            &mut loaded.source_cache,
        )?;
        if global.locked {
            verify_locked_report(&rep)?;
        }
        let freshness = classify_source_freshness(&rep);
        (Some(rep), freshness)
    };

    if global.verbose {
        let schema_n = if global.schemas.is_empty() {
            loaded.bundle.workspace.schemas.len()
        } else {
            global.schemas.len()
        };
        let law_n = if global.laws.is_empty() {
            loaded.bundle.workspace.laws.len()
        } else {
            global.laws.len()
        };
        let map_n = if global.maps.is_empty() {
            loaded.bundle.workspace.maps.len()
        } else {
            global.maps.len()
        };
        stderr_buf.push_str(&format!(
            "[archsig] loaded schemas={schema_n} laws={law_n} maps={map_n} freshness={}\n",
            source_freshness.as_str()
        ));
    }

    let state_dir = loaded.ws_dir.join(".archsig");
    Ok(LoadedContext {
        ws_path: loaded.ws_path,
        root_dir: loaded.root_dir,
        state_dir,
        bundle: loaded.bundle,
        lock_report,
        source_freshness,
        source_cache: loaded.source_cache,
    })
}
