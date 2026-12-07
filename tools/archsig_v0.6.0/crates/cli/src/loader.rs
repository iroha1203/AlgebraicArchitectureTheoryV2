//! 統一ワークスペース／単独ファイル読込・上限検査・symlink 拒否・`--locked`・IR ローワリング。

use crate::args::GlobalOpts;
use archsig_common::limits::read_regular_file_bounded;
use archsig_ir::{
    IrError, IrResult, SourceFreshness, UnifiedIr, lower_bundle_with_cache,
};
use archsig_lang::ast::workspace::{LimitDecl, WorkspaceFile};
use archsig_lang::check::{CheckedBundle, check_bundle, resolve_rel_path, resolve_ws_root};
use archsig_lang::lock::{
    LockCheckMode, LockCheckReport, check_lock_with_root_opts, reject_symlink_if_exists,
    reject_symlink_rel, verify_locked_report,
};
use archsig_lang::parser::{
    archmap::parse_archmap_file, law::parse_law_file, lock::parse_lock_file,
    schema::parse_schema_file, workspace::parse_workspace_file,
};
use archsig_lang::source_cache::SourceFileCache;
use archsig_lang::span::{SourceFile, Span};
use std::fs;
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
    pub(crate) fn lower_ir(&mut self) -> IrResult<UnifiedIr> {
        lower_bundle_with_cache(&self.bundle, Some(&self.root_dir), &mut self.source_cache)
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
    reject_symlink_if_exists(path)?;
    let meta = fs::symlink_metadata(path).map_err(|e| {
        if e.kind() == std::io::ErrorKind::NotFound {
            IrError::invalid(
                "missing_input_file",
                format!("input file `{}` not found", path.display()),
            )
        } else {
            IrError::io_error(format!("failed inspecting `{}`: {e}", path.display()))
        }
    })?;
    if !meta.is_file() {
        return Err(IrError::invalid(
            "invalid_input_file",
            format!("input path `{}` is not a regular file", path.display()),
        ));
    }
    let bytes = read_regular_file_bounded(path, max_bytes).map_err(|e| {
        if e.kind() == std::io::ErrorKind::InvalidData {
            IrError::invalid(
                "file_too_large",
                format!(
                    "`{}` exceeds --max-file-bytes ({max_bytes}): {e}",
                    path.display()
                ),
            )
        } else {
            IrError::io_error(format!("failed reading `{}`: {e}", path.display()))
        }
    })?;
    String::from_utf8(bytes).map_err(|e| {
        IrError::invalid(
            "invalid_utf8",
            format!("file `{}` is not valid UTF-8: {e}", path.display()),
        )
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

pub(crate) fn load_workspace_context_with_mode(
    global: &GlobalOpts,
    cwd: &Path,
    stderr_buf: &mut String,
    lock_mode: LockCheckMode,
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
    } else if !explicit_inputs && default_ws.exists() {
        Some(default_ws)
    } else {
        None
    };

    let mut files: Vec<SourceFile> = Vec::new();
    let (ws_path, base_dir, mut ws_ast) = if let Some(wp) = use_ws_file {
        let ws_dir = wp
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."))
            .to_path_buf();
        let ws_text = read_bounded_utf8(&wp, global.max_file_bytes)?;
        let ws_src = SourceFile::new(0, wp.display().to_string(), ws_text);
        let parsed = parse_workspace_file(&ws_src)?;
        files.push(ws_src);
        (Some(wp), ws_dir, parsed)
    } else {
        if !explicit_inputs {
            return Err(IrError::invalid(
                "missing_workspace",
                "no `archsig.workspace` found and no `--schema`/`--law`/`--map` provided",
            ));
        }
        let synth = WorkspaceFile {
            doc_comments: Vec::new(),
            name: "AdHoc".to_owned(),
            root: ".".to_owned(),
            schemas: Vec::new(),
            laws: Vec::new(),
            maps: Vec::new(),
            default_snapshot: None,
            limits: Vec::new(),
            span: Span::new(0, 0, 0),
        };
        (None, cwd.to_path_buf(), synth)
    };

    // グローバル `--schema` / `--law` / `--map` 上書き
    let schema_paths = resolve_input_list(cwd, &base_dir, &global.schemas, &ws_ast.schemas)?;
    let law_paths = resolve_input_list(cwd, &base_dir, &global.laws, &ws_ast.laws)?;
    let map_paths = resolve_input_list(cwd, &base_dir, &global.maps, &ws_ast.maps)?;

    for (k, v) in &global.limits {
        if let Some(existing) = ws_ast.limits.iter_mut().find(|l| l.key == *k) {
            existing.value = *v;
        } else {
            ws_ast.limits.push(LimitDecl {
                key: k.clone(),
                value: *v,
                span: Span::new(0, 0, 0),
            });
        }
    }

    let root_dir = match &global.root {
        Some(r) => resolve_cli_path(cwd, r),
        None => resolve_ws_root(&base_dir, &ws_ast.root)?,
    };

    let mut schema_asts = Vec::with_capacity(schema_paths.len());
    for p in &schema_paths {
        let text = read_bounded_utf8(p, global.max_file_bytes)?;
        let src = SourceFile::new(files.len(), p.display().to_string(), text);
        schema_asts.push(parse_schema_file(&src)?);
        files.push(src);
    }

    let mut law_asts = Vec::with_capacity(law_paths.len());
    for p in &law_paths {
        let text = read_bounded_utf8(p, global.max_file_bytes)?;
        let src = SourceFile::new(files.len(), p.display().to_string(), text);
        law_asts.push(parse_law_file(&src)?);
        files.push(src);
    }

    let mut map_asts = Vec::with_capacity(map_paths.len());
    for p in &map_paths {
        let text = read_bounded_utf8(p, global.max_file_bytes)?;
        let src = SourceFile::new(files.len(), p.display().to_string(), text);
        map_asts.push(parse_archmap_file(&src)?);
        files.push(src);
    }

    let lock_path = base_dir.join("archsig.lock");
    let lock_ast = if !global.no_root && lock_path.exists() {
        let text = read_bounded_utf8(&lock_path, global.max_file_bytes)?;
        let src = SourceFile::new(files.len(), lock_path.display().to_string(), text);
        let parsed = parse_lock_file(&src)?;
        files.push(src);
        Some(parsed)
    } else {
        None
    };

    let bundle = check_bundle(files, &ws_ast, &schema_asts, &law_asts, &map_asts, lock_ast)?;

    let mut source_cache = SourceFileCache::default();
    let (lock_report, source_freshness) = if global.no_root {
        (None, SourceFreshness::Unchecked)
    } else {
        let rep = check_lock_with_root_opts(&root_dir, &bundle, lock_mode, &mut source_cache)?;
        if global.locked {
            verify_locked_report(&rep)?;
        }
        let freshness = classify_source_freshness(&rep);
        (Some(rep), freshness)
    };

    if global.verbose {
        stderr_buf.push_str(&format!(
            "[archsig] loaded schemas={} laws={} maps={} freshness={}\n",
            schema_paths.len(),
            law_paths.len(),
            map_paths.len(),
            source_freshness.as_str()
        ));
    }

    let state_dir = base_dir.join(".archsig");
    Ok(LoadedContext {
        ws_path,
        root_dir,
        state_dir,
        bundle,
        lock_report,
        source_freshness,
        source_cache,
    })
}

fn resolve_input_list(
    cwd: &Path,
    ws_dir: &Path,
    cli_overrides: &[PathBuf],
    ws_rels: &[String],
) -> IrResult<Vec<PathBuf>> {
    if !cli_overrides.is_empty() {
        let mut out = Vec::with_capacity(cli_overrides.len());
        for raw in cli_overrides {
            let p = resolve_cli_path(cwd, raw);
            reject_symlink_if_exists(&p)?;
            out.push(p);
        }
        return Ok(out);
    }
    let mut out = Vec::with_capacity(ws_rels.len());
    for rel in ws_rels {
        reject_symlink_rel(ws_dir, rel)?;
        out.push(resolve_rel_path(ws_dir, rel)?);
    }
    Ok(out)
}
