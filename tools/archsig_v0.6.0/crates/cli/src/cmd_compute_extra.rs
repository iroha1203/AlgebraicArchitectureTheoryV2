//! 計算コマンド群（後半）: `compose`, `tla export`, `tla ingest`。

use crate::args::{ComposeOpts, GlobalOpts, TlaExportOpts, TlaIngestOpts};
use crate::cmd_maint::CmdResult;
use crate::loader::{
    classify_source_freshness, load_workspace_context_with_mode, resolve_cli_path,
};
use archsig_common::control::{Checkpoint, Control};
use archsig_compiler::CompileCtx;
use archsig_compiler::{ComposeMode, ComposeRequest, compile_and_run_compose};
use archsig_ir::{IrError, SourceFreshness};
use archsig_lang::lock::{LockCheckMode, check_lock_with_root_opts};
use archsig_lang::source_cache::SourceFileCache;
use archsig_tla::{
    IntBound, TlaExportCtx, TlaExportRequest, TlaIngestRequest, TlaOutOptions, run_tla_export,
    run_tla_ingest,
};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

pub(crate) fn run_compose(
    opts: &ComposeOpts,
    global: &GlobalOpts,
    cwd: &Path,
    control: &Control,
    stderr: &mut String,
) -> CmdResult {
    let mode_count = [
        opts.assemble,
        opts.merge,
        opts.visibility,
        opts.internal_replace,
        opts.migrate.is_some(),
        opts.compare_reading,
    ]
    .into_iter()
    .filter(|b| *b)
    .count();
    if mode_count != 1 {
        return Err(IrError::usage(
            "invalid_compose_mode",
            "`archsig compose` requires exactly one mode flag (--assemble|--merge|--visibility|--internal-replace|--migrate|--compare-reading)",
        ));
    }

    let mode = if opts.assemble {
        ComposeMode::Assemble
    } else if opts.merge {
        ComposeMode::Merge
    } else if opts.visibility {
        ComposeMode::Visibility
    } else if opts.internal_replace {
        ComposeMode::InternalReplace
    } else if opts.migrate.is_some() {
        ComposeMode::Migrate
    } else {
        ComposeMode::CompareReading
    };

    let req = ComposeRequest {
        mode,
        correspondences: opts.correspondences.clone(),
        snapshots: opts.snapshots.clone(),
        joins: opts.joins.clone(),
        handles: opts.handles.clone(),
        exposes: opts.exposes.clone(),
        change: opts.change.clone(),
        before_law: opts.before_law.clone(),
        after_law: opts.after_law.clone(),
        migration: opts.migrate.clone(),
        max_steps: opts.max_steps,
        from_phase: opts.from_phase.clone(),
        to_phase: opts.to_phase.clone(),
        require_full_domain: opts.require_full_domain,
        coarse: opts.coarse.clone(),
        fine: opts.fine.clone(),
        coeff_target: opts.coeff_target.clone(),
    };

    let mut ctx_loaded =
        load_workspace_context_with_mode(global, cwd, stderr, LockCheckMode::FastFreshness)?;
    if let Err(sig) = control.checkpoint(Checkpoint::Work) {
        return Ok((crate::interrupted_envelope("compose", sig), None, true));
    }
    let ir = ctx_loaded.lower_ir()?;
    let cctx = CompileCtx {
        ir: &ir,
        state_dir: Some(&ctx_loaded.state_dir),
        control,
        no_cache: global.no_cache,
        no_fsync: global.no_fsync,
        source_freshness: ctx_loaded.source_freshness,
    };
    let (env, ev) = compile_and_run_compose(&cctx, &req)?;
    Ok((env, Some(ev), true))
}

pub(crate) fn run_tla_export_cmd(
    opts: &TlaExportOpts,
    global: &GlobalOpts,
    cwd: &Path,
    control: &Control,
    stderr: &mut String,
) -> CmdResult {
    let mut ctx_loaded =
        load_workspace_context_with_mode(global, cwd, stderr, LockCheckMode::FastFreshness)?;
    if let Err(sig) = control.checkpoint(Checkpoint::Work) {
        return Ok((crate::interrupted_envelope("tla export", sig), None, false));
    }
    let ir = ctx_loaded.lower_ir()?;

    let raw_out = global.out_dir.as_ref().ok_or_else(|| {
        IrError::usage(
            "missing_out_dir",
            "`archsig tla export` requires `--out <DIR>`",
        )
    })?;
    let out_dir = resolve_cli_path(cwd, raw_out);
    let law_module = opts.law_module.clone().ok_or_else(|| {
        IrError::usage(
            "missing_law_module",
            "`archsig tla export` requires `--law-module <Module>`",
        )
    })?;

    let mut bounds = BTreeMap::new();
    for (k, min, max) in &opts.bounds {
        if bounds.contains_key(k) {
            return Err(IrError::invalid(
                "conflicting_bound",
                format!("duplicate `--bound` for `{k}`"),
            ));
        }
        bounds.insert(
            k.clone(),
            IntBound {
                min: *min,
                max: *max,
            },
        );
    }
    let mut param_bounds = BTreeMap::new();
    for (k, min, max) in &opts.param_bounds {
        if param_bounds.contains_key(k) {
            return Err(IrError::invalid(
                "conflicting_bound",
                format!("duplicate `--param` for `{k}`"),
            ));
        }
        param_bounds.insert(
            k.clone(),
            IntBound {
                min: *min,
                max: *max,
            },
        );
    }

    let target_map_path = if let Some(m) = global.maps.first() {
        Some(m.display().to_string())
    } else if let Some(wp) = &ctx_loaded.ws_path
        && let Ok(text) =
            archsig_lang::lock::read_bounded_opt_no_symlink(wp, Some(global.max_file_bytes))
        && let Ok(ws_ast) = archsig_lang::parser::workspace::parse_workspace_file(
            &archsig_lang::span::SourceFile::new(0, wp.display().to_string(), text),
        )
    {
        ws_ast.maps.first().cloned()
    } else {
        None
    };

    let req = TlaExportRequest {
        law_module,
        snapshot: opts.snapshot.clone(),
        subject: opts.subject.clone(),
        on_handle: opts.on_handle.clone(),
        module: opts.module.clone(),
        bounds,
        param_bounds,
        check_deadlock: opts.check_deadlock,
        target_map_path,
        out_dir,
        out_opts: TlaOutOptions {
            create_parents: global.create_parents,
            overwrite: global.overwrite,
            no_fsync: global.no_fsync,
        },
    };
    let (env, ev) = run_tla_export(
        TlaExportCtx {
            ir: &ir,
            state_dir: Some(&ctx_loaded.state_dir),
            control,
            source_freshness: ctx_loaded.source_freshness,
        },
        &req,
    )?;
    // `tla export` は `--out DIR` 自体に `.tla` / `.cfg` / `tla-mapping.json` を書き出すため `publish_out_bundle = false`
    Ok((env, Some(ev), false))
}

pub(crate) fn run_tla_ingest_cmd(
    opts: &TlaIngestOpts,
    global: &GlobalOpts,
    cwd: &Path,
    control: &Control,
    stderr: &mut String,
) -> CmdResult {
    if global.locked {
        return Err(IrError::invalid(
            "lock_stale",
            "`--locked` forbids modifying `.archmap` and `archsig.lock` via `archsig tla ingest`",
        ));
    }
    let mapping_raw = opts.mapping.as_ref().ok_or_else(|| {
        IrError::usage(
            "missing_mapping",
            "`archsig tla ingest` requires `--mapping <PATH>`",
        )
    })?;
    let log_raw = opts.tlc_log.as_ref().ok_or_else(|| {
        IrError::usage(
            "missing_tlc_log",
            "`archsig tla ingest` requires `--tlc-log <PATH>`",
        )
    })?;
    let default_ws = cwd.join("archsig.workspace");
    let workspace_path = if let Some(wp) = &global.workspace {
        Some(resolve_cli_path(cwd, wp))
    } else if default_ws.exists() {
        Some(default_ws)
    } else {
        None
    };

    let ws_parsed = if let Some(wp) = &workspace_path {
        let ws_dir = wp
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."))
            .to_path_buf();
        let ws_text =
            archsig_lang::lock::read_bounded_opt_no_symlink(wp, Some(global.max_file_bytes))?;
        let ws_src = archsig_lang::span::SourceFile::new(0, wp.display().to_string(), ws_text);
        let ws_ast = archsig_lang::parser::workspace::parse_workspace_file(&ws_src)?;
        Some((ws_dir, ws_ast))
    } else {
        None
    };
    let map_path = resolve_ingest_map_path(
        opts,
        global,
        cwd,
        ws_parsed.as_ref().map(|(d, a)| (d.as_path(), a)),
    )?;

    let root_dir = global.root.as_ref().map(|r| resolve_cli_path(cwd, r));
    let base_dir = workspace_path
        .as_deref()
        .and_then(|p| p.parent())
        .filter(|p| !p.as_os_str().is_empty())
        .map(Path::to_path_buf)
        .or_else(|| root_dir.clone())
        .unwrap_or_else(|| cwd.to_path_buf());
    let state_dir = base_dir.join(".archsig");
    let freshness = if global.no_root {
        SourceFreshness::Unchecked
    } else if let Some(wp) = &workspace_path {
        let bundle =
            archsig_lang::check::load_workspace_with_limit(wp, Some(global.max_file_bytes))?;
        let ws_base = wp
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        let eff_root = match &root_dir {
            Some(r) => r.clone(),
            None => archsig_lang::check::resolve_ws_root(ws_base, &bundle.workspace.root)?,
        };
        let mut source_cache = SourceFileCache::with_max_file_bytes(global.max_file_bytes);
        let rep = check_lock_with_root_opts(
            &eff_root,
            &bundle,
            LockCheckMode::FastFreshness,
            &mut source_cache,
        )?;
        classify_source_freshness(&rep)
    } else {
        SourceFreshness::Unchecked
    };

    if let Err(sig) = control.checkpoint(Checkpoint::Work) {
        return Ok((crate::interrupted_envelope("tla ingest", sig), None, true));
    }

    if global.verbose {
        stderr.push_str(&format!(
            "[archsig] tla ingest mapping=`{}` log=`{}`\n",
            mapping_raw.display(),
            log_raw.display()
        ));
    }

    let req = TlaIngestRequest {
        mapping_path: resolve_cli_path(cwd, mapping_raw),
        tlc_log_path: resolve_cli_path(cwd, log_raw),
        map_path,
        workspace_path,
        root_dir,
        state_dir: Some(state_dir),
        snapshot_id: opts.snapshot.clone(),
        record_entity: opts.record_entity.clone(),
        record_subject: opts.record_subject.clone(),
        out_opts: TlaOutOptions {
            create_parents: global.create_parents,
            overwrite: global.overwrite,
            no_fsync: global.no_fsync,
        },
        limits: global.limits.clone(),
        no_root: global.no_root,
        max_file_bytes: global.max_file_bytes,
        source_freshness: freshness,
    };
    let (env, ev) = run_tla_ingest(&req, control)?;
    Ok((env, Some(ev), true))
}

fn resolve_ingest_map_path(
    opts: &TlaIngestOpts,
    global: &GlobalOpts,
    cwd: &Path,
    ws_info: Option<(&Path, &archsig_lang::ast::workspace::WorkspaceFile)>,
) -> Result<PathBuf, IrError> {
    if opts.map_path.is_some() && !global.maps.is_empty() {
        return Err(IrError::usage(
            "ambiguous_map",
            "`archsig tla ingest` accepts at most one `--map <PATH>`",
        ));
    }
    let map_raw = opts.map_path.as_ref().or(match global.maps.as_slice() {
        [] => None,
        [single] => Some(single),
        _ => {
            return Err(IrError::usage(
                "ambiguous_map",
                "`archsig tla ingest` accepts exactly one `--map <PATH>`",
            ));
        }
    });
    let Some(raw) = map_raw else {
        let Some((ws_dir, ws_ast)) = ws_info else {
            return Err(IrError::usage(
                "missing_map",
                "`archsig tla ingest` requires `--map <PATH>`",
            ));
        };
        return match ws_ast.maps.as_slice() {
            [single] => {
                archsig_lang::lock::reject_symlink_rel(ws_dir, single)?;
                Ok(archsig_lang::check::resolve_rel_path(ws_dir, single)?)
            }
            [] => Err(IrError::usage(
                "missing_map",
                "`archsig tla ingest` requires `--map <PATH>` (workspace declares no maps)",
            )),
            _ => Err(IrError::usage(
                "ambiguous_map",
                "`archsig tla ingest` requires `--map <PATH>` when workspace declares multiple maps",
            )),
        };
    };
    if raw.is_absolute() {
        return Ok(raw.clone());
    }
    let cwd_cand = resolve_cli_path(cwd, raw);
    let cwd_exists = if let Ok(meta) = std::fs::symlink_metadata(&cwd_cand) {
        if !meta.file_type().is_symlink() {
            reject_symlink_rel_components(cwd, raw)?;
        }
        true
    } else {
        false
    };
    let Some((ws_dir, ws_ast)) = ws_info else {
        return Ok(cwd_cand);
    };
    let mut ws_maps_canon = Vec::with_capacity(ws_ast.maps.len());
    for rel in &ws_ast.maps {
        if let Ok(resolved) = archsig_lang::check::resolve_rel_path(ws_dir, rel)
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
            && let Ok(ws_cand) = archsig_lang::check::resolve_rel_path(ws_dir, raw_str)
            && std::fs::symlink_metadata(&ws_cand).is_ok()
        {
            archsig_lang::lock::reject_symlink_rel(ws_dir, raw_str)?;
            return Ok(ws_cand);
        }
        return Ok(cwd_cand);
    }
    if let Some(raw_str) = raw.to_str()
        && let Ok(ws_cand) = archsig_lang::check::resolve_rel_path(ws_dir, raw_str)
    {
        archsig_lang::lock::reject_symlink_rel(ws_dir, raw_str)?;
        if std::fs::symlink_metadata(&ws_cand).is_ok() {
            return Ok(ws_cand);
        }
    }
    Ok(cwd_cand)
}

fn reject_symlink_rel_components(base: &Path, rel: &Path) -> Result<(), IrError> {
    let mut cur = base.to_path_buf();
    for comp in rel.components() {
        match comp {
            std::path::Component::CurDir => continue,
            std::path::Component::Normal(seg) => {
                cur.push(seg);
                archsig_lang::lock::reject_symlink_if_exists(&cur)?;
            }
            std::path::Component::ParentDir => {
                cur.push("..");
                archsig_lang::lock::reject_symlink_if_exists(&cur)?;
            }
            std::path::Component::RootDir | std::path::Component::Prefix(_) => {
                return Err(IrError::invalid(
                    "invalid_path",
                    format!("expected relative path, got `{}`", rel.display()),
                ));
            }
        }
    }
    Ok(())
}
