//! `archsig explain <handle>` 実装（`archsig_ir::explain_facts` への薄い CLI アダプタ）。

use crate::args::{ExplainOpts, GlobalOpts};
use crate::cmd_maint::CmdResult;
use crate::loader::{load_workspace_context, resolve_cli_path};
use archsig_common::control::Control;
use archsig_ir::explain_facts::{ExplainSyncInfo, build_explain_report};
use archsig_ir::store::{HandleRef, load_evidence, load_handle};
use archsig_ir::{IrResult, UnifiedIr};
use std::path::Path;

pub(crate) fn run_explain(
    opts: &ExplainOpts,
    global: &GlobalOpts,
    cwd: &Path,
    control: &Control,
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
    let ev = load_evidence(&state_dir, &stored.handle)?;
    let cand_idx = opts.candidate.or(href.candidate_index);

    let (sync, live_ir) = inspect_workspace_sync(global, cwd, &stored.ir_digest, control)?;
    let report = build_explain_report(stored, ev, cand_idx, sync, live_ir.as_ref())?;
    let (env, ev) = report.into_envelope()?;
    Ok((env, Some(ev), true))
}

fn inspect_workspace_sync(
    global: &GlobalOpts,
    cwd: &Path,
    stored_digest: &str,
    control: &Control,
) -> IrResult<(ExplainSyncInfo, Option<UnifiedIr>)> {
    let has_explicit_inputs = global.workspace.is_some()
        || !global.schemas.is_empty()
        || !global.laws.is_empty()
        || !global.maps.is_empty();
    let has_default_ws_file = cwd.join("archsig.workspace").is_file();
    if !has_explicit_inputs && !has_default_ws_file {
        return Ok((
            ExplainSyncInfo {
                status: "offline",
                error: None,
            },
            None,
        ));
    }

    let mut discard_stderr = String::new();
    let mut loaded = match load_workspace_context(global, cwd, &mut discard_stderr) {
        Ok(l) => l,
        Err(e) => {
            return Ok((
                ExplainSyncInfo {
                    status: "load_error",
                    error: Some(e.to_string()),
                },
                None,
            ));
        }
    };
    let ir = match loaded.lower_ir(control) {
        Ok(i) => i,
        Err(e) => {
            if e.interrupted_signal().is_some() {
                return Err(e);
            }
            return Ok((
                ExplainSyncInfo {
                    status: "lower_error",
                    error: Some(e.to_string()),
                },
                None,
            ));
        }
    };
    if ir.ir_digest == stored_digest {
        Ok((
            ExplainSyncInfo {
                status: "matched",
                error: None,
            },
            Some(ir),
        ))
    } else {
        Ok((
            ExplainSyncInfo {
                status: "drifted",
                error: None,
            },
            None,
        ))
    }
}
