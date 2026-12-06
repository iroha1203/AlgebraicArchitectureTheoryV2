//! Workspace DSL（`archsig.workspace`）静的検査（`inputs.md §1`）。

use crate::ast::workspace::WorkspaceFile;
use crate::check::schema::span_err;
use crate::error::LangResult;
use crate::span::SourceFile;
use archsig_common::limits::ShigureLimitConfig;
use std::collections::HashSet;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedWorkspace {
    pub name: String,
    pub root: String,
    pub schemas: Vec<String>,
    pub laws: Vec<String>,
    pub maps: Vec<String>,
    pub default_snapshot: Option<String>,
    pub limits: ShigureLimitConfig,
    pub raw_ast: WorkspaceFile,
}

pub fn check_workspace(ws: &WorkspaceFile, files: &[SourceFile]) -> LangResult<CheckedWorkspace> {
    if ws.root.trim().is_empty() {
        return Err(span_err(
            files,
            ws.span,
            "invalid_workspace_root",
            "workspace `root` cannot be empty",
        ));
    }
    let mut limits = ShigureLimitConfig::default();
    let mut seen_keys = HashSet::new();
    for lim in &ws.limits {
        if !seen_keys.insert(lim.key.clone()) {
            return Err(span_err(
                files,
                lim.span,
                "duplicate_limit_key",
                format!("duplicate `limit {}` in workspace `{}`", lim.key, ws.name),
            ));
        }
        limits
            .set(&lim.key, lim.value)
            .map_err(|msg| span_err(files, lim.span, "invalid_limit_key", msg))?;
    }
    Ok(CheckedWorkspace {
        name: ws.name.clone(),
        root: ws.root.clone(),
        schemas: ws.schemas.clone(),
        laws: ws.laws.clone(),
        maps: ws.maps.clone(),
        default_snapshot: ws.default_snapshot.clone(),
        limits,
        raw_ast: ws.clone(),
    })
}
