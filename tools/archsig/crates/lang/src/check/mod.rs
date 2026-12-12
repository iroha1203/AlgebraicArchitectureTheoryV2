//! 統一 I/O DSL 静的検査エクスポートおよびワークスペース一括読込。

pub mod archmap;
pub mod conclusion_injection;
pub(crate) mod dag;
pub(crate) mod expr_type;
pub mod law;
pub mod loader;
pub(crate) mod pattern;
pub mod schema;
pub(crate) mod type_resolve;
pub mod value_type;
pub mod workspace;

pub use loader::{
    LoadedWorkspace, ParsedWorkspace, WorkspaceLoadOptions, load_workspace_with_options,
    parse_adhoc_workspace, parse_workspace_with_options,
};

use crate::ast::archmap::ArchMapFile;
use crate::ast::law::LawFile;
use crate::ast::lock::LockFile;
use crate::ast::schema::SchemaFile;
use crate::check::archmap::{CheckedArchMap, check_archmap_files};
use crate::check::law::{CheckedLawCatalog, check_law_files};
use crate::check::schema::{CheckedSchemaCatalog, check_schema_files};
use crate::check::workspace::{CheckedWorkspace, check_workspace};
use crate::error::{LangError, LangResult};
use crate::span::SourceFile;
use std::path::{Component, Path, PathBuf};

#[derive(Clone, Debug)]
pub struct CheckedBundle {
    pub files: Vec<SourceFile>,
    pub workspace: CheckedWorkspace,
    pub schemas: CheckedSchemaCatalog,
    pub laws: CheckedLawCatalog,
    pub archmap: CheckedArchMap,
    pub lock: Option<LockFile>,
}

/// パース済み AST 群を一括で静的検査する。
pub fn check_bundle(
    files: Vec<SourceFile>,
    workspace_ast: &crate::ast::workspace::WorkspaceFile,
    schema_asts: &[SchemaFile],
    law_asts: &[LawFile],
    archmap_asts: &[ArchMapFile],
    lock_ast: Option<LockFile>,
) -> LangResult<CheckedBundle> {
    let workspace = check_workspace(workspace_ast, &files)?;
    let schemas = check_schema_files(schema_asts, &files)?;
    let laws = check_law_files(law_asts, &schemas, &files)?;
    let archmap = check_archmap_files(
        archmap_asts,
        &schemas,
        workspace.default_snapshot.as_deref(),
        &files,
    )?;
    Ok(CheckedBundle {
        files,
        workspace,
        schemas,
        laws,
        archmap,
        lock: lock_ast,
    })
}

/// `archsig.workspace` パスから全ファイル（schema / law / archmap / 任意の `archsig.lock`）を読み込み検査する。
pub fn load_workspace(workspace_path: &Path) -> LangResult<CheckedBundle> {
    load_workspace_with_limit(workspace_path, None)
}

/// 読込ファイルサイズ上限を指定して `archsig.workspace` 全体を読み込み検査する。
pub fn load_workspace_with_limit(
    workspace_path: &Path,
    max_file_bytes: Option<u64>,
) -> LangResult<CheckedBundle> {
    let loaded = load_workspace_with_options(
        workspace_path,
        &WorkspaceLoadOptions {
            max_file_bytes,
            ..WorkspaceLoadOptions::default()
        },
    )?;
    Ok(loaded.bundle)
}

/// ワークスペース `root` を解決する（`inputs.md §1` 準拠: 相対パスおよび絶対パスを許可し、空のみ拒否）。
pub fn resolve_ws_root(base: &Path, root: &str) -> LangResult<PathBuf> {
    if root.trim().is_empty() {
        return Err(LangError::invalid(
            "unsafe_workspace_path",
            "workspace `root` cannot be empty",
        ));
    }
    let p = Path::new(root);
    if p.is_absolute() {
        Ok(p.to_path_buf())
    } else {
        Ok(base.join(p))
    }
}

/// ワークスペース相対パスを結合し、`..` や絶対パスの脱出（path traversal）を防ぐ。
pub fn resolve_rel_path(base: &Path, rel: &str) -> LangResult<PathBuf> {
    let p = Path::new(rel);
    if p.is_absolute() {
        return Err(LangError::invalid(
            "unsafe_workspace_path",
            format!("absolute workspace path `{rel}` is forbidden"),
        )
        .with_path(rel));
    }
    for comp in p.components() {
        if matches!(comp, Component::ParentDir) {
            return Err(LangError::invalid(
                "unsafe_workspace_path",
                format!("parent traversal `..` in workspace path `{rel}` is forbidden"),
            )
            .with_path(rel));
        }
    }
    Ok(base.join(p))
}
