//! 統一 I/O DSL 静的検査エクスポートおよびワークスペース一括読込。

pub mod archmap;
pub(crate) mod archmap_anchor;
pub mod archmap_branch;
pub(crate) mod archmap_complete;
pub mod conclusion_injection;
pub mod expr_type;
pub mod expr_type_ops;
pub mod law;
pub mod law_extra;
pub(crate) mod law_migration;
pub mod pattern;
pub mod schema;
pub mod type_resolve;
pub mod value_type;
pub mod workspace;

use crate::ast::archmap::ArchMapFile;
use crate::ast::law::LawFile;
use crate::ast::lock::LockFile;
use crate::ast::schema::SchemaFile;
use crate::check::archmap::{CheckedArchMap, check_archmap_files};
use crate::check::law::{CheckedLawCatalog, check_law_files};
use crate::check::schema::{CheckedSchemaCatalog, check_schema_files};
use crate::check::workspace::{CheckedWorkspace, check_workspace};
use crate::error::{LangError, LangResult};
use crate::parser::archmap::parse_archmap_file;
use crate::parser::law::parse_law_file;
use crate::parser::lock::parse_lock_file;
use crate::parser::schema::parse_schema_file;
use crate::parser::workspace::parse_workspace_file;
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
    let ws_dir = workspace_path.parent().unwrap_or_else(|| Path::new("."));
    let mut files = Vec::new();
    let ws_src = read_source(workspace_path, 0, max_file_bytes)?;
    let ws_ast = parse_workspace_file(&ws_src)?;
    files.push(ws_src);

    let _root_dir = resolve_ws_root(ws_dir, &ws_ast.root)?;
    let mut schema_asts = Vec::with_capacity(ws_ast.schemas.len());
    for rel in &ws_ast.schemas {
        let p = resolve_rel_path(ws_dir, rel)?;
        crate::lock::reject_symlink_rel(ws_dir, rel)?;
        let src = read_source(&p, files.len(), max_file_bytes)?;
        schema_asts.push(parse_schema_file(&src)?);
        files.push(src);
    }
    let mut law_asts = Vec::with_capacity(ws_ast.laws.len());
    for rel in &ws_ast.laws {
        let p = resolve_rel_path(ws_dir, rel)?;
        crate::lock::reject_symlink_rel(ws_dir, rel)?;
        let src = read_source(&p, files.len(), max_file_bytes)?;
        law_asts.push(parse_law_file(&src)?);
        files.push(src);
    }
    let mut map_asts = Vec::with_capacity(ws_ast.maps.len());
    for rel in &ws_ast.maps {
        let p = resolve_rel_path(ws_dir, rel)?;
        crate::lock::reject_symlink_rel(ws_dir, rel)?;
        let src = read_source(&p, files.len(), max_file_bytes)?;
        map_asts.push(parse_archmap_file(&src)?);
        files.push(src);
    }

    let lock_path = ws_dir.join("archsig.lock");
    let lock_ast = if lock_path.exists() {
        let src = read_source(&lock_path, files.len(), max_file_bytes)?;
        let parsed = parse_lock_file(&src)?;
        files.push(src);
        Some(parsed)
    } else {
        None
    };

    check_bundle(files, &ws_ast, &schema_asts, &law_asts, &map_asts, lock_ast)
}

fn read_source(path: &Path, id: usize, max_file_bytes: Option<u64>) -> LangResult<SourceFile> {
    let text = crate::lock::read_bounded_opt_no_symlink(path, max_file_bytes)?;
    Ok(SourceFile::new(id, path.display().to_string(), text))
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
