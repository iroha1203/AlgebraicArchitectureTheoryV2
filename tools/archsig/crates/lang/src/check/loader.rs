//! 単一 2 段階ワークスペース読込（`.workspace`・各種 DSL・`archsig.lock`・上書き解決）。

use crate::ast::archmap::ArchMapFile;
use crate::ast::law::LawFile;
use crate::ast::lock::LockFile;
use crate::ast::schema::SchemaFile;
use crate::ast::workspace::{LimitDecl, WorkspaceFile};
use crate::check::{CheckedBundle, check_bundle, resolve_rel_path, resolve_ws_root};
use crate::error::{LangError, LangResult};
use crate::fs_io::{read_bounded_opt_no_symlink, reject_symlink_if_exists, reject_symlink_rel};
use crate::parser::archmap::parse_archmap_file;
use crate::parser::law::parse_law_file;
use crate::parser::lock::parse_lock_file;
use crate::parser::schema::parse_schema_file;
use crate::parser::workspace::parse_workspace_file;
use crate::source_cache::SourceFileCache;
use crate::span::{SourceFile, Span};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// 単一ワークスペース／単独 DSL 群読込の設定。
#[derive(Clone, Debug)]
pub struct WorkspaceLoadOptions {
    pub max_file_bytes: Option<u64>,
    pub root_override: Option<PathBuf>,
    pub load_lock: bool,
    pub limits_override: BTreeMap<String, u64>,
    /// 上書き入力パス群（解決済みパス）。`Some` かつ非空のとき `ws_ast` 側の相対パス列より優先する。
    pub schema_overrides: Option<Vec<PathBuf>>,
    pub law_overrides: Option<Vec<PathBuf>>,
    pub map_overrides: Option<Vec<PathBuf>>,
}

impl Default for WorkspaceLoadOptions {
    fn default() -> Self {
        Self {
            max_file_bytes: None,
            root_override: None,
            load_lock: true,
            limits_override: BTreeMap::new(),
            schema_overrides: None,
            law_overrides: None,
            map_overrides: None,
        }
    }
}

/// 第 1 段階: パース済み AST 群＋ソースキャッシュ（`check_bundle` 実行前）。
#[derive(Clone, Debug)]
pub struct ParsedWorkspace {
    pub ws_path: Option<PathBuf>,
    pub ws_dir: PathBuf,
    pub root_dir: PathBuf,
    pub lock_path: PathBuf,
    pub ws_ast: WorkspaceFile,
    pub schema_paths: Vec<PathBuf>,
    pub law_paths: Vec<PathBuf>,
    pub map_paths: Vec<PathBuf>,
    pub schema_asts: Vec<SchemaFile>,
    pub law_asts: Vec<LawFile>,
    pub map_asts: Vec<ArchMapFile>,
    pub lock_ast: Option<LockFile>,
    pub files: Vec<SourceFile>,
    pub source_cache: SourceFileCache,
}

/// 第 2 段階: `check_bundle` 済みのワークスペースと共有 `SourceFileCache`。
#[derive(Clone, Debug)]
pub struct LoadedWorkspace {
    pub ws_path: Option<PathBuf>,
    pub ws_dir: PathBuf,
    pub root_dir: PathBuf,
    pub lock_path: PathBuf,
    pub bundle: CheckedBundle,
    pub source_cache: SourceFileCache,
}

impl ParsedWorkspace {
    /// 第 2 段階: 所有する AST 群を消費して静的検査済み `LoadedWorkspace` を構築する。
    pub fn check(self) -> LangResult<LoadedWorkspace> {
        let bundle = check_bundle(
            self.files,
            &self.ws_ast,
            &self.schema_asts,
            &self.law_asts,
            &self.map_asts,
            self.lock_ast,
        )?;
        Ok(LoadedWorkspace {
            ws_path: self.ws_path,
            ws_dir: self.ws_dir,
            root_dir: self.root_dir,
            lock_path: self.lock_path,
            bundle,
            source_cache: self.source_cache,
        })
    }

    /// 非破壊で変更前 `CheckedBundle` スナップショットを構築する（`tla ingest` の owner 解決・鮮度判定向け）。
    pub fn check_bundle_cloned(&self) -> LangResult<CheckedBundle> {
        check_bundle(
            self.files.clone(),
            &self.ws_ast,
            &self.schema_asts,
            &self.law_asts,
            &self.map_asts,
            self.lock_ast.clone(),
        )
    }
}

/// `archsig.workspace` パスとオプションから全 DSL を 1 回だけ読込・パースする。
pub fn parse_workspace_with_options(
    workspace_path: &Path,
    opts: &WorkspaceLoadOptions,
) -> LangResult<ParsedWorkspace> {
    let ws_dir = workspace_path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."))
        .to_path_buf();

    let mut files = Vec::new();
    let ws_src = read_source(workspace_path, 0, opts.max_file_bytes)?;
    let ws_ast = parse_workspace_file(&ws_src)?;
    files.push(ws_src);

    parse_workspace_body(
        Some(workspace_path.to_path_buf()),
        ws_dir,
        ws_ast,
        files,
        opts,
    )
}

/// `--workspace` なし・明示入力（`--schema`/`--law`/`--map`）向けの合成 `AdHoc` ワークスペースを読込・パースする。
pub fn parse_adhoc_workspace(
    base_dir: &Path,
    opts: &WorkspaceLoadOptions,
) -> LangResult<ParsedWorkspace> {
    let has_explicit = opts
        .schema_overrides
        .as_ref()
        .is_some_and(|v| !v.is_empty())
        || opts.law_overrides.as_ref().is_some_and(|v| !v.is_empty())
        || opts.map_overrides.as_ref().is_some_and(|v| !v.is_empty());
    if !has_explicit {
        return Err(LangError::invalid(
            "missing_workspace",
            "no `archsig.workspace` found and no `--schema`/`--law`/`--map` provided",
        )
        .with_path("archsig.workspace"));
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
    parse_workspace_body(None, base_dir.to_path_buf(), synth, Vec::new(), opts)
}

/// `archsig.workspace` から読込・パース・静的検査まで一括実行する。
pub fn load_workspace_with_options(
    workspace_path: &Path,
    opts: &WorkspaceLoadOptions,
) -> LangResult<LoadedWorkspace> {
    parse_workspace_with_options(workspace_path, opts)?.check()
}

fn parse_workspace_body(
    ws_path: Option<PathBuf>,
    ws_dir: PathBuf,
    mut ws_ast: WorkspaceFile,
    mut files: Vec<SourceFile>,
    opts: &WorkspaceLoadOptions,
) -> LangResult<ParsedWorkspace> {
    let schema_paths =
        resolve_input_list(&ws_dir, opts.schema_overrides.as_deref(), &ws_ast.schemas)?;
    let law_paths = resolve_input_list(&ws_dir, opts.law_overrides.as_deref(), &ws_ast.laws)?;
    let map_paths = resolve_input_list(&ws_dir, opts.map_overrides.as_deref(), &ws_ast.maps)?;

    for (k, v) in &opts.limits_override {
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

    let root_dir = match &opts.root_override {
        Some(r) => r.clone(),
        None => resolve_ws_root(&ws_dir, &ws_ast.root)?,
    };

    let mut schema_asts = Vec::with_capacity(schema_paths.len());
    for p in &schema_paths {
        let src = read_source(p, files.len(), opts.max_file_bytes)?;
        schema_asts.push(parse_schema_file(&src)?);
        files.push(src);
    }

    let mut law_asts = Vec::with_capacity(law_paths.len());
    for p in &law_paths {
        let src = read_source(p, files.len(), opts.max_file_bytes)?;
        law_asts.push(parse_law_file(&src)?);
        files.push(src);
    }

    let mut map_asts = Vec::with_capacity(map_paths.len());
    for p in &map_paths {
        let src = read_source(p, files.len(), opts.max_file_bytes)?;
        map_asts.push(parse_archmap_file(&src)?);
        files.push(src);
    }

    let lock_path = ws_dir.join("archsig.lock");
    let lock_ast = if opts.load_lock {
        // 壊れた symlink のすり抜け防止のため `.exists()` より前に検査する。
        reject_symlink_if_exists(&lock_path)?;
        if lock_path.exists() {
            let src = read_source(&lock_path, files.len(), opts.max_file_bytes)?;
            let parsed = parse_lock_file(&src)?;
            files.push(src);
            Some(parsed)
        } else {
            None
        }
    } else {
        None
    };

    Ok(ParsedWorkspace {
        ws_path,
        ws_dir,
        root_dir,
        lock_path,
        ws_ast,
        schema_paths,
        law_paths,
        map_paths,
        schema_asts,
        law_asts,
        map_asts,
        lock_ast,
        files,
        source_cache: SourceFileCache::for_limit(opts.max_file_bytes),
    })
}

fn resolve_input_list(
    ws_dir: &Path,
    overrides: Option<&[PathBuf]>,
    ws_rels: &[String],
) -> LangResult<Vec<PathBuf>> {
    if let Some(paths) = overrides
        && !paths.is_empty()
    {
        let mut out = Vec::with_capacity(paths.len());
        for p in paths {
            reject_symlink_if_exists(p)?;
            out.push(p.clone());
        }
        return Ok(out);
    }
    let mut out = Vec::with_capacity(ws_rels.len());
    for rel in ws_rels {
        let full = resolve_rel_path(ws_dir, rel)?;
        reject_symlink_rel(ws_dir, rel)?;
        out.push(full);
    }
    Ok(out)
}

fn read_source(path: &Path, id: usize, max_file_bytes: Option<u64>) -> LangResult<SourceFile> {
    let text = read_bounded_opt_no_symlink(path, max_file_bytes)?;
    Ok(SourceFile::new(id, path.display().to_string(), text))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    #[test]
    fn loader_respects_no_root_limits_and_relative_ws_name() {
        let dir = archsig_common::test_support::TempDir::new("ws_loader");
        fs::write(
            dir.path.join("s.atoms"),
            "schema S version 1 { entity E \"e\" { v: Z \"v\"; } }\n",
        )
        .unwrap();
        fs::write(dir.path.join("l.law"), "law L using S {}\n").unwrap();
        fs::write(
            dir.path.join("m.archmap"),
            "archmap M using S {\n  origin o observed via static_analysis @ \"src/a.rs:1\";\n  snapshot s1 by o { subject e1: E { v = 1; } }\n}\n",
        )
        .unwrap();
        fs::write(
            dir.path.join("archsig.workspace"),
            "workspace W {\n  root \"missing_root\";\n  schemas [\"s.atoms\"];\n  laws [\"l.law\"];\n  maps [\"m.archmap\"];\n}\n",
        )
        .unwrap();
        fs::write(dir.path.join("archsig.lock"), "invalid lock syntax\n").unwrap();

        let custom_root = dir.path.join("custom_src");
        let parsed = parse_workspace_with_options(
            &dir.path.join("archsig.workspace"),
            &WorkspaceLoadOptions {
                load_lock: false,
                root_override: Some(custom_root.clone()),
                limits_override: BTreeMap::from([("max_enum_points".to_owned(), 77)]),
                ..WorkspaceLoadOptions::default()
            },
        )
        .unwrap();
        assert!(parsed.lock_ast.is_none());
        assert_eq!(parsed.root_dir, custom_root);
        let loaded = parsed.check().unwrap();
        assert_eq!(loaded.bundle.workspace.limits.max_enum_points, 77);
    }

    #[test]
    fn loader_relative_filename_ws_uses_dot_dir_and_rejects_broken_lock_symlink() {
        let err_missing = load_workspace_with_options(
            Path::new("nonexistent_archsig.workspace"),
            &WorkspaceLoadOptions::default(),
        )
        .unwrap_err();
        assert_eq!(err_missing.code, "invalid_source_file");

        #[cfg(unix)]
        {
            let dir = archsig_common::test_support::TempDir::new("ws_broken_lock_sym");
            fs::write(
                dir.path.join("s.atoms"),
                "schema S version 1 { entity E \"e\" { v: Z \"v\"; } }\n",
            )
            .unwrap();
            fs::write(dir.path.join("l.law"), "law L using S {}\n").unwrap();
            fs::write(
                dir.path.join("m.archmap"),
                "archmap M using S {\n  origin o observed via static_analysis @ \"a.rs:1\";\n  snapshot s1 by o { subject e1: E { v = 1; } }\n}\n",
            )
            .unwrap();
            fs::write(
                dir.path.join("archsig.workspace"),
                "workspace W {\n  root \".\";\n  schemas [\"s.atoms\"];\n  laws [\"l.law\"];\n  maps [\"m.archmap\"];\n}\n",
            )
            .unwrap();
            std::os::unix::fs::symlink(
                dir.path.join("does_not_exist.lock"),
                dir.path.join("archsig.lock"),
            )
            .unwrap();

            let err = load_workspace_with_options(
                &dir.path.join("archsig.workspace"),
                &WorkspaceLoadOptions::default(),
            )
            .unwrap_err();
            assert_eq!(err.code, "symlink_forbidden");
        }
    }
}
