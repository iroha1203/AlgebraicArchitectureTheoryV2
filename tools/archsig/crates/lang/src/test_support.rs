//! インメモリおよび一時ディレクトリ上の DSL ワークスペース検証ヘルパ（テスト用）。

use crate::check::{CheckedBundle, check_bundle, load_workspace};
use crate::error::LangError;
use crate::parser::archmap::parse_archmap_file;
use crate::parser::law::parse_law_file;
use crate::parser::schema::parse_schema_file;
use crate::parser::workspace::parse_workspace_file;
use crate::span::SourceFile;
use std::fs;
use std::path::{Path, PathBuf};

/// 1 スキーマ・1 Law・1 ArchMap のインライン文字列を検査して結果を返す。
pub fn check_inline_result(
    schema: &str,
    law: &str,
    archmap: &str,
) -> Result<CheckedBundle, LangError> {
    check_inline_multi(schema, &[("a.law", law)], archmap)
}

/// 1 スキーマ・1 Law・1 ArchMap のインライン文字列を検査する（成功を前提とするテスト用）。
pub fn check_inline(schema: &str, law: &str, archmap: &str) -> CheckedBundle {
    check_inline_result(schema, law, archmap).expect("inline workspace check failed")
}

/// 1 スキーマ・複数 Law・1 ArchMap のインライン文字列を検査して結果を返す。
pub fn check_inline_multi(
    schema: &str,
    laws: &[(&str, &str)],
    archmap: &str,
) -> Result<CheckedBundle, LangError> {
    let law_list: Vec<String> = laws.iter().map(|(n, _)| format!("\"{n}\"")).collect();
    let ws = format!(
        "workspace Inline {{\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [{}];\n  maps [\"a.archmap\"];\n}}\n",
        law_list.join(", ")
    );
    let mut files = vec![
        SourceFile::new(0, "archsig.workspace", ws),
        SourceFile::new(1, "a.atoms", schema.to_owned()),
    ];
    let w = parse_workspace_file(&files[0])?;
    let s = parse_schema_file(&files[1])?;
    let mut parsed_laws = Vec::with_capacity(laws.len());
    for (i, (name, src)) in laws.iter().enumerate() {
        let sf = SourceFile::new(2 + i, *name, (*src).to_owned());
        parsed_laws.push(parse_law_file(&sf)?);
        files.push(sf);
    }
    let m_sf = SourceFile::new(2 + laws.len(), "a.archmap", archmap.to_owned());
    let m = parse_archmap_file(&m_sf)?;
    files.push(m_sf);
    check_bundle(files, &w, &[s], &parsed_laws, &[m], None)
}

/// 一時ディレクトリへワークスペース 4 ファイルを書き出して読み込む。
pub fn check_inline_in_dir(
    dir: &Path,
    schema: &str,
    law: &str,
    archmap: &str,
) -> Result<(PathBuf, CheckedBundle), LangError> {
    let ws = "workspace Inline {\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n}\n";
    let ws_path = dir.join("archsig.workspace");
    let write_file = |path: &Path, body: &str| {
        fs::write(path, body).map_err(|e| LangError::error("io_write_failed", e.to_string()))
    };
    write_file(&ws_path, ws)?;
    write_file(&dir.join("a.atoms"), schema)?;
    write_file(&dir.join("a.law"), law)?;
    write_file(&dir.join("a.archmap"), archmap)?;
    let checked = load_workspace(&ws_path)?;
    Ok((ws_path, checked))
}
