//! `archsig.workspace` 正規フォーマッタ。

use crate::ast::workspace::WorkspaceFile;
use crate::fmt::{format_quoted, push_doc_comments};
use std::fmt::Write;

pub fn format_workspace_file(ws: &WorkspaceFile) -> String {
    let mut out = String::new();
    push_doc_comments(&mut out, &ws.doc_comments, 0);
    let _ = writeln!(out, "workspace {} {{", ws.name);
    let _ = writeln!(out, "  root {};", format_quoted(&ws.root));
    write_path_list(&mut out, "schemas", &ws.schemas);
    write_path_list(&mut out, "laws", &ws.laws);
    write_path_list(&mut out, "maps", &ws.maps);
    if let Some(def) = &ws.default_snapshot {
        let _ = writeln!(out, "  default_snapshot {def};");
    }
    for lim in &ws.limits {
        let _ = writeln!(out, "  limit {} = {};", lim.key, lim.value);
    }
    out.push_str("}\n");
    out
}

fn write_path_list(out: &mut String, kw: &str, items: &[String]) {
    let quoted: Vec<String> = items.iter().map(|s| format_quoted(s)).collect();
    let _ = writeln!(out, "  {kw} [{}];", quoted.join(", "));
}
