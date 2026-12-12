//! 統一 I/O 言語正規フォーマッタ（`definitions.md §5`）。

pub mod archmap;
pub mod expr;
pub mod law;
pub mod lock;
pub mod schema;
pub mod workspace;

use crate::ast::types::{FpLit, Param, PrimitiveType, RatOrIntLit, TypeExpr, TypeExprKind};
use crate::check::value_type::normalize_rat;
use crate::digest::escape_str;
use crate::error::{LangError, LangResult};
use crate::parser::{
    archmap::parse_archmap_file, law::parse_law_file, lock::parse_lock_file,
    schema::parse_schema_file, workspace::parse_workspace_file,
};
use crate::span::SourceFile;
use num_bigint::{BigInt, Sign};
use num_integer::Integer;
use std::fmt::Write;
use std::path::Path;

pub(crate) fn push_indent(out: &mut String, indent: usize) {
    for _ in 0..indent {
        out.push_str("  ");
    }
}

pub(crate) fn push_doc_comments(out: &mut String, docs: &[String], indent: usize) {
    for d in docs {
        push_indent(out, indent);
        let trimmed = d.trim_end();
        if trimmed.is_empty() {
            out.push_str("///\n");
        } else {
            let _ = writeln!(out, "/// {trimmed}");
        }
    }
}

pub(crate) fn format_rat(num: &BigInt, den: &BigInt) -> String {
    let (n, d) = normalize_rat(num, den);
    format!("{n}/{d}")
}

pub(crate) fn format_rat_or_int(lit: &RatOrIntLit) -> String {
    match lit {
        RatOrIntLit::Int(n) => {
            if n.sign() == Sign::NoSign {
                "0".to_owned()
            } else {
                n.to_string()
            }
        }
        RatOrIntLit::Rat { num, den } => format_rat(num, den),
    }
}

pub(crate) fn format_fp_lit(fp: &FpLit) -> String {
    let p_int = BigInt::from(fp.modulus.clone());
    let mut r = fp.value.mod_floor(&p_int);
    if r.sign() == Sign::Minus {
        r += &p_int;
    }
    format!("{r} mod {}", fp.modulus)
}

pub(crate) fn format_quoted(s: &str) -> String {
    format!("\"{}\"", escape_str(s))
}

pub(crate) fn format_params(params: &[Param]) -> String {
    let parts: Vec<String> = params
        .iter()
        .map(|p| format!("{}: {}", p.name, format_type_expr(&p.ty)))
        .collect();
    parts.join(", ")
}

pub(crate) fn format_type_expr(ty: &TypeExpr) -> String {
    match &ty.kind {
        TypeExprKind::Primitive(prim) => match prim {
            PrimitiveType::Unit => "Unit".to_owned(),
            PrimitiveType::Bool => "Bool".to_owned(),
            PrimitiveType::Text => "Text".to_owned(),
            PrimitiveType::Z => "Z".to_owned(),
            PrimitiveType::Q => "Q".to_owned(),
            PrimitiveType::Fp(p) => format!("Fp({p})"),
        },
        TypeExprKind::Ref(tr) => format!("Ref<{}>", tr.joined()),
        TypeExprKind::Owned { target, owner } => {
            let o = match owner {
                crate::ast::types::OwnerVar::SelfOwner => "self",
                crate::ast::types::OwnerVar::Ident(s) => s.as_str(),
            };
            format!("Owned<{}, {o}>", target.joined())
        }
        TypeExprKind::Tuple(ts) => {
            let parts: Vec<String> = ts.iter().map(format_type_expr).collect();
            format!("({})", parts.join(", "))
        }
        TypeExprKind::List(t) => format!("List<{}>", format_type_expr(t)),
        TypeExprKind::Set(t) => format!("Set<{}>", format_type_expr(t)),
        TypeExprKind::Option(t) => format!("Option<{}>", format_type_expr(t)),
        TypeExprKind::Map(k, v) => {
            format!("Map<{}, {}>", format_type_expr(k), format_type_expr(v))
        }
        TypeExprKind::Fn { params, ret } => {
            let ps: Vec<String> = params.iter().map(format_type_expr).collect();
            format!("Fn<({}) -> {}>", ps.join(", "), format_type_expr(ret))
        }
        TypeExprKind::Named(tr) => tr.joined(),
    }
}

/// 拡張子（`.workspace` / `.atoms` / `.law` / `.archmap` / `.lock`）から DSL 種別を判定して正規フォーマットする。
pub fn format_dsl_by_ext(path: &Path, src_text: &str) -> LangResult<String> {
    let src = SourceFile::new(0, path.display().to_string(), src_text.to_owned());
    let ext = path.extension().and_then(|e| e.to_str()).unwrap_or("");
    let out = match ext {
        "workspace" => workspace::format_workspace_file(&parse_workspace_file(&src)?),
        "atoms" => schema::format_schema_file(&parse_schema_file(&src)?),
        "law" => law::format_law_file(&parse_law_file(&src)?),
        "archmap" => archmap::format_archmap_file(&parse_archmap_file(&src)?),
        "lock" => lock::format_lock_file(&parse_lock_file(&src)?),
        _ => {
            return Err(LangError::usage(
                "unsupported_fmt_extension",
                format!(
                    "cannot infer DSL format for `{}` (expected .workspace/.atoms/.law/.archmap/.lock)",
                    path.display()
                ),
            ));
        }
    };
    Ok(out)
}
