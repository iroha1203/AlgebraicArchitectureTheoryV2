//! CLI / ツール向けの統一 DSL 断片パーサ群。

use crate::ast::archmap::{BranchVal, SourceAnchor, TraceEntry, ValueExpr};
use crate::ast::expr::Expr;
use crate::ast::types::{Param, TypeExpr, TypeRef};
use crate::error::{LangError, LangResult};
use crate::lexer::{TokenKind, lex_source};
use crate::parser::Parser;
use crate::parser::archmap::{parse_source_anchor_raw, parse_trace_entry, parse_value_expr};
use crate::parser::expr::parse_expr;
use crate::parser::types::{parse_field_key, parse_param, parse_type_expr, parse_type_ref};
use crate::span::{SourceFile, Span};

fn parse_fragment<T>(
    label: &str,
    src_text: &str,
    f: impl FnOnce(&mut Parser<'_>) -> LangResult<T>,
) -> LangResult<T> {
    let src = SourceFile::new(0, label.to_owned(), src_text.to_owned());
    let lex = lex_source(&src)?;
    let mut p = Parser::new(&src, &lex.tokens, &lex.doc_comments);
    let val = f(&mut p)?;
    p.expect_eof()?;
    Ok(val)
}

pub fn parse_source_anchor_fragment(raw: &str) -> LangResult<SourceAnchor> {
    let sp = Span::new(0, 0, 0);
    parse_source_anchor_raw(raw, sp, |code, msg| {
        LangError::invalid(code, msg).with_span(sp)
    })
}

pub fn parse_value_expr_str(raw: &str) -> LangResult<ValueExpr> {
    parse_fragment("<fragment:value_expr>", raw, parse_value_expr)
}

pub fn parse_value_or_expr_str(raw: &str) -> LangResult<BranchVal> {
    if let Ok(v) = parse_value_expr_str(raw) {
        Ok(BranchVal::Value(v))
    } else {
        Ok(BranchVal::Expr(parse_expr_str(raw)?))
    }
}

pub fn parse_type_ref_str(raw: &str) -> LangResult<TypeRef> {
    parse_fragment("<fragment:TypeRef>", raw, parse_type_ref)
}

pub fn parse_type_expr_str(raw: &str) -> LangResult<TypeExpr> {
    parse_fragment("<fragment:TypeExpr>", raw, parse_type_expr)
}

pub fn parse_param_str(raw: &str) -> LangResult<Param> {
    parse_fragment("<fragment:param>", raw, parse_param)
}

pub fn parse_expr_str(raw: &str) -> LangResult<Expr> {
    parse_fragment("<fragment:expr>", raw, parse_expr)
}

pub fn parse_complete_where_str(raw: &str) -> LangResult<(String, String)> {
    parse_fragment("<fragment:complete_where>", raw, |p| {
        let (field, _) = parse_field_key(p)?;
        p.expect(&TokenKind::EqEq)?;
        let (subj, _) = p.expect_lower()?;
        Ok((field, subj))
    })
}

pub fn parse_trace_entry_str(raw: &str) -> LangResult<TraceEntry> {
    let t = raw.trim();
    let normalized = if t.ends_with(';') {
        t.to_owned()
    } else if let Some((lhs, rhs)) = split_top_level_eq(t) {
        format!("{lhs} => {rhs};")
    } else {
        format!("{t};")
    };
    parse_fragment("<fragment:trace_entry>", &normalized, parse_trace_entry)
}

fn split_top_level_eq(s: &str) -> Option<(&str, &str)> {
    let mut depth = 0i32;
    let mut in_str = false;
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' && (i == 0 || bytes[i - 1] != b'\\') {
            in_str = !in_str;
        } else if !in_str {
            match b {
                b'[' | b'(' | b'{' => depth += 1,
                b']' | b')' | b'}' => depth -= 1,
                b'=' if depth == 0 => {
                    if i + 1 < bytes.len() && bytes[i + 1] == b'>' {
                        return None;
                    }
                    if i + 1 < bytes.len() && bytes[i + 1] == b'=' {
                        i += 2;
                        continue;
                    }
                    return Some((s[..i].trim(), s[i + 1..].trim()));
                }
                _ => {}
            }
        }
        i += 1;
    }
    None
}
