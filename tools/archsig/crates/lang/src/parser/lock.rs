//! `archsig.lock` パーサ（`inputs.md §4.1`）。

use crate::ast::lock::{LockAnchorEntry, LockFile, LockSchemaEntry, LockSourceEntry};
use crate::error::LangResult;
use crate::lexer::{TokenKind, lex_source};
use crate::parser::Parser;
use crate::parser::types::{parse_nonneg_u64, parse_pos_u64};
use crate::span::SourceFile;

pub fn parse_lock_file(file: &SourceFile) -> LangResult<LockFile> {
    let lex = lex_source(file)?;
    let mut p = Parser::new(file, &lex.tokens, &lex.doc_comments);
    let start = p.peek().span.start;
    p.expect_kw("lock")?;
    p.expect_kw("version")?;
    let (version, _) = parse_pos_u64(&mut p)?;
    if version != 1 {
        return Err(p.err_here(
            "unsupported_lock_version",
            format!("unsupported archsig.lock version {version} (expected 1)"),
        ));
    }
    p.expect(&TokenKind::LBrace)?;

    let mut schemas = Vec::new();
    let mut seen_schemas = std::collections::BTreeSet::new();
    let mut sources = Vec::new();
    let mut seen_sources = std::collections::BTreeSet::new();

    while *p.peek_kind() != TokenKind::RBrace {
        if p.at_kw("schema") {
            let s_start = p.peek().span.start;
            p.bump();
            let (name, name_span) = p.expect_upper()?;
            if !seen_schemas.insert(name.clone()) {
                return Err(p.err_at(
                    name_span,
                    "invalid_lock",
                    format!("duplicate schema entry `{name}` in archsig.lock"),
                ));
            }
            p.expect_kw("version")?;
            let (ver, _) = parse_pos_u64(&mut p)?;
            let (kw_dig, dig_span) = p.expect_lower()?;
            if kw_dig != "digest" {
                return Err(p.err_at(
                    dig_span,
                    "syntax_error",
                    format!("expected `digest`, found `{kw_dig}`"),
                ));
            }
            let (digest, _) = p.expect_string()?;
            p.expect(&TokenKind::Semi)?;
            schemas.push(LockSchemaEntry {
                name,
                version: ver,
                digest,
                span: p.span_from(s_start),
            });
        } else if matches!(p.peek_kind(), TokenKind::LowerIdent(s) if s == "source") {
            let src = parse_lock_source(&mut p)?;
            if !seen_sources.insert(src.path.clone()) {
                return Err(p.err_at(
                    src.span,
                    "invalid_lock",
                    format!("duplicate source entry `{}` in archsig.lock", src.path),
                ));
            }
            sources.push(src);
        } else {
            return Err(p.err_here(
                "syntax_error",
                format!(
                    "expected `schema` or `source` in lock file, found {}",
                    p.peek_kind().describe()
                ),
            ));
        }
    }

    p.expect(&TokenKind::RBrace)?;
    p.expect_eof()?;
    Ok(LockFile {
        version,
        schemas,
        sources,
        span: p.span_from(start),
    })
}

fn parse_lock_source(p: &mut Parser<'_>) -> LangResult<LockSourceEntry> {
    let start = p.peek().span.start;
    p.bump(); // `source`
    let (path, _) = p.expect_string()?;
    p.expect(&TokenKind::LBrace)?;

    let (k1, s1) = p.expect_lower()?;
    if k1 != "digest" {
        return Err(p.err_at(
            s1,
            "syntax_error",
            format!("expected `digest`, found `{k1}`"),
        ));
    }
    let (digest, _) = p.expect_string()?;
    p.expect(&TokenKind::Semi)?;

    let (k2, s2) = p.expect_lower()?;
    if k2 != "bytes" {
        return Err(p.err_at(
            s2,
            "syntax_error",
            format!("expected `bytes`, found `{k2}`"),
        ));
    }
    let (bytes, _) = parse_nonneg_u64(p)?;
    p.expect(&TokenKind::Semi)?;

    let mut anchors = Vec::new();
    let mut seen_anchors = std::collections::BTreeSet::new();
    while *p.peek_kind() != TokenKind::RBrace {
        let a_start = p.peek().span.start;
        let (ka, sa) = p.expect_lower()?;
        if ka != "anchor" {
            return Err(p.err_at(
                sa,
                "syntax_error",
                format!("expected `anchor`, found `{ka}`"),
            ));
        }
        let (range_label, label_span) = p.expect_string()?;
        if !seen_anchors.insert(range_label.clone()) {
            return Err(p.err_at(
                label_span,
                "invalid_lock",
                format!("duplicate anchor entry `{range_label}` in source `{path}`"),
            ));
        }
        let (kb, sb) = p.expect_lower()?;
        if kb != "byte_span" {
            return Err(p.err_at(
                sb,
                "syntax_error",
                format!("expected `byte_span`, found `{kb}`"),
            ));
        }
        let (bs_start, _) = parse_nonneg_u64(p)?;
        p.expect(&TokenKind::DotDot)?;
        let (bs_end, _) = parse_nonneg_u64(p)?;
        let (ke, se) = p.expect_lower()?;
        if ke != "excerpt_digest" {
            return Err(p.err_at(
                se,
                "syntax_error",
                format!("expected `excerpt_digest`, found `{ke}`"),
            ));
        }
        let (excerpt_digest, _) = p.expect_string()?;
        p.expect(&TokenKind::Semi)?;
        anchors.push(LockAnchorEntry {
            range_label,
            start: usize::try_from(bs_start).map_err(|_| {
                p.err_at(
                    a_start_span(p, a_start),
                    "integer_overflow",
                    "byte_span start exceeds usize",
                )
            })?,
            end: usize::try_from(bs_end).map_err(|_| {
                p.err_at(
                    a_start_span(p, a_start),
                    "integer_overflow",
                    "byte_span end exceeds usize",
                )
            })?,
            excerpt_digest,
            span: p.span_from(a_start),
        });
    }
    p.expect(&TokenKind::RBrace)?;
    Ok(LockSourceEntry {
        path,
        digest,
        bytes,
        anchors,
        span: p.span_from(start),
    })
}

fn a_start_span(p: &Parser<'_>, start: usize) -> crate::span::Span {
    p.span_from(start)
}
