//! Workspace DSL（`archsig.workspace`）パーサ（`inputs.md §1`）。

use crate::ast::workspace::{LimitDecl, WorkspaceFile};
use crate::error::LangResult;
use crate::lexer::{TokenKind, lex_source};
use crate::parser::Parser;
use crate::parser::types::parse_pos_u64;
use crate::span::SourceFile;

pub fn parse_workspace_file(file: &SourceFile) -> LangResult<WorkspaceFile> {
    let lex = lex_source(file)?;
    let mut p = Parser::new(file, &lex.tokens, &lex.doc_comments);
    let doc_comments = p.take_doc_comments()?;
    let start = p.peek().span.start;
    p.expect_kw("workspace")?;
    let (name, _) = p.expect_upper()?;
    p.expect(&TokenKind::LBrace)?;

    let mut root: Option<String> = None;
    let mut schemas: Option<Vec<String>> = None;
    let mut laws: Option<Vec<String>> = None;
    let mut maps: Option<Vec<String>> = None;
    let mut default_snapshot: Option<String> = None;
    let mut limits = Vec::new();
    let mut seen_limit = false;

    while *p.peek_kind() != TokenKind::RBrace {
        if p.eat_kw("root") {
            if seen_limit
                || root.is_some()
                || schemas.is_some()
                || laws.is_some()
                || maps.is_some()
                || default_snapshot.is_some()
            {
                return Err(p.err_here(
                    "syntax_error",
                    "duplicate or out-of-order `root` in workspace",
                ));
            }
            let (val, _) = p.expect_string()?;
            p.expect(&TokenKind::Semi)?;
            root = Some(val);
        } else if p.eat_kw("schemas") {
            if seen_limit || schemas.is_some() {
                return Err(p.err_here(
                    "syntax_error",
                    "duplicate or out-of-order `schemas` in workspace",
                ));
            }
            schemas = Some(parse_path_list(&mut p)?);
            p.expect(&TokenKind::Semi)?;
        } else if p.eat_kw("laws") {
            if seen_limit || laws.is_some() {
                return Err(p.err_here(
                    "syntax_error",
                    "duplicate or out-of-order `laws` in workspace",
                ));
            }
            laws = Some(parse_path_list(&mut p)?);
            p.expect(&TokenKind::Semi)?;
        } else if p.eat_kw("maps") {
            if seen_limit || maps.is_some() {
                return Err(p.err_here(
                    "syntax_error",
                    "duplicate or out-of-order `maps` in workspace",
                ));
            }
            maps = Some(parse_path_list(&mut p)?);
            p.expect(&TokenKind::Semi)?;
        } else if p.eat_kw("default_snapshot") {
            if seen_limit || default_snapshot.is_some() {
                return Err(p.err_here(
                    "syntax_error",
                    "duplicate or out-of-order `default_snapshot` in workspace",
                ));
            }
            let (snap, _) = p.expect_lower()?;
            p.expect(&TokenKind::Semi)?;
            default_snapshot = Some(snap);
        } else if p.at_kw("limit") {
            seen_limit = true;
            let l_start = p.peek().span.start;
            p.bump();
            let (key, _) = p.expect_lower()?;
            p.expect(&TokenKind::Eq)?;
            let (value, _) = parse_pos_u64(&mut p)?;
            p.expect(&TokenKind::Semi)?;
            limits.push(LimitDecl {
                key,
                value,
                span: p.span_from(l_start),
            });
        } else {
            return Err(p.err_here(
                "syntax_error",
                format!(
                    "unexpected token {} in workspace block",
                    p.peek_kind().describe()
                ),
            ));
        }
    }

    p.reject_unattached_doc_comments_before_current()?;
    p.expect(&TokenKind::RBrace)?;
    p.expect_eof()?;

    let root = root.ok_or_else(|| p.err_here("syntax_error", "workspace must declare `root`"))?;

    Ok(WorkspaceFile {
        doc_comments,
        name,
        root,
        schemas: schemas.unwrap_or_default(),
        laws: laws.unwrap_or_default(),
        maps: maps.unwrap_or_default(),
        default_snapshot,
        limits,
        span: p.span_from(start),
    })
}

fn parse_path_list(p: &mut Parser<'_>) -> LangResult<Vec<String>> {
    p.expect(&TokenKind::LBracket)?;
    let mut paths = Vec::new();
    while *p.peek_kind() != TokenKind::RBracket {
        let (path, _) = p.expect_string()?;
        paths.push(path);
        if !p.eat(&TokenKind::Comma) {
            break;
        }
    }
    p.expect(&TokenKind::RBracket)?;
    Ok(paths)
}
