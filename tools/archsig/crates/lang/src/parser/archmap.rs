//! Observation DSL（`*.archmap`）パーサ（`inputs.md §2`）。

use crate::ast::archmap::{
    ArchMapFile, ArchMapItem, ArchMapModule, BranchAssign, BranchDecl, BranchVal, CandidateDecl,
    CompleteDecl, FieldAssign, InterpretationDecl, OriginDecl, OriginKind, OriginMode, RemoveDecl,
    SnapshotDecl, SnapshotItem, SourceAnchor, SubjectDecl, TraceDecl, TraceEntry, TraceStep,
    UpdateDecl, ValueExpr, ValueExprKind,
};
use crate::ast::types::RatOrIntLit;
use crate::error::{LangError, LangResult};
use crate::lexer::{TokenKind, lex_source};
use crate::parser::Parser;
use crate::parser::expr::parse_expr;
use crate::parser::types::{
    parse_field_key, parse_fp_lit_after_signed_int, parse_opt_paren_params, parse_signed_number,
    parse_type_expr, parse_type_ref,
};
use crate::span::{SourceFile, Span};

pub fn parse_archmap_file(file: &SourceFile) -> LangResult<ArchMapFile> {
    let lex = lex_source(file)?;
    let mut p = Parser::new(file, &lex.tokens, &lex.doc_comments);
    let mut modules = Vec::new();
    while !p.at_eof() {
        modules.push(parse_archmap_module(&mut p)?);
    }
    if modules.is_empty() {
        return Err(p.err_here(
            "syntax_error",
            "archmap file must contain at least one `archmap` declaration",
        ));
    }
    p.expect_eof()?;
    Ok(ArchMapFile { modules })
}

fn parse_archmap_module(p: &mut Parser<'_>) -> LangResult<ArchMapModule> {
    let doc_comments = p.take_doc_comments()?;
    let start = p.peek().span.start;
    p.expect_kw("archmap")?;
    let (name, _) = p.expect_upper()?;
    p.expect_kw("using")?;
    let mut using_schemas = vec![p.expect_upper()?.0];
    while p.eat(&TokenKind::Comma) {
        using_schemas.push(p.expect_upper()?.0);
    }
    p.expect(&TokenKind::LBrace)?;
    let mut items = Vec::new();
    while *p.peek_kind() != TokenKind::RBrace {
        items.push(parse_archmap_item(p)?);
    }
    p.reject_unattached_doc_comments_before_current()?;
    p.expect(&TokenKind::RBrace)?;
    Ok(ArchMapModule {
        doc_comments,
        name,
        using_schemas,
        items,
        span: p.span_from(start),
    })
}

fn parse_archmap_item(p: &mut Parser<'_>) -> LangResult<ArchMapItem> {
    let doc_comments = p.take_doc_comments()?;
    if p.at_kw("origin") {
        Ok(ArchMapItem::Origin(parse_origin_decl(p, doc_comments)?))
    } else if p.at_kw("snapshot") {
        Ok(ArchMapItem::Snapshot(parse_snapshot_decl(p, doc_comments)?))
    } else if p.at_kw("interpretation") {
        Ok(ArchMapItem::Interpretation(parse_interpretation_decl(
            p,
            doc_comments,
        )?))
    } else if p.at_kw("trace") {
        Ok(ArchMapItem::Trace(parse_trace_decl(p, doc_comments)?))
    } else {
        Err(p.err_here(
            "syntax_error",
            format!(
                "expected `origin`, `snapshot`, `interpretation`, or `trace`, found {}",
                p.peek_kind().describe()
            ),
        ))
    }
}

pub fn parse_source_anchor_str(p: &Parser<'_>, raw: &str, span: Span) -> LangResult<SourceAnchor> {
    parse_source_anchor_raw(raw, span, |code, msg| p.err_at(span, code, msg))
}

pub(crate) fn parse_source_anchor_raw(
    raw: &str,
    span: Span,
    make_err: impl Fn(&str, String) -> LangError,
) -> LangResult<SourceAnchor> {
    if raw.is_empty() || raw.starts_with('/') || raw.ends_with('/') || raw.contains('\\') {
        return Err(make_err(
            "invalid_source_anchor",
            format!("source anchor `{raw}` must be a normalized relative path"),
        ));
    }
    let (path_part, range_part) = match raw.rsplit_once(':') {
        Some((path, range)) => (path, Some(range)),
        None => (raw, None),
    };
    if path_part.is_empty()
        || path_part.starts_with('/')
        || path_part.ends_with('/')
        || (path_part
            .as_bytes()
            .first()
            .is_some_and(u8::is_ascii_alphabetic)
            && path_part.as_bytes().get(1) == Some(&b':'))
        || path_part
            .split('/')
            .any(|seg| seg.is_empty() || seg == "." || seg == "..")
    {
        return Err(make_err(
            "invalid_source_anchor",
            format!("invalid path in source anchor `{raw}`"),
        ));
    }
    let (line_start, line_end) = if let Some(range) = range_part {
        if let Some((a, b)) = range.split_once('-') {
            let l1 = parse_strict_pos_usize_raw(a, raw, &make_err)?;
            let l2 = parse_strict_pos_usize_raw(b, raw, &make_err)?;
            if l1 > l2 {
                return Err(make_err(
                    "invalid_source_anchor",
                    format!("line range `{l1}-{l2}` in `{raw}` has start > end"),
                ));
            }
            (Some(l1), Some(l2))
        } else {
            let l = parse_strict_pos_usize_raw(range, raw, &make_err)?;
            (Some(l), Some(l))
        }
    } else {
        (None, None)
    };
    Ok(SourceAnchor {
        raw: raw.to_owned(),
        path: path_part.to_owned(),
        line_start,
        line_end,
        span,
    })
}

fn parse_strict_pos_usize_raw(
    s: &str,
    full_anchor: &str,
    make_err: &impl Fn(&str, String) -> LangError,
) -> LangResult<usize> {
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) || (s.len() > 1 && s.starts_with('0'))
    {
        return Err(make_err(
            "invalid_source_anchor",
            format!("invalid 1-based line number `{s}` in source anchor `{full_anchor}`"),
        ));
    }
    let v: usize = s.parse().map_err(|_| {
        make_err(
            "invalid_source_anchor",
            format!("line number `{s}` overflows usize in `{full_anchor}`"),
        )
    })?;
    if v == 0 {
        return Err(make_err(
            "invalid_source_anchor",
            format!("line number in `{full_anchor}` must be >= 1"),
        ));
    }
    Ok(v)
}

fn parse_origin_decl(p: &mut Parser<'_>, doc_comments: Vec<String>) -> LangResult<OriginDecl> {
    let start = p.peek().span.start;
    p.expect_kw("origin")?;
    let (id, _) = p.expect_lower()?;
    let mode = if p.eat_kw("observed") {
        OriginMode::Observed
    } else if p.eat_kw("proposed") {
        OriginMode::Proposed
    } else if p.eat_kw("specification") {
        OriginMode::Specification
    } else {
        return Err(p.err_here(
            "syntax_error",
            format!(
                "expected `observed`, `proposed`, or `specification`, found {}",
                p.peek_kind().describe()
            ),
        ));
    };
    p.expect_kw("via")?;
    let kind = if p.eat_kw("static_analysis") {
        OriginKind::StaticAnalysis
    } else if p.eat_kw("runtime_observation") {
        OriginKind::RuntimeObservation
    } else if p.eat_kw("llm_candidate") {
        OriginKind::LlmCandidate
    } else if p.eat_kw("human_adopted") {
        OriginKind::HumanAdopted
    } else {
        return Err(p.err_here(
            "syntax_error",
            format!(
                "expected origin kind (`static_analysis`, `runtime_observation`, `llm_candidate`, `human_adopted`), found {}",
                p.peek_kind().describe()
            ),
        ));
    };
    let anchor = if p.eat(&TokenKind::At) {
        let (raw, a_span) = p.expect_string()?;
        Some(parse_source_anchor_str(p, &raw, a_span)?)
    } else {
        None
    };
    let note = if p.eat_kw("note") {
        Some(p.expect_string()?.0)
    } else {
        None
    };
    p.expect(&TokenKind::Semi)?;
    Ok(OriginDecl {
        doc_comments,
        id,
        mode,
        kind,
        anchor,
        note,
        span: p.span_from(start),
    })
}

fn parse_snapshot_decl(p: &mut Parser<'_>, doc_comments: Vec<String>) -> LangResult<SnapshotDecl> {
    let start = p.peek().span.start;
    p.expect_kw("snapshot")?;
    let (id, _) = p.expect_lower()?;
    let extends = if p.eat_kw("extends") {
        Some(p.expect_lower()?.0)
    } else {
        None
    };
    p.expect_kw("by")?;
    let (by_origin, _) = p.expect_lower()?;
    p.expect(&TokenKind::LBrace)?;
    let mut items = Vec::new();
    while *p.peek_kind() != TokenKind::RBrace {
        items.push(parse_snapshot_item(p)?);
    }
    p.reject_unattached_doc_comments_before_current()?;
    p.expect(&TokenKind::RBrace)?;
    Ok(SnapshotDecl {
        doc_comments,
        id,
        extends,
        by_origin,
        items,
        span: p.span_from(start),
    })
}

fn parse_snapshot_item(p: &mut Parser<'_>) -> LangResult<SnapshotItem> {
    if p.at_kw("subject") {
        let doc_comments = p.take_doc_comments()?;
        Ok(SnapshotItem::Subject(parse_subject_decl(p, doc_comments)?))
    } else if p.at_kw("update") {
        p.reject_unattached_doc_comments_before_current()?;
        Ok(SnapshotItem::Update(parse_update_decl(p)?))
    } else if p.at_kw("remove") {
        p.reject_unattached_doc_comments_before_current()?;
        Ok(SnapshotItem::Remove(parse_remove_decl(p)?))
    } else if p.at_kw("candidate") {
        p.reject_unattached_doc_comments_before_current()?;
        Ok(SnapshotItem::Candidate(parse_candidate_decl(p)?))
    } else if matches!(p.peek_kind(), TokenKind::LowerIdent(s) if s == "complete") {
        p.reject_unattached_doc_comments_before_current()?;
        Ok(SnapshotItem::Complete(parse_complete_decl(p)?))
    } else {
        Err(p.err_here(
            "syntax_error",
            format!(
                "expected `subject`, `update`, `remove`, `candidate`, or `complete`, found {}",
                p.peek_kind().describe()
            ),
        ))
    }
}

fn parse_complete_decl(p: &mut Parser<'_>) -> LangResult<CompleteDecl> {
    let start = p.peek().span.start;
    p.bump(); // contextual keyword `complete`
    let ty = parse_type_ref(p)?;
    let (filter_field, filter_subject) = if p.eat_kw("where") {
        let (field, _) = parse_field_key(p)?;
        p.expect(&TokenKind::EqEq)?;
        let (subj, _) = p.expect_lower()?;
        (Some(field), Some(subj))
    } else {
        (None, None)
    };
    let (by_opt, anchor) = parse_opt_by_and_anchor(p)?;
    let by_origin = by_opt.ok_or_else(|| {
        p.err_here(
            "syntax_error",
            "expected `by <origin>` on `complete` declaration",
        )
    })?;
    p.expect(&TokenKind::Semi)?;
    Ok(CompleteDecl {
        ty,
        filter_field,
        filter_subject,
        by_origin,
        anchor,
        span: p.span_from(start),
    })
}

fn parse_opt_anchor(p: &mut Parser<'_>) -> LangResult<Option<SourceAnchor>> {
    if p.eat(&TokenKind::At) {
        let (raw, a_span) = p.expect_string()?;
        Ok(Some(parse_source_anchor_str(p, &raw, a_span)?))
    } else {
        Ok(None)
    }
}

fn parse_opt_by_and_anchor(
    p: &mut Parser<'_>,
) -> LangResult<(Option<String>, Option<SourceAnchor>)> {
    let mut by_origin = None;
    let mut anchor = None;
    loop {
        if by_origin.is_none() && p.eat_kw("by") {
            by_origin = Some(p.expect_lower()?.0);
        } else if anchor.is_none() && *p.peek_kind() == TokenKind::At {
            anchor = parse_opt_anchor(p)?;
        } else {
            break;
        }
    }
    Ok((by_origin, anchor))
}

fn parse_field_assign(p: &mut Parser<'_>) -> LangResult<FieldAssign> {
    let start = p.peek().span.start;
    let (field, _) = parse_field_key(p)?;
    p.expect(&TokenKind::Eq)?;
    let value = parse_value_expr(p)?;
    let (by_origin, anchor) = parse_opt_by_and_anchor(p)?;
    p.expect(&TokenKind::Semi)?;
    Ok(FieldAssign {
        field,
        value,
        by_origin,
        anchor,
        span: p.span_from(start),
    })
}

fn parse_subject_decl(p: &mut Parser<'_>, doc_comments: Vec<String>) -> LangResult<SubjectDecl> {
    let start = p.peek().span.start;
    p.expect_kw("subject")?;
    let (id, _) = p.expect_lower()?;
    p.expect(&TokenKind::Colon)?;
    let ty = parse_type_ref(p)?;
    let owned_by = if p.eat_kw("owned") {
        p.expect_kw("by")?;
        Some(p.expect_lower()?.0)
    } else {
        None
    };
    let (by_origin, anchor) = parse_opt_by_and_anchor(p)?;
    p.expect(&TokenKind::LBrace)?;
    let mut assigns = Vec::new();
    while *p.peek_kind() != TokenKind::RBrace {
        assigns.push(parse_field_assign(p)?);
    }
    p.reject_unattached_doc_comments_before_current()?;
    p.expect(&TokenKind::RBrace)?;
    Ok(SubjectDecl {
        doc_comments,
        id,
        ty,
        owned_by,
        by_origin,
        anchor,
        assigns,
        span: p.span_from(start),
    })
}

fn parse_update_decl(p: &mut Parser<'_>) -> LangResult<UpdateDecl> {
    let start = p.peek().span.start;
    p.expect_kw("update")?;
    let (subject, _) = p.expect_lower()?;
    let (by_origin, anchor) = parse_opt_by_and_anchor(p)?;
    p.expect(&TokenKind::LBrace)?;
    let mut assigns = Vec::new();
    while *p.peek_kind() != TokenKind::RBrace {
        assigns.push(parse_field_assign(p)?);
    }
    p.expect(&TokenKind::RBrace)?;
    Ok(UpdateDecl {
        subject,
        by_origin,
        anchor,
        assigns,
        span: p.span_from(start),
    })
}

fn parse_remove_decl(p: &mut Parser<'_>) -> LangResult<RemoveDecl> {
    let start = p.peek().span.start;
    p.expect_kw("remove")?;
    if p.eat_kw("subject") {
        let (subject, _) = p.expect_lower()?;
        p.expect(&TokenKind::Semi)?;
        Ok(RemoveDecl::Subject {
            subject,
            span: p.span_from(start),
        })
    } else if p.eat_kw("candidate") {
        if p.eat_kw("alias") {
            let (lhs, _) = p.expect_lower()?;
            p.expect(&TokenKind::EqEq)?;
            let (rhs, _) = p.expect_lower()?;
            let by_origin = if p.eat_kw("by") {
                Some(p.expect_lower()?.0)
            } else {
                None
            };
            p.expect(&TokenKind::Semi)?;
            Ok(RemoveDecl::CandidateAlias {
                lhs,
                rhs,
                by_origin,
                span: p.span_from(start),
            })
        } else {
            let (subject, _) = p.expect_lower()?;
            p.expect(&TokenKind::Dot)?;
            let (field, _) = parse_field_key(p)?;
            let by_origin = if p.eat_kw("by") {
                Some(p.expect_lower()?.0)
            } else {
                None
            };
            p.expect(&TokenKind::Semi)?;
            Ok(RemoveDecl::CandidateField {
                subject,
                field,
                by_origin,
                span: p.span_from(start),
            })
        }
    } else if matches!(p.peek_kind(), TokenKind::LowerIdent(s) if s == "complete") {
        p.bump();
        let ty = parse_type_ref(p)?;
        let (filter_field, filter_subject) = if p.eat_kw("where") {
            let (field, _) = parse_field_key(p)?;
            p.expect(&TokenKind::EqEq)?;
            let (subj, _) = p.expect_lower()?;
            (Some(field), Some(subj))
        } else {
            (None, None)
        };
        p.expect(&TokenKind::Semi)?;
        Ok(RemoveDecl::Complete {
            ty,
            filter_field,
            filter_subject,
            span: p.span_from(start),
        })
    } else {
        let (subject, _) = p.expect_lower()?;
        p.expect(&TokenKind::Dot)?;
        let (field, _) = parse_field_key(p)?;
        p.expect(&TokenKind::Semi)?;
        Ok(RemoveDecl::Field {
            subject,
            field,
            span: p.span_from(start),
        })
    }
}

fn parse_candidate_decl(p: &mut Parser<'_>) -> LangResult<CandidateDecl> {
    let start = p.peek().span.start;
    p.expect_kw("candidate")?;
    if p.eat_kw("alias") {
        let (lhs, _) = p.expect_lower()?;
        p.expect(&TokenKind::EqEq)?;
        let (rhs, _) = p.expect_lower()?;
        p.expect_kw("by")?;
        let (by_origin, _) = p.expect_lower()?;
        let anchor = parse_opt_anchor(p)?;
        p.expect(&TokenKind::Semi)?;
        Ok(CandidateDecl::Alias {
            lhs,
            rhs,
            by_origin,
            anchor,
            span: p.span_from(start),
        })
    } else {
        let (subject, _) = p.expect_lower()?;
        p.expect(&TokenKind::Dot)?;
        let (field, _) = parse_field_key(p)?;
        p.expect(&TokenKind::Eq)?;
        let value = parse_value_expr(p)?;
        p.expect_kw("by")?;
        let (by_origin, _) = p.expect_lower()?;
        let anchor = parse_opt_anchor(p)?;
        p.expect(&TokenKind::Semi)?;
        Ok(CandidateDecl::Field {
            subject,
            field,
            value: Box::new(value),
            by_origin,
            anchor,
            span: p.span_from(start),
        })
    }
}

fn parse_interpretation_decl(
    p: &mut Parser<'_>,
    doc_comments: Vec<String>,
) -> LangResult<InterpretationDecl> {
    let start = p.peek().span.start;
    p.expect_kw("interpretation")?;
    let (id, _) = p.expect_lower()?;
    p.expect_kw("on")?;
    let (on_snapshot, _) = p.expect_lower()?;
    p.expect(&TokenKind::LBrace)?;
    let mut branches = Vec::new();
    while *p.peek_kind() != TokenKind::RBrace {
        branches.push(parse_branch_decl(p)?);
    }
    if branches.is_empty() {
        return Err(p.err_here(
            "empty_interpretation_branches",
            format!("interpretation `{id}` must declare at least one `branch`"),
        ));
    }
    p.expect(&TokenKind::RBrace)?;
    Ok(InterpretationDecl {
        doc_comments,
        id,
        on_snapshot,
        branches,
        span: p.span_from(start),
    })
}

fn parse_branch_decl(p: &mut Parser<'_>) -> LangResult<BranchDecl> {
    let start = p.peek().span.start;
    p.expect_kw("branch")?;
    let (id, _) = p.expect_lower()?;
    let params = if *p.peek_kind() == TokenKind::LParen {
        parse_opt_paren_params(p)?
    } else {
        Vec::new()
    };
    let where_expr = if p.eat_kw("where") {
        Some(parse_expr(p)?)
    } else {
        None
    };
    p.expect_kw("by")?;
    let (by_origin, _) = p.expect_lower()?;
    let anchor = parse_opt_anchor(p)?;
    p.expect(&TokenKind::LBrace)?;
    let mut assigns = Vec::new();
    while *p.peek_kind() != TokenKind::RBrace {
        let a_start = p.peek().span.start;
        let (subject, _) = p.expect_lower()?;
        p.expect(&TokenKind::Dot)?;
        let (field, _) = parse_field_key(p)?;
        p.expect(&TokenKind::Eq)?;
        let cp = p.checkpoint();
        let value = match parse_value_expr(p) {
            Ok(v) if matches!(p.peek_kind(), TokenKind::Semi | TokenKind::At) => {
                BranchVal::Value(v)
            }
            _ => {
                p.restore(cp);
                BranchVal::Expr(parse_expr(p)?)
            }
        };
        let assign_anchor = parse_opt_anchor(p)?;
        p.expect(&TokenKind::Semi)?;
        assigns.push(BranchAssign {
            subject,
            field,
            value,
            anchor: assign_anchor,
            span: p.span_from(a_start),
        });
    }
    p.expect(&TokenKind::RBrace)?;
    Ok(BranchDecl {
        id,
        params,
        where_expr,
        by_origin,
        anchor,
        assigns,
        span: p.span_from(start),
    })
}

fn parse_trace_decl(p: &mut Parser<'_>, doc_comments: Vec<String>) -> LangResult<TraceDecl> {
    let start = p.peek().span.start;
    p.expect_kw("trace")?;
    let (id, _) = p.expect_lower()?;
    p.expect_kw("on")?;
    let mut on_types = vec![parse_type_ref(p)?];
    while p.eat(&TokenKind::Comma) {
        on_types.push(parse_type_ref(p)?);
    }
    let subject = if p.eat_kw("subject") {
        Some(p.expect_lower()?.0)
    } else {
        None
    };
    p.expect_kw("observing")?;
    let observing = parse_type_expr(p)?;
    p.expect_kw("by")?;
    let (by_origin, _) = p.expect_lower()?;
    let anchor = parse_opt_anchor(p)?;
    p.expect(&TokenKind::LBrace)?;
    let mut entries = Vec::new();
    while *p.peek_kind() != TokenKind::RBrace {
        entries.push(parse_trace_entry(p)?);
    }
    if entries.is_empty() {
        return Err(p.err_here(
            "syntax_error",
            format!("trace `{id}` must contain at least one entry"),
        ));
    }
    p.expect(&TokenKind::RBrace)?;
    Ok(TraceDecl {
        doc_comments,
        id,
        on_types,
        subject,
        observing,
        by_origin,
        anchor,
        entries,
        span: p.span_from(start),
    })
}

pub fn parse_trace_entry(p: &mut Parser<'_>) -> LangResult<TraceEntry> {
    let start = p.peek().span.start;
    p.expect(&TokenKind::LBracket)?;
    let mut steps = Vec::new();
    if *p.peek_kind() != TokenKind::RBracket {
        steps.push(parse_trace_step(p)?);
        while p.eat(&TokenKind::Comma) {
            steps.push(parse_trace_step(p)?);
        }
    }
    p.expect(&TokenKind::RBracket)?;
    p.expect(&TokenKind::FatArrow)?;
    let output = parse_value_expr(p)?;
    p.expect(&TokenKind::Semi)?;
    Ok(TraceEntry {
        steps,
        output,
        span: p.span_from(start),
    })
}

fn parse_trace_step(p: &mut Parser<'_>) -> LangResult<TraceStep> {
    let start = p.peek().span.start;
    let (op, _) = p.expect_lower()?;
    let mut args = Vec::new();
    if p.eat(&TokenKind::LParen) {
        if *p.peek_kind() != TokenKind::RParen {
            args.push(parse_value_expr(p)?);
            while p.eat(&TokenKind::Comma) {
                if *p.peek_kind() == TokenKind::RParen {
                    break;
                }
                args.push(parse_value_expr(p)?);
            }
        }
        p.expect(&TokenKind::RParen)?;
    }
    Ok(TraceStep {
        op,
        args,
        span: p.span_from(start),
    })
}

pub fn parse_value_expr(p: &mut Parser<'_>) -> LangResult<ValueExpr> {
    p.with_depth(parse_value_expr_inner)
}

fn parse_value_expr_inner(p: &mut Parser<'_>) -> LangResult<ValueExpr> {
    let start = p.peek().span.start;
    if p.eat_kw("missing") {
        return Ok(ValueExpr {
            kind: ValueExprKind::Missing,
            span: p.span_from(start),
        });
    }
    if p.eat_kw("unit") {
        return Ok(ValueExpr {
            kind: ValueExprKind::Unit,
            span: p.span_from(start),
        });
    }
    if p.eat_kw("true") {
        return Ok(ValueExpr {
            kind: ValueExprKind::Bool(true),
            span: p.span_from(start),
        });
    }
    if p.eat_kw("false") {
        return Ok(ValueExpr {
            kind: ValueExprKind::Bool(false),
            span: p.span_from(start),
        });
    }
    if p.eat_kw("none") {
        return Ok(ValueExpr {
            kind: ValueExprKind::None,
            span: p.span_from(start),
        });
    }
    if p.eat_kw("some") {
        p.expect(&TokenKind::LParen)?;
        let inner = parse_value_expr(p)?;
        p.expect(&TokenKind::RParen)?;
        return Ok(ValueExpr {
            kind: ValueExprKind::Some(Box::new(inner)),
            span: p.span_from(start),
        });
    }
    if p.eat_kw("map") {
        p.expect(&TokenKind::LBrace)?;
        let mut entries = Vec::new();
        while *p.peek_kind() != TokenKind::RBrace {
            let k = parse_value_expr(p)?;
            p.expect(&TokenKind::FatArrow)?;
            let v = parse_value_expr(p)?;
            entries.push((k, v));
            if !p.eat(&TokenKind::Comma) {
                break;
            }
        }
        p.expect(&TokenKind::RBrace)?;
        return Ok(ValueExpr {
            kind: ValueExprKind::Map(entries),
            span: p.span_from(start),
        });
    }
    if p.eat_kw("fn") {
        let params = parse_opt_paren_params(p)?;
        p.expect(&TokenKind::FatArrow)?;
        let body = parse_expr(p)?;
        return Ok(ValueExpr {
            kind: ValueExprKind::Fn { params, body },
            span: p.span_from(start),
        });
    }

    match p.peek_kind().clone() {
        TokenKind::StringLit(s) => {
            p.bump();
            Ok(ValueExpr {
                kind: ValueExprKind::String(s),
                span: p.span_from(start),
            })
        }
        TokenKind::Minus | TokenKind::IntLit(_) | TokenKind::RatLit { .. } => {
            let (lit, _) = parse_signed_number(p)?;
            match lit {
                RatOrIntLit::Int(v) => {
                    if p.at_kw("mod") {
                        let (fp, span) = parse_fp_lit_after_signed_int(p, v, start)?;
                        Ok(ValueExpr {
                            kind: ValueExprKind::Fp(fp),
                            span,
                        })
                    } else {
                        Ok(ValueExpr {
                            kind: ValueExprKind::Int(v),
                            span: p.span_from(start),
                        })
                    }
                }
                RatOrIntLit::Rat { num, den } => Ok(ValueExpr {
                    kind: ValueExprKind::Rat { num, den },
                    span: p.span_from(start),
                }),
            }
        }
        TokenKind::SnapRef { snapshot, subject } => {
            p.bump();
            Ok(ValueExpr {
                kind: ValueExprKind::SnapRef { snapshot, subject },
                span: p.span_from(start),
            })
        }
        TokenKind::LowerIdent(name) => {
            p.bump();
            Ok(ValueExpr {
                kind: ValueExprKind::Ident(name),
                span: p.span_from(start),
            })
        }
        TokenKind::UpperIdent(_) => {
            let path = parse_type_ref(p)?;
            let mut args = Vec::new();
            if p.eat(&TokenKind::LParen) {
                if *p.peek_kind() != TokenKind::RParen {
                    args.push(parse_value_expr(p)?);
                    while p.eat(&TokenKind::Comma) {
                        if *p.peek_kind() == TokenKind::RParen {
                            break;
                        }
                        args.push(parse_value_expr(p)?);
                    }
                }
                p.expect(&TokenKind::RParen)?;
            }
            Ok(ValueExpr {
                kind: ValueExprKind::Ctor { path, args },
                span: p.span_from(start),
            })
        }
        TokenKind::LParen => {
            p.bump();
            let first = parse_value_expr(p)?;
            if p.eat(&TokenKind::Colon) {
                let ty = parse_type_expr(p)?;
                p.expect(&TokenKind::RParen)?;
                Ok(ValueExpr {
                    kind: ValueExprKind::Annotated {
                        expr: Box::new(first),
                        ty,
                    },
                    span: p.span_from(start),
                })
            } else {
                p.expect(&TokenKind::Comma)?;
                let mut items = vec![first];
                items.push(parse_value_expr(p)?);
                while p.eat(&TokenKind::Comma) {
                    items.push(parse_value_expr(p)?);
                }
                p.expect(&TokenKind::RParen)?;
                Ok(ValueExpr {
                    kind: ValueExprKind::Tuple(items),
                    span: p.span_from(start),
                })
            }
        }
        TokenKind::LBracket => {
            let items = parse_value_seq(p, TokenKind::RBracket)?;
            Ok(ValueExpr {
                kind: ValueExprKind::List(items),
                span: p.span_from(start),
            })
        }
        TokenKind::LBrace => {
            let items = parse_value_seq(p, TokenKind::RBrace)?;
            Ok(ValueExpr {
                kind: ValueExprKind::Set(items),
                span: p.span_from(start),
            })
        }
        _ => Err(p.err_here(
            "syntax_error",
            format!(
                "expected value expression, found {}",
                p.peek_kind().describe()
            ),
        )),
    }
}

fn parse_value_seq(p: &mut Parser<'_>, close: TokenKind) -> LangResult<Vec<ValueExpr>> {
    p.bump();
    let mut items = Vec::new();
    while *p.peek_kind() != close {
        items.push(parse_value_expr(p)?);
        if !p.eat(&TokenKind::Comma) {
            break;
        }
    }
    p.expect(&close)?;
    Ok(items)
}
