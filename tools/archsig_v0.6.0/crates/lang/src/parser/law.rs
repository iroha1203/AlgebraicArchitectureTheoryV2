//! 統一 Law DSL（`*.law`）パーサ（`law.md §1, §2`）。

use crate::ast::law::{
    ChangeClause, ChangeDecl, CorrClause, CorrespondenceDecl, ExposeClause, ExposeDecl, FieldRef,
    FixTarget, InvariantDecl, InvariantRole, LawDecl, LawFile, LawModule, LawUse, MigrationClause,
    MigrationDecl, OperationDecl, PostAssign, SymRule, ViewDecl, WordStep,
};
use crate::error::LangResult;
use crate::lexer::{TokenKind, lex_source};
use crate::parser::Parser;
use crate::parser::expr::parse_expr;
use crate::parser::types::{
    parse_decl_ref, parse_field_key, parse_nonneg_rat_lit, parse_nonneg_u64,
    parse_opt_paren_params, parse_param_list, parse_pos_u64, parse_type_expr,
};
use crate::span::SourceFile;

pub fn parse_law_file(file: &SourceFile) -> LangResult<LawFile> {
    let lex = lex_source(file)?;
    let mut p = Parser::new(file, &lex.tokens, &lex.doc_comments);
    let mut modules = Vec::new();
    while !p.at_eof() {
        modules.push(parse_law_module(&mut p)?);
    }
    if modules.is_empty() {
        return Err(p.err_here(
            "syntax_error",
            "law file must contain at least one `law` module",
        ));
    }
    p.expect_eof()?;
    Ok(LawFile { modules })
}

fn parse_law_module(p: &mut Parser<'_>) -> LangResult<LawModule> {
    let doc_comments = p.take_doc_comments()?;
    let start = p.peek().span.start;
    p.expect_kw("law")?;
    let (name, _) = p.expect_upper()?;
    p.expect_kw("using")?;
    let mut using_schemas = vec![p.expect_upper()?.0];
    while p.eat(&TokenKind::Comma) {
        using_schemas.push(p.expect_upper()?.0);
    }
    p.expect(&TokenKind::LBrace)?;

    let mut uses = Vec::new();
    while p.at_kw("use") {
        let u_start = p.peek().span.start;
        p.bump();
        let (target, _) = p.expect_upper()?;
        let alias = if p.eat_kw("as") {
            Some(p.expect_upper()?.0)
        } else {
            None
        };
        p.expect(&TokenKind::Semi)?;
        uses.push(LawUse {
            target,
            alias,
            span: p.span_from(u_start),
        });
    }

    let mut decls = Vec::new();
    while *p.peek_kind() != TokenKind::RBrace {
        decls.push(parse_law_decl(p)?);
    }
    p.reject_unattached_doc_comments_before_current()?;
    p.expect(&TokenKind::RBrace)?;
    Ok(LawModule {
        doc_comments,
        name,
        using_schemas,
        uses,
        decls,
        span: p.span_from(start),
    })
}

fn parse_law_decl(p: &mut Parser<'_>) -> LangResult<LawDecl> {
    let doc_comments = p.take_doc_comments()?;
    if p.at_kw("view") {
        Ok(LawDecl::View(parse_view_decl(p, doc_comments)?))
    } else if p.at_kw("expose") {
        Ok(LawDecl::Expose(parse_expose_decl(p, doc_comments)?))
    } else if p.at_kw("invariant") {
        Ok(LawDecl::Invariant(parse_invariant_decl(p, doc_comments)?))
    } else if p.at_kw("operation") {
        Ok(LawDecl::Operation(parse_operation_decl(p, doc_comments)?))
    } else if p.at_kw("change") {
        Ok(LawDecl::Change(parse_change_decl(p, doc_comments)?))
    } else if p.at_kw("correspondence") {
        Ok(LawDecl::Correspondence(parse_correspondence_decl(
            p,
            doc_comments,
        )?))
    } else if p.at_kw("migration") {
        Ok(LawDecl::Migration(parse_migration_decl(p, doc_comments)?))
    } else {
        Err(p.err_here(
            "syntax_error",
            format!(
                "expected one of `view`, `expose`, `invariant`, `operation`, `change`, `correspondence`, `migration` (note: legacy `shigure` declarations are removed), found {}",
                p.peek_kind().describe()
            ),
        ))
    }
}

fn parse_view_decl(p: &mut Parser<'_>, doc_comments: Vec<String>) -> LangResult<ViewDecl> {
    let start = p.peek().span.start;
    p.expect_kw("view")?;
    let (name, _) = p.expect_lower()?;
    let params = parse_opt_paren_params(p)?;
    p.expect(&TokenKind::Colon)?;
    let ret_ty = parse_type_expr(p)?;
    let observe_cost = if p.eat_kw("observe_cost") {
        Some(parse_nonneg_rat_lit(p)?.0)
    } else {
        None
    };
    p.expect(&TokenKind::Eq)?;
    let body = parse_expr(p)?;
    p.expect(&TokenKind::Semi)?;
    Ok(ViewDecl {
        doc_comments,
        name,
        params,
        ret_ty,
        observe_cost,
        body,
        span: p.span_from(start),
    })
}

fn parse_expose_decl(p: &mut Parser<'_>, doc_comments: Vec<String>) -> LangResult<ExposeDecl> {
    let start = p.peek().span.start;
    p.expect_kw("expose")?;
    let (name, _) = p.expect_lower()?;
    let params = parse_opt_paren_params(p)?;
    let when_expr = if p.eat_kw("when") {
        Some(parse_expr(p)?)
    } else {
        None
    };
    p.expect(&TokenKind::LBrace)?;
    let mut clauses = Vec::new();
    while *p.peek_kind() != TokenKind::RBrace {
        let c_start = p.peek().span.start;
        if p.eat_kw("reads") {
            let mut exprs = vec![parse_expr(p)?];
            while p.eat(&TokenKind::Comma) {
                exprs.push(parse_expr(p)?);
            }
            p.expect(&TokenKind::Semi)?;
            clauses.push(ExposeClause::Reads {
                exprs,
                span: p.span_from(c_start),
            });
        } else if p.eat_kw("optional_reads") {
            let expr = parse_expr(p)?;
            let cost = if p.eat_kw("cost") {
                Some(parse_nonneg_rat_lit(p)?.0)
            } else {
                None
            };
            p.expect(&TokenKind::Semi)?;
            clauses.push(ExposeClause::OptionalReads {
                expr,
                cost,
                span: p.span_from(c_start),
            });
        } else if p.eat_kw("observe_cost") {
            let expr = parse_expr(p)?;
            p.expect(&TokenKind::Eq)?;
            let (cost, _) = parse_nonneg_rat_lit(p)?;
            p.expect(&TokenKind::Semi)?;
            clauses.push(ExposeClause::ObserveCost {
                expr,
                cost,
                span: p.span_from(c_start),
            });
        } else {
            return Err(p.err_here(
                "syntax_error",
                format!(
                    "expected `reads`, `optional_reads`, or `observe_cost`, found {}",
                    p.peek_kind().describe()
                ),
            ));
        }
    }
    if clauses.is_empty() {
        return Err(p.err_here(
            "syntax_error",
            format!("`expose {name}` must contain at least one clause"),
        ));
    }
    p.expect(&TokenKind::RBrace)?;
    Ok(ExposeDecl {
        doc_comments,
        name,
        params,
        when_expr,
        clauses,
        span: p.span_from(start),
    })
}

fn parse_invariant_decl(
    p: &mut Parser<'_>,
    doc_comments: Vec<String>,
) -> LangResult<InvariantDecl> {
    let start = p.peek().span.start;
    p.expect_kw("invariant")?;
    let role = if p.eat_kw("required") {
        InvariantRole::Required
    } else if p.eat_kw("optional") {
        InvariantRole::Optional
    } else {
        return Err(p.err_here(
            "syntax_error",
            format!(
                "expected `required` or `optional`, found {}",
                p.peek_kind().describe()
            ),
        ));
    };
    let (name, _) = p.expect_lower()?;
    let params = parse_opt_paren_params(p)?;
    let when_expr = if p.eat_kw("when") {
        Some(parse_expr(p)?)
    } else {
        None
    };
    p.expect(&TokenKind::LBrace)?;
    let body = parse_expr(p)?;
    p.expect(&TokenKind::RBrace)?;
    Ok(InvariantDecl {
        doc_comments,
        role,
        name,
        params,
        when_expr,
        body,
        span: p.span_from(start),
    })
}

fn parse_operation_decl(
    p: &mut Parser<'_>,
    doc_comments: Vec<String>,
) -> LangResult<OperationDecl> {
    let start = p.peek().span.start;
    p.expect_kw("operation")?;
    let (name, _) = p.expect_lower()?;
    let params = parse_opt_paren_params(p)?;
    let when_expr = if p.eat_kw("when") {
        Some(parse_expr(p)?)
    } else {
        None
    };
    p.expect(&TokenKind::LBrace)?;
    let mut post_assigns = Vec::new();
    while *p.peek_kind() != TokenKind::RBrace {
        let a_start = p.peek().span.start;
        let (target, _) = p.expect_lower()?;
        p.expect(&TokenKind::Dot)?;
        let (field, _) = parse_field_key(p)?;
        p.expect(&TokenKind::Prime)?;
        p.expect(&TokenKind::Eq)?;
        let value = parse_expr(p)?;
        p.expect(&TokenKind::Semi)?;
        post_assigns.push(PostAssign {
            target,
            field,
            value,
            span: p.span_from(a_start),
        });
    }
    if post_assigns.is_empty() {
        return Err(p.err_here(
            "syntax_error",
            format!("`operation {name}` must declare at least one post-state assignment"),
        ));
    }
    p.expect(&TokenKind::RBrace)?;
    Ok(OperationDecl {
        doc_comments,
        name,
        params,
        when_expr,
        post_assigns,
        span: p.span_from(start),
    })
}

fn parse_change_decl(p: &mut Parser<'_>, doc_comments: Vec<String>) -> LangResult<ChangeDecl> {
    let start = p.peek().span.start;
    p.expect_kw("change")?;
    let (name, _) = p.expect_lower()?;
    let params = parse_opt_paren_params(p)?;
    let when_expr = if p.eat_kw("when") {
        Some(parse_expr(p)?)
    } else {
        None
    };
    let default_cost = if p.eat_kw("cost") {
        Some(parse_nonneg_rat_lit(p)?.0)
    } else {
        None
    };
    p.expect(&TokenKind::LBrace)?;
    let mut clauses = Vec::new();
    while *p.peek_kind() != TokenKind::RBrace {
        let c_start = p.peek().span.start;
        if p.eat_kw("fix") {
            let target = if matches!(p.peek_kind(), TokenKind::LowerIdent(_))
                && p.peek_n(1).kind == TokenKind::Dot
            {
                let (obj, _) = p.expect_lower()?;
                p.expect(&TokenKind::Dot)?;
                let (field, _) = parse_field_key(p)?;
                FixTarget::Field { target: obj, field }
            } else {
                FixTarget::Decl(parse_decl_ref(p)?)
            };
            p.expect(&TokenKind::Semi)?;
            clauses.push(ChangeClause::Fix {
                target,
                span: p.span_from(c_start),
            });
        } else if p.eat_kw("allow") {
            let (target, _) = p.expect_lower()?;
            p.expect(&TokenKind::Dot)?;
            let (field, _) = parse_field_key(p)?;
            p.expect(&TokenKind::Eq)?;
            let value = parse_expr(p)?;
            let cost = if p.eat_kw("cost") {
                Some(parse_nonneg_rat_lit(p)?.0)
            } else {
                None
            };
            p.expect(&TokenKind::Semi)?;
            clauses.push(ChangeClause::Allow {
                target,
                field,
                value,
                cost,
                span: p.span_from(c_start),
            });
        } else if p.eat_kw("observe_cost") {
            let expr = parse_expr(p)?;
            p.expect(&TokenKind::Eq)?;
            let (cost, _) = parse_nonneg_rat_lit(p)?;
            p.expect(&TokenKind::Semi)?;
            clauses.push(ChangeClause::ObserveCost {
                expr,
                cost,
                span: p.span_from(c_start),
            });
        } else if p.eat_kw("goal") {
            let expr = parse_expr(p)?;
            p.expect(&TokenKind::Semi)?;
            clauses.push(ChangeClause::Goal {
                expr,
                span: p.span_from(c_start),
            });
        } else if p.eat_kw("invertible") {
            let expr = parse_expr(p)?;
            p.expect(&TokenKind::Semi)?;
            clauses.push(ChangeClause::Invertible {
                expr,
                span: p.span_from(c_start),
            });
        } else {
            return Err(p.err_here(
                "syntax_error",
                format!(
                    "expected `fix`, `allow`, `observe_cost`, `goal`, or `invertible`, found {}",
                    p.peek_kind().describe()
                ),
            ));
        }
    }
    p.expect(&TokenKind::RBrace)?;
    Ok(ChangeDecl {
        doc_comments,
        name,
        params,
        when_expr,
        default_cost,
        clauses,
        span: p.span_from(start),
    })
}

fn parse_correspondence_decl(
    p: &mut Parser<'_>,
    doc_comments: Vec<String>,
) -> LangResult<CorrespondenceDecl> {
    let start = p.peek().span.start;
    p.expect_kw("correspondence")?;
    let (name, _) = p.expect_lower()?;
    p.expect(&TokenKind::LParen)?;
    let left_params = parse_param_list(p)?;
    p.expect(&TokenKind::Arrow)?;
    let right_params = parse_param_list(p)?;
    p.expect(&TokenKind::RParen)?;
    p.expect(&TokenKind::LBrace)?;
    let mut clauses = Vec::new();
    while *p.peek_kind() != TokenKind::RBrace {
        clauses.push(parse_corr_clause(p)?);
    }
    p.expect(&TokenKind::RBrace)?;
    Ok(CorrespondenceDecl {
        doc_comments,
        name,
        left_params,
        right_params,
        clauses,
        span: p.span_from(start),
    })
}

fn parse_corr_clause(p: &mut Parser<'_>) -> LangResult<CorrClause> {
    let start = p.peek().span.start;
    if p.eat_kw("map") {
        let left = parse_expr(p)?;
        p.expect(&TokenKind::Arrow)?;
        let right = parse_expr(p)?;
        p.expect(&TokenKind::Semi)?;
        Ok(CorrClause::Map {
            left,
            right,
            span: p.span_from(start),
        })
    } else if p.eat_kw("lift") {
        let (target, _) = p.expect_lower()?;
        p.expect(&TokenKind::Dot)?;
        let (field, _) = parse_field_key(p)?;
        p.expect(&TokenKind::Eq)?;
        let expr = parse_expr(p)?;
        p.expect(&TokenKind::Semi)?;
        Ok(CorrClause::Lift {
            target,
            field,
            expr,
            span: p.span_from(start),
        })
    } else if p.eat_kw("domain") {
        let expr = parse_expr(p)?;
        p.expect(&TokenKind::Semi)?;
        Ok(CorrClause::Domain {
            expr,
            span: p.span_from(start),
        })
    } else if p.eat_kw("preserve") {
        let target = parse_decl_ref(p)?;
        p.expect(&TokenKind::Semi)?;
        Ok(CorrClause::Preserve {
            target,
            span: p.span_from(start),
        })
    } else if p.eat_kw("translate") {
        let (from_op, _) = p.expect_lower()?;
        p.expect(&TokenKind::Arrow)?;
        let to_ops = parse_lower_bracket_list(p)?;
        p.expect(&TokenKind::Semi)?;
        Ok(CorrClause::Translate {
            from_op,
            to_ops,
            span: p.span_from(start),
        })
    } else if p.eat_kw("check_word") {
        let (name, _) = p.expect_lower()?;
        let params = parse_opt_paren_params(p)?;
        let steps = parse_word_step_list(p)?;
        p.expect(&TokenKind::Semi)?;
        Ok(CorrClause::CheckWord {
            name,
            params,
            steps,
            span: p.span_from(start),
        })
    } else if p.eat_kw("lift_word") {
        let (name, _) = p.expect_lower()?;
        let params = parse_opt_paren_params(p)?;
        let steps = parse_word_step_list(p)?;
        let max_length = if p.eat_kw("max_length") {
            Some(parse_pos_u64(p)?.0)
        } else {
            None
        };
        p.expect(&TokenKind::Semi)?;
        Ok(CorrClause::LiftWord {
            name,
            params,
            steps,
            max_length,
            span: p.span_from(start),
        })
    } else if p.eat_kw("symmetry") {
        let (name, _) = p.expect_lower()?;
        p.expect(&TokenKind::LBrace)?;
        let mut rules = Vec::new();
        while *p.peek_kind() != TokenKind::RBrace {
            let r_start = p.peek().span.start;
            let lhs = parse_sym_atom(p)?;
            p.expect(&TokenKind::Arrow)?;
            let rhs = parse_sym_atom(p)?;
            p.expect(&TokenKind::Semi)?;
            rules.push(SymRule {
                lhs,
                rhs,
                span: p.span_from(r_start),
            });
        }
        if rules.is_empty() {
            return Err(p.err_here("syntax_error", "`symmetry` must have at least one rule"));
        }
        p.expect(&TokenKind::RBrace)?;
        Ok(CorrClause::Symmetry {
            name,
            rules,
            span: p.span_from(start),
        })
    } else if p.eat_kw("transition") {
        let (name, _) = p.expect_lower()?;
        p.expect(&TokenKind::Semi)?;
        Ok(CorrClause::Transition {
            name,
            span: p.span_from(start),
        })
    } else if p.eat_kw("allow_symmetry") {
        let names = parse_lower_bracket_list(p)?;
        p.expect(&TokenKind::Semi)?;
        Ok(CorrClause::AllowSymmetry {
            names,
            span: p.span_from(start),
        })
    } else {
        Err(p.err_here(
            "syntax_error",
            format!(
                "unexpected correspondence clause {}",
                p.peek_kind().describe()
            ),
        ))
    }
}

fn parse_lower_bracket_list(p: &mut Parser<'_>) -> LangResult<Vec<String>> {
    p.expect(&TokenKind::LBracket)?;
    let mut items = Vec::new();
    if *p.peek_kind() != TokenKind::RBracket {
        items.push(p.expect_lower()?.0);
        while p.eat(&TokenKind::Comma) {
            items.push(p.expect_lower()?.0);
        }
    }
    p.expect(&TokenKind::RBracket)?;
    Ok(items)
}

fn parse_word_step_list(p: &mut Parser<'_>) -> LangResult<Vec<WordStep>> {
    p.expect(&TokenKind::LBracket)?;
    let mut steps = Vec::new();
    let parse_step = |p: &mut Parser<'_>| -> LangResult<WordStep> {
        let s_start = p.peek().span.start;
        let (op, _) = p.expect_lower()?;
        let mut args = Vec::new();
        if p.eat(&TokenKind::LParen) {
            if *p.peek_kind() != TokenKind::RParen {
                args.push(parse_expr(p)?);
                while p.eat(&TokenKind::Comma) {
                    args.push(parse_expr(p)?);
                }
            }
            p.expect(&TokenKind::RParen)?;
        }
        Ok(WordStep {
            op,
            args,
            span: p.span_from(s_start),
        })
    };
    steps.push(parse_step(p)?);
    while p.eat(&TokenKind::Comma) {
        steps.push(parse_step(p)?);
    }
    p.expect(&TokenKind::RBracket)?;
    Ok(steps)
}

fn parse_sym_atom(p: &mut Parser<'_>) -> LangResult<String> {
    match p.peek_kind().clone() {
        TokenKind::LowerIdent(s) | TokenKind::UpperIdent(s) => {
            p.bump();
            Ok(s)
        }
        _ => Err(p.err_here(
            "syntax_error",
            format!(
                "expected symmetry atom (`LowerIdent` or `UpperIdent`), found {}",
                p.peek_kind().describe()
            ),
        )),
    }
}

fn parse_migration_decl(
    p: &mut Parser<'_>,
    doc_comments: Vec<String>,
) -> LangResult<MigrationDecl> {
    let start = p.peek().span.start;
    p.expect_kw("migration")?;
    let (name, _) = p.expect_lower()?;
    let params = parse_opt_paren_params(p)?;
    p.expect(&TokenKind::LBrace)?;
    let mut clauses = Vec::new();
    while *p.peek_kind() != TokenKind::RBrace {
        clauses.push(parse_migration_clause(p)?);
    }
    p.expect(&TokenKind::RBrace)?;
    Ok(MigrationDecl {
        doc_comments,
        name,
        params,
        clauses,
        span: p.span_from(start),
    })
}

fn parse_migration_clause(p: &mut Parser<'_>) -> LangResult<MigrationClause> {
    let start = p.peek().span.start;
    if p.eat_kw("max_concurrent_changes") {
        let (value, _) = parse_pos_u64(p)?;
        p.expect(&TokenKind::Semi)?;
        Ok(MigrationClause::MaxConcurrentChanges {
            value,
            span: p.span_from(start),
        })
    } else if p.eat_kw("max_temporary_bridges") {
        let (value, _) = parse_nonneg_u64(p)?;
        p.expect(&TokenKind::Semi)?;
        Ok(MigrationClause::MaxTemporaryBridges {
            value,
            span: p.span_from(start),
        })
    } else if p.eat_kw("max_steps") {
        let (value, _) = parse_pos_u64(p)?;
        p.expect(&TokenKind::Semi)?;
        Ok(MigrationClause::MaxSteps {
            value,
            span: p.span_from(start),
        })
    } else if p.eat_kw("bridge") {
        let (id, _) = p.expect_lower()?;
        p.expect_kw("between")?;
        let (left, _) = p.expect_lower()?;
        p.expect_kw("and")?;
        let (right, _) = p.expect_lower()?;
        p.expect(&TokenKind::Semi)?;
        Ok(MigrationClause::Bridge {
            id,
            left,
            right,
            span: p.span_from(start),
        })
    } else if p.eat_kw("phase") {
        let (id, _) = p.expect_lower()?;
        let resource = if p.eat_kw("resource") {
            Some(parse_nonneg_u64(p)?.0)
        } else {
            None
        };
        let when_expr = if p.eat_kw("when") {
            Some(parse_expr(p)?)
        } else {
            None
        };
        p.expect(&TokenKind::Semi)?;
        Ok(MigrationClause::Phase {
            id,
            resource,
            when_expr,
            span: p.span_from(start),
        })
    } else if p.eat_kw("step") {
        let (id, _) = p.expect_lower()?;
        let (from_phase, to_phase) = if p.eat_kw("from") {
            let (fp, _) = p.expect_lower()?;
            p.expect_kw("to")?;
            let (tp, _) = p.expect_lower()?;
            (Some(fp), Some(tp))
        } else {
            (None, None)
        };
        let via = if p.eat_kw("via") {
            Some(parse_decl_ref(p)?)
        } else {
            None
        };
        p.expect_kw("changes")?;
        p.expect(&TokenKind::LBracket)?;
        let mut changes = Vec::new();
        if *p.peek_kind() != TokenKind::RBracket {
            changes.push(parse_field_ref(p)?);
            while p.eat(&TokenKind::Comma) {
                changes.push(parse_field_ref(p)?);
            }
        }
        p.expect(&TokenKind::RBracket)?;
        let cost = if p.eat_kw("cost") {
            Some(parse_nonneg_rat_lit(p)?.0)
        } else {
            None
        };
        let width = if p.eat_kw("width") {
            Some(parse_pos_u64(p)?.0)
        } else {
            None
        };
        let after = if p.eat_kw("after") {
            let mut list = vec![p.expect_lower()?.0];
            while p.eat(&TokenKind::Comma) {
                list.push(p.expect_lower()?.0);
            }
            list
        } else {
            Vec::new()
        };
        p.expect(&TokenKind::Semi)?;
        Ok(MigrationClause::Step {
            id,
            from_phase,
            to_phase,
            via,
            changes,
            cost,
            width,
            after,
            span: p.span_from(start),
        })
    } else {
        Err(p.err_here(
            "syntax_error",
            format!("unexpected migration clause {}", p.peek_kind().describe()),
        ))
    }
}

fn parse_field_ref(p: &mut Parser<'_>) -> LangResult<FieldRef> {
    let start = p.peek().span.start;
    let (target, _) = p.expect_lower()?;
    p.expect(&TokenKind::Dot)?;
    let (field, _) = parse_field_key(p)?;
    Ok(FieldRef {
        target,
        field,
        span: p.span_from(start),
    })
}
