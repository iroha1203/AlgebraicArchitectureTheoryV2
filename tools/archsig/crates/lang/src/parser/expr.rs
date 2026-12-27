//! 純粋式（`Expr`）およびパターン（`Pattern`）パーサ（`law.md §3`）。

use crate::ast::expr::{
    BinaryOp, Expr, ExprKind, MatchArm, Pattern, PatternKind, QuantDomain, QuantKind, UnaryOp,
};
use crate::ast::types::{DeclRef, FpLit};
use crate::error::LangResult;
use crate::lexer::{TokenKind, is_valid_field_key};
use crate::parser::Parser;
use crate::parser::types::{
    parse_field_key, parse_fp_lit_after_signed_int, parse_nonneg_u32, parse_pos_int_bigint,
    parse_signed_number, parse_type_expr, parse_type_ref,
};
use num_bigint::BigInt;
use num_traits::Zero;

pub fn parse_expr(p: &mut Parser<'_>) -> LangResult<Expr> {
    p.with_depth(|p| {
        if p.at_kw("let") {
            return parse_let_expr(p);
        }
        if p.at_kw("if") {
            return parse_if_expr(p);
        }
        if p.at_kw("match") {
            return parse_match_expr(p);
        }
        if p.at_kw("forall") || p.at_kw("exists") {
            return parse_quant_expr(p);
        }
        parse_implies_expr(p)
    })
}

fn with_reset_expr_flags<T>(
    p: &mut Parser<'_>,
    f: impl FnOnce(&mut Parser<'_>) -> LangResult<T>,
) -> LangResult<T> {
    let prev_in = p.suppress_in_op;
    let prev_qd = p.in_quant_domain;
    let prev_stop = p.quant_stop_dot_pos;
    p.suppress_in_op = false;
    p.in_quant_domain = false;
    p.quant_stop_dot_pos = None;
    let res = f(p);
    p.suppress_in_op = prev_in;
    p.in_quant_domain = prev_qd;
    p.quant_stop_dot_pos = prev_stop;
    res
}

fn parse_expr_reset_in(p: &mut Parser<'_>) -> LangResult<Expr> {
    with_reset_expr_flags(p, parse_expr)
}

fn parse_let_expr(p: &mut Parser<'_>) -> LangResult<Expr> {
    let start = p.peek().span.start;
    p.expect_kw("let")?;
    let (name, _) = p.expect_lower()?;
    p.expect(&TokenKind::Eq)?;
    let prev_suppress = p.suppress_in_op;
    p.suppress_in_op = true;
    let value_res = parse_expr(p);
    p.suppress_in_op = prev_suppress;
    let value = value_res?;
    p.expect_kw("in")?;
    let body = parse_expr(p)?;
    Ok(Expr {
        kind: ExprKind::Let {
            name,
            value: Box::new(value),
            body: Box::new(body),
        },
        span: p.span_from(start),
    })
}

fn parse_if_expr(p: &mut Parser<'_>) -> LangResult<Expr> {
    let start = p.peek().span.start;
    p.expect_kw("if")?;
    let cond = parse_expr(p)?;
    p.expect_kw("then")?;
    let then_branch = parse_expr(p)?;
    p.expect_kw("else")?;
    let else_branch = parse_expr(p)?;
    Ok(Expr {
        kind: ExprKind::If {
            cond: Box::new(cond),
            then_branch: Box::new(then_branch),
            else_branch: Box::new(else_branch),
        },
        span: p.span_from(start),
    })
}

fn parse_match_expr(p: &mut Parser<'_>) -> LangResult<Expr> {
    let start = p.peek().span.start;
    p.expect_kw("match")?;
    let scrutinee = parse_expr(p)?;
    p.expect(&TokenKind::LBrace)?;
    let mut arms = Vec::new();
    while *p.peek_kind() != TokenKind::RBrace {
        let arm_start = p.peek().span.start;
        let pattern = parse_pattern(p)?;
        p.expect(&TokenKind::FatArrow)?;
        let body = parse_expr_reset_in(p)?;
        p.expect(&TokenKind::Semi)?;
        arms.push(MatchArm {
            pattern,
            body,
            span: p.span_from(arm_start),
        });
    }
    if arms.is_empty() {
        return Err(p.err_here("syntax_error", "`match` must have at least one arm"));
    }
    p.expect(&TokenKind::RBrace)?;
    Ok(Expr {
        kind: ExprKind::Match {
            scrutinee: Box::new(scrutinee),
            arms,
        },
        span: p.span_from(start),
    })
}

fn collect_quant_dot_candidates(p: &Parser<'_>, start_pos: usize) -> Vec<usize> {
    let mut dots = Vec::new();
    let mut idx = start_pos;
    let mut depth = 0usize;
    while let Some(tok) = p.token_at(idx) {
        match &tok.kind {
            TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => depth += 1,
            TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => {
                if depth == 0 {
                    break;
                }
                depth -= 1;
            }
            TokenKind::Eof | TokenKind::Semi | TokenKind::Comma if depth == 0 => break,
            TokenKind::Dot if depth == 0 => dots.push(idx),
            _ => {}
        }
        idx += 1;
    }
    dots
}

fn parse_quant_expr(p: &mut Parser<'_>) -> LangResult<Expr> {
    let start = p.peek().span.start;
    let kind = if p.eat_kw("forall") {
        QuantKind::Forall
    } else {
        p.expect_kw("exists")?;
        QuantKind::Exists
    };
    let (var, _) = p.expect_lower()?;
    if p.eat_kw("in") {
        let saved_pos = p.pos();
        let prev_qd = p.in_quant_domain;
        let prev_stop = p.quant_stop_dot_pos;
        p.in_quant_domain = true;
        p.quant_stop_dot_pos = None;
        let fast_col = parse_expr(p);
        p.in_quant_domain = prev_qd;
        p.quant_stop_dot_pos = prev_stop;
        if let Ok(col) = fast_col
            && *p.peek_kind() == TokenKind::Dot
        {
            p.bump();
            let body = parse_expr(p)?;
            return Ok(Expr {
                kind: ExprKind::Quant {
                    kind,
                    var,
                    domain: QuantDomain::Collection(Box::new(col)),
                    body: Box::new(body),
                },
                span: p.span_from(start),
            });
        }
        for dot_pos in collect_quant_dot_candidates(p, saved_pos).into_iter().rev() {
            p.set_pos(saved_pos);
            p.in_quant_domain = false;
            p.quant_stop_dot_pos = Some(dot_pos);
            let try_col = parse_expr(p);
            p.in_quant_domain = prev_qd;
            p.quant_stop_dot_pos = prev_stop;
            if let Ok(col) = try_col
                && p.pos() == dot_pos
                && *p.peek_kind() == TokenKind::Dot
            {
                p.bump();
                if let Ok(body) = parse_expr(p) {
                    return Ok(Expr {
                        kind: ExprKind::Quant {
                            kind,
                            var,
                            domain: QuantDomain::Collection(Box::new(col)),
                            body: Box::new(body),
                        },
                        span: p.span_from(start),
                    });
                }
            }
        }
        p.set_pos(saved_pos);
        p.in_quant_domain = true;
        p.quant_stop_dot_pos = None;
        let col_res = parse_expr(p);
        p.in_quant_domain = prev_qd;
        p.quant_stop_dot_pos = prev_stop;
        let col = col_res?;
        p.expect(&TokenKind::Dot)?;
        let body = parse_expr(p)?;
        return Ok(Expr {
            kind: ExprKind::Quant {
                kind,
                var,
                domain: QuantDomain::Collection(Box::new(col)),
                body: Box::new(body),
            },
            span: p.span_from(start),
        });
    }
    p.expect(&TokenKind::Colon)?;
    let domain = QuantDomain::Type(parse_type_expr(p)?);
    p.expect(&TokenKind::Dot)?;
    let body = parse_expr(p)?;
    Ok(Expr {
        kind: ExprKind::Quant {
            kind,
            var,
            domain,
            body: Box::new(body),
        },
        span: p.span_from(start),
    })
}

fn parse_implies_expr(p: &mut Parser<'_>) -> LangResult<Expr> {
    let start = p.peek().span.start;
    let lhs = parse_or_expr(p)?;
    if p.eat_kw("implies") {
        let rhs = p.with_depth(parse_implies_expr)?;
        Ok(Expr {
            kind: ExprKind::Binary {
                op: BinaryOp::Implies,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            },
            span: p.span_from(start),
        })
    } else {
        Ok(lhs)
    }
}

fn parse_or_expr(p: &mut Parser<'_>) -> LangResult<Expr> {
    let start = p.peek().span.start;
    let mut lhs = parse_and_expr(p)?;
    let mut chain = 0usize;
    while p.eat_kw("or") {
        chain += 1;
        p.check_chain_depth(chain)?;
        let rhs = parse_and_expr(p)?;
        lhs = Expr {
            kind: ExprKind::Binary {
                op: BinaryOp::Or,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            },
            span: p.span_from(start),
        };
    }
    Ok(lhs)
}

fn parse_and_expr(p: &mut Parser<'_>) -> LangResult<Expr> {
    let start = p.peek().span.start;
    let mut lhs = parse_cmp_expr(p)?;
    let mut chain = 0usize;
    while p.eat_kw("and") {
        chain += 1;
        p.check_chain_depth(chain)?;
        let rhs = parse_cmp_expr(p)?;
        lhs = Expr {
            kind: ExprKind::Binary {
                op: BinaryOp::And,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            },
            span: p.span_from(start),
        };
    }
    Ok(lhs)
}

fn peek_cmp_op(p: &Parser<'_>) -> Option<BinaryOp> {
    match p.peek_kind() {
        TokenKind::EqEq => Some(BinaryOp::Eq),
        TokenKind::NotEq => Some(BinaryOp::NotEq),
        TokenKind::Lt => Some(BinaryOp::Lt),
        TokenKind::LtEq => Some(BinaryOp::LtEq),
        TokenKind::Gt => Some(BinaryOp::Gt),
        TokenKind::GtEq => Some(BinaryOp::GtEq),
        TokenKind::Keyword(k) if k == "in" && !p.suppress_in_op => Some(BinaryOp::In),
        _ => None,
    }
}

fn parse_cmp_expr(p: &mut Parser<'_>) -> LangResult<Expr> {
    let start = p.peek().span.start;
    let lhs = parse_add_expr(p)?;
    if let Some(op) = peek_cmp_op(p) {
        p.bump();
        let rhs = parse_add_expr(p)?;
        if peek_cmp_op(p).is_some() {
            return Err(p.err_here(
                "chained_comparison_forbidden",
                "comparison operators cannot be chained; use `and`",
            ));
        }
        Ok(Expr {
            kind: ExprKind::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            },
            span: p.span_from(start),
        })
    } else {
        Ok(lhs)
    }
}

fn parse_add_expr(p: &mut Parser<'_>) -> LangResult<Expr> {
    let start = p.peek().span.start;
    let mut lhs = parse_mul_expr(p)?;
    let mut chain = 0usize;
    loop {
        let op = match p.peek_kind() {
            TokenKind::Plus => BinaryOp::Add,
            TokenKind::Minus => BinaryOp::Sub,
            _ => break,
        };
        chain += 1;
        p.check_chain_depth(chain)?;
        p.bump();
        let rhs = parse_mul_expr(p)?;
        lhs = Expr {
            kind: ExprKind::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            },
            span: p.span_from(start),
        };
    }
    Ok(lhs)
}

fn parse_mul_expr(p: &mut Parser<'_>) -> LangResult<Expr> {
    let start = p.peek().span.start;
    let mut lhs = parse_pow_expr(p)?;
    let mut chain = 0usize;
    while p.eat(&TokenKind::Star) {
        chain += 1;
        p.check_chain_depth(chain)?;
        let rhs = parse_pow_expr(p)?;
        lhs = Expr {
            kind: ExprKind::Binary {
                op: BinaryOp::Mul,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            },
            span: p.span_from(start),
        };
    }
    Ok(lhs)
}

fn parse_pow_expr(p: &mut Parser<'_>) -> LangResult<Expr> {
    let start = p.peek().span.start;
    let base = parse_unary_expr(p)?;
    if p.eat(&TokenKind::Caret) {
        let (exp, _) = parse_nonneg_u32(p)?;
        Ok(Expr {
            kind: ExprKind::Pow {
                base: Box::new(base),
                exp,
            },
            span: p.span_from(start),
        })
    } else {
        Ok(base)
    }
}

fn parse_unary_expr(p: &mut Parser<'_>) -> LangResult<Expr> {
    let start = p.peek().span.start;
    if p.eat_kw("not") {
        let inner = p.with_depth(parse_unary_expr)?;
        return Ok(Expr {
            kind: ExprKind::Unary {
                op: UnaryOp::Not,
                expr: Box::new(inner),
            },
            span: p.span_from(start),
        });
    }
    if p.eat(&TokenKind::Minus) {
        let inner = p.with_depth(parse_unary_expr)?;
        match &inner.kind {
            ExprKind::Int(n) if n.is_zero() => {
                return Err(p.err_at(
                    p.span_from(start),
                    "negative_zero_forbidden",
                    "`-0` is forbidden; write `0`",
                ));
            }
            ExprKind::Rat { num, .. } if num.is_zero() => {
                return Err(p.err_at(
                    p.span_from(start),
                    "negative_zero_forbidden",
                    "`-0/k` is forbidden; write `0/1`",
                ));
            }
            ExprKind::Fp(fp) if fp.value.is_zero() => {
                return Err(p.err_at(
                    p.span_from(start),
                    "negative_zero_forbidden",
                    format!(
                        "`-0 mod {}` is forbidden; write `0 mod {}`",
                        fp.modulus, fp.modulus
                    ),
                ));
            }
            _ => {}
        }
        return Ok(Expr {
            kind: ExprKind::Unary {
                op: UnaryOp::Neg,
                expr: Box::new(inner),
            },
            span: p.span_from(start),
        });
    }
    parse_postfix_expr(p)
}

fn parse_postfix_expr(p: &mut Parser<'_>) -> LangResult<Expr> {
    let start = p.peek().span.start;
    let mut expr = parse_atom_expr(p)?;
    let mut chain = 0usize;
    loop {
        if *p.peek_kind() == TokenKind::Dot {
            if p.quant_stop_dot_pos == Some(p.pos()) {
                break;
            }
            let next = p.peek_n(1);
            let next_is_member =
                matches!(next.kind, TokenKind::IntLit(_) | TokenKind::LowerIdent(_))
                    || matches!(&next.kind, TokenKind::Keyword(k) if is_valid_field_key(k));
            if p.in_quant_domain && (!next_is_member || p.peek().span.end < next.span.start) {
                break;
            }
            chain += 1;
            p.check_chain_depth(chain)?;
            p.bump();
            if let TokenKind::IntLit(idx_big) = p.peek_kind().clone() {
                let tok_span = p.peek().span;
                p.bump();
                let idx = usize::try_from(&idx_big).map_err(|_| {
                    p.err_at(tok_span, "invalid_tuple_index", "tuple index exceeds usize")
                })?;
                expr = Expr {
                    kind: ExprKind::TupleIndex {
                        target: Box::new(expr),
                        index: idx,
                    },
                    span: p.span_from(start),
                };
            } else {
                let (field, _) = parse_field_key(p)?;
                let primed = p.eat(&TokenKind::Prime);
                expr = Expr {
                    kind: ExprKind::FieldAccess {
                        target: Box::new(expr),
                        field,
                        primed,
                    },
                    span: p.span_from(start),
                };
            }
        } else if p.eat(&TokenKind::LParen) {
            chain += 1;
            p.check_chain_depth(chain)?;
            let mut args = Vec::new();
            if *p.peek_kind() != TokenKind::RParen {
                args.push(parse_expr_reset_in(p)?);
                while p.eat(&TokenKind::Comma) {
                    args.push(parse_expr_reset_in(p)?);
                }
            }
            p.expect(&TokenKind::RParen)?;
            expr = Expr {
                kind: ExprKind::Call {
                    callee: Box::new(expr),
                    args,
                },
                span: p.span_from(start),
            };
        } else if p.eat(&TokenKind::LBracket) {
            chain += 1;
            p.check_chain_depth(chain)?;
            let index = parse_expr_reset_in(p)?;
            p.expect(&TokenKind::RBracket)?;
            expr = Expr {
                kind: ExprKind::Index {
                    target: Box::new(expr),
                    index: Box::new(index),
                },
                span: p.span_from(start),
            };
        } else {
            break;
        }
    }
    Ok(expr)
}

fn parse_atom_expr(p: &mut Parser<'_>) -> LangResult<Expr> {
    let start = p.peek().span.start;
    if p.eat_kw("unit") {
        return Ok(Expr {
            kind: ExprKind::Unit,
            span: p.span_from(start),
        });
    }
    if p.eat_kw("true") {
        return Ok(Expr {
            kind: ExprKind::Bool(true),
            span: p.span_from(start),
        });
    }
    if p.eat_kw("false") {
        return Ok(Expr {
            kind: ExprKind::Bool(false),
            span: p.span_from(start),
        });
    }
    if p.eat_kw("none") {
        return Ok(Expr {
            kind: ExprKind::None,
            span: p.span_from(start),
        });
    }
    if p.eat_kw("some") {
        p.expect(&TokenKind::LParen)?;
        let inner = parse_expr_reset_in(p)?;
        p.expect(&TokenKind::RParen)?;
        return Ok(Expr {
            kind: ExprKind::Some(Box::new(inner)),
            span: p.span_from(start),
        });
    }
    if p.eat_kw("owned") {
        p.expect(&TokenKind::Lt)?;
        let target = parse_type_ref(p)?;
        p.expect(&TokenKind::Gt)?;
        p.expect(&TokenKind::LParen)?;
        let owner = parse_expr_reset_in(p)?;
        p.expect(&TokenKind::RParen)?;
        return Ok(Expr {
            kind: ExprKind::OwnedAll {
                target,
                owner: Box::new(owner),
            },
            span: p.span_from(start),
        });
    }
    if p.eat_kw("count") {
        p.expect(&TokenKind::LParen)?;
        let inner = parse_expr_reset_in(p)?;
        p.expect(&TokenKind::RParen)?;
        return Ok(Expr {
            kind: ExprKind::Count(Box::new(inner)),
            span: p.span_from(start),
        });
    }
    if p.eat_kw("sum") {
        p.expect(&TokenKind::LParen)?;
        let inner = parse_expr_reset_in(p)?;
        p.expect(&TokenKind::RParen)?;
        return Ok(Expr {
            kind: ExprKind::Sum(Box::new(inner)),
            span: p.span_from(start),
        });
    }
    if p.eat_kw("rem") {
        p.expect(&TokenKind::LParen)?;
        let inner = parse_expr_reset_in(p)?;
        p.expect(&TokenKind::Comma)?;
        let (modulus, _) = parse_pos_int_bigint(p)?;
        p.expect(&TokenKind::RParen)?;
        return Ok(Expr {
            kind: ExprKind::Rem {
                expr: Box::new(inner),
                modulus,
            },
            span: p.span_from(start),
        });
    }

    match p.peek_kind().clone() {
        TokenKind::StringLit(s) => {
            p.bump();
            Ok(Expr {
                kind: ExprKind::String(s),
                span: p.span_from(start),
            })
        }
        TokenKind::IntLit(n) => {
            p.bump();
            if p.eat_kw("mod") {
                let (modulus, _) = parse_pos_int_bigint(p)?;
                Ok(Expr {
                    kind: ExprKind::Fp(FpLit { value: n, modulus }),
                    span: p.span_from(start),
                })
            } else {
                Ok(Expr {
                    kind: ExprKind::Int(n),
                    span: p.span_from(start),
                })
            }
        }
        TokenKind::RatLit { num, den } => {
            p.bump();
            Ok(Expr {
                kind: ExprKind::Rat { num, den },
                span: p.span_from(start),
            })
        }
        TokenKind::LowerIdent(name) => {
            p.bump();
            Ok(Expr {
                kind: ExprKind::Var(name),
                span: p.span_from(start),
            })
        }
        TokenKind::UpperIdent(m) => {
            if p.peek_n(1).kind == TokenKind::Dot
                && matches!(p.peek_n(2).kind, TokenKind::LowerIdent(_))
            {
                p.bump();
                p.bump();
                let (name, _) = p.expect_lower()?;
                Ok(Expr {
                    kind: ExprKind::QualDecl(DeclRef {
                        module: Some(m),
                        name,
                        span: p.span_from(start),
                    }),
                    span: p.span_from(start),
                })
            } else {
                let tr = parse_type_ref(p)?;
                Ok(Expr {
                    kind: ExprKind::Ctor(tr),
                    span: p.span_from(start),
                })
            }
        }
        TokenKind::LParen => {
            p.bump();
            with_reset_expr_flags(p, |p| {
                let first = parse_expr(p)?;
                if p.eat(&TokenKind::Colon) {
                    let ty = parse_type_expr(p)?;
                    p.expect(&TokenKind::RParen)?;
                    Ok(Expr {
                        kind: ExprKind::Annotated {
                            expr: Box::new(first),
                            ty,
                        },
                        span: p.span_from(start),
                    })
                } else if p.eat(&TokenKind::Comma) {
                    let mut items = vec![first];
                    items.push(parse_expr(p)?);
                    while p.eat(&TokenKind::Comma) {
                        items.push(parse_expr(p)?);
                    }
                    p.expect(&TokenKind::RParen)?;
                    Ok(Expr {
                        kind: ExprKind::Tuple(items),
                        span: p.span_from(start),
                    })
                } else {
                    p.expect(&TokenKind::RParen)?;
                    Ok(first)
                }
            })
        }
        TokenKind::LBracket => {
            with_reset_expr_flags(p, |p| parse_collection_or_comp(p, start, false))
        }
        TokenKind::LBrace => with_reset_expr_flags(p, |p| parse_collection_or_comp(p, start, true)),
        _ => Err(p.err_here(
            "syntax_error",
            format!("expected expression, found {}", p.peek_kind().describe()),
        )),
    }
}

fn parse_collection_or_comp(p: &mut Parser<'_>, start: usize, is_set: bool) -> LangResult<Expr> {
    let close = if is_set {
        TokenKind::RBrace
    } else {
        TokenKind::RBracket
    };
    p.bump();
    if p.eat(&close) {
        return Ok(Expr {
            kind: if is_set {
                ExprKind::SetLit(Vec::new())
            } else {
                ExprKind::ListLit(Vec::new())
            },
            span: p.span_from(start),
        });
    }
    let first = parse_expr(p)?;
    if p.eat(&TokenKind::Pipe) {
        let (var, _) = p.expect_lower()?;
        p.expect_kw("in")?;
        let iter = parse_expr(p)?;
        let filter = if p.eat_kw("where") {
            Some(Box::new(parse_expr(p)?))
        } else {
            None
        };
        p.expect(&close)?;
        let kind = if is_set {
            ExprKind::SetComp {
                elem: Box::new(first),
                var,
                iter: Box::new(iter),
                filter,
            }
        } else {
            ExprKind::ListComp {
                elem: Box::new(first),
                var,
                iter: Box::new(iter),
                filter,
            }
        };
        Ok(Expr {
            kind,
            span: p.span_from(start),
        })
    } else {
        let mut items = vec![first];
        while p.eat(&TokenKind::Comma) {
            items.push(parse_expr(p)?);
        }
        p.expect(&close)?;
        Ok(Expr {
            kind: if is_set {
                ExprKind::SetLit(items)
            } else {
                ExprKind::ListLit(items)
            },
            span: p.span_from(start),
        })
    }
}

pub fn parse_pattern(p: &mut Parser<'_>) -> LangResult<Pattern> {
    p.with_depth(parse_pattern_inner)
}

fn parse_pattern_inner(p: &mut Parser<'_>) -> LangResult<Pattern> {
    let start = p.peek().span.start;
    if p.eat(&TokenKind::Underscore) {
        return Ok(Pattern {
            kind: PatternKind::Wildcard,
            span: p.span_from(start),
        });
    }
    if p.eat_kw("unit") {
        return Ok(Pattern {
            kind: PatternKind::Unit,
            span: p.span_from(start),
        });
    }
    if p.eat_kw("true") {
        return Ok(Pattern {
            kind: PatternKind::Bool(true),
            span: p.span_from(start),
        });
    }
    if p.eat_kw("false") {
        return Ok(Pattern {
            kind: PatternKind::Bool(false),
            span: p.span_from(start),
        });
    }
    if p.eat_kw("none") {
        return Ok(Pattern {
            kind: PatternKind::None,
            span: p.span_from(start),
        });
    }
    if p.eat_kw("some") {
        p.expect(&TokenKind::LParen)?;
        let inner = parse_pattern(p)?;
        p.expect(&TokenKind::RParen)?;
        return Ok(Pattern {
            kind: PatternKind::Some(Box::new(inner)),
            span: p.span_from(start),
        });
    }
    match p.peek_kind().clone() {
        TokenKind::StringLit(s) => {
            p.bump();
            Ok(Pattern {
                kind: PatternKind::String(s),
                span: p.span_from(start),
            })
        }
        TokenKind::Minus | TokenKind::IntLit(_) | TokenKind::RatLit { .. } => {
            let (num_lit, _) = parse_signed_number(p)?;
            match num_lit {
                crate::ast::types::RatOrIntLit::Int(v) => {
                    if p.at_kw("mod") {
                        let (fp, span) = parse_fp_lit_after_signed_int(p, v, start)?;
                        Ok(Pattern {
                            kind: PatternKind::Fp(fp),
                            span,
                        })
                    } else {
                        Ok(Pattern {
                            kind: PatternKind::Int(v),
                            span: p.span_from(start),
                        })
                    }
                }
                crate::ast::types::RatOrIntLit::Rat { num, den } => Ok(Pattern {
                    kind: PatternKind::Rat { num, den },
                    span: p.span_from(start),
                }),
            }
        }
        TokenKind::LParen => {
            p.bump();
            let first = parse_pattern(p)?;
            p.expect(&TokenKind::Comma)?;
            let mut items = vec![first];
            items.push(parse_pattern(p)?);
            while p.eat(&TokenKind::Comma) {
                items.push(parse_pattern(p)?);
            }
            p.expect(&TokenKind::RParen)?;
            Ok(Pattern {
                kind: PatternKind::Tuple(items),
                span: p.span_from(start),
            })
        }
        TokenKind::UpperIdent(_) => {
            let path = parse_type_ref(p)?;
            let mut args = Vec::new();
            if p.eat(&TokenKind::LParen) {
                if *p.peek_kind() != TokenKind::RParen {
                    args.push(parse_pattern(p)?);
                    while p.eat(&TokenKind::Comma) {
                        args.push(parse_pattern(p)?);
                    }
                }
                p.expect(&TokenKind::RParen)?;
            }
            Ok(Pattern {
                kind: PatternKind::Ctor { path, args },
                span: p.span_from(start),
            })
        }
        TokenKind::LowerIdent(name) => {
            p.bump();
            Ok(Pattern {
                kind: PatternKind::Var(name),
                span: p.span_from(start),
            })
        }
        _ => Err(p.err_here(
            "syntax_error",
            format!("expected pattern, found {}", p.peek_kind().describe()),
        )),
    }
}

pub fn parse_fp_lit_from_signed(
    p: &mut Parser<'_>,
    val: BigInt,
    start: usize,
) -> LangResult<FpLit> {
    let (fp, _) = parse_fp_lit_after_signed_int(p, val, start)?;
    Ok(fp)
}
