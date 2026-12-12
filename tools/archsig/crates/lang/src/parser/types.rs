//! 共通型・リテラル・修飾参照パーサ（`definitions.md §1.2, §1.3, §2`）。

use crate::ast::types::{
    DeclRef, FieldPath, FpLit, OwnerVar, Param, PrimitiveType, RatOrIntLit, TypeExpr, TypeExprKind,
    TypeRef,
};
use crate::error::LangResult;
use crate::lexer::{TokenKind, is_field_contextual_keyword, is_valid_field_key};
use crate::parser::Parser;
use crate::span::Span;
use num_bigint::{BigInt, BigUint};
use num_traits::Zero;

pub fn parse_type_ref(p: &mut Parser<'_>) -> LangResult<TypeRef> {
    let start = p.peek().span.start;
    let (first, _) = p.expect_upper()?;
    let mut segments = vec![first];
    while *p.peek_kind() == TokenKind::Dot && matches!(p.peek_n(1).kind, TokenKind::UpperIdent(_)) {
        p.bump();
        let (seg, _) = p.expect_upper()?;
        segments.push(seg);
    }
    Ok(TypeRef {
        segments,
        span: p.span_from(start),
    })
}

pub fn parse_decl_ref(p: &mut Parser<'_>) -> LangResult<DeclRef> {
    let start = p.peek().span.start;
    match p.peek_kind().clone() {
        TokenKind::UpperIdent(m) => {
            p.bump();
            p.expect(&TokenKind::Dot)?;
            let (name, _) = p.expect_lower()?;
            Ok(DeclRef {
                module: Some(m),
                name,
                span: p.span_from(start),
            })
        }
        TokenKind::LowerIdent(name) => {
            p.bump();
            Ok(DeclRef {
                module: None,
                name,
                span: p.span_from(start),
            })
        }
        _ => Err(p.err_here(
            "syntax_error",
            format!(
                "expected declaration reference, found {}",
                p.peek_kind().describe()
            ),
        )),
    }
}

pub fn parse_field_path(p: &mut Parser<'_>) -> LangResult<FieldPath> {
    let start = p.peek().span.start;
    let type_ref = parse_type_ref(p)?;
    p.expect(&TokenKind::Dot)?;
    let (field, _) = parse_field_key(p)?;
    Ok(FieldPath {
        type_ref,
        field,
        span: p.span_from(start),
    })
}

/// `.atoms` のフィールド宣言名（`LowerIdent` または式語彙・`from`/`to` 以外の文脈キーワード）。
pub fn parse_field_decl_name(p: &mut Parser<'_>) -> LangResult<(String, Span)> {
    let tok = p.peek().clone();
    match tok.kind {
        TokenKind::LowerIdent(s) => {
            p.bump();
            Ok((s, tok.span))
        }
        TokenKind::Keyword(ref kw) if is_field_contextual_keyword(kw) => {
            let s = kw.clone();
            p.bump();
            Ok((s, tok.span))
        }
        _ => Err(p.err_here(
            "syntax_error",
            format!(
                "expected field name (`LowerIdent` or contextual keyword), found {}",
                p.peek_kind().describe()
            ),
        )),
    }
}

/// `FieldKey ::= LowerIdent | <contextual-keyword> | "from" | "to"`。
pub fn parse_field_key(p: &mut Parser<'_>) -> LangResult<(String, Span)> {
    let tok = p.peek().clone();
    match tok.kind {
        TokenKind::LowerIdent(s) => {
            p.bump();
            Ok((s, tok.span))
        }
        TokenKind::Keyword(ref kw) if is_valid_field_key(kw) => {
            let s = kw.clone();
            p.bump();
            Ok((s, tok.span))
        }
        _ => Err(p.err_here(
            "syntax_error",
            format!(
                "expected field name (`LowerIdent`, contextual keyword, `from`, or `to`), found {}",
                p.peek_kind().describe()
            ),
        )),
    }
}

pub fn parse_pos_int_bigint(p: &mut Parser<'_>) -> LangResult<(BigUint, Span)> {
    let tok = p.peek().clone();
    match tok.kind {
        TokenKind::IntLit(n) => {
            if n <= BigInt::zero() {
                return Err(p.err_at(
                    tok.span,
                    "expected_positive_integer",
                    format!("expected positive integer >= 1, found `{n}`"),
                ));
            }
            p.bump();
            let (_, mag) = n.into_parts();
            Ok((mag, tok.span))
        }
        _ => Err(p.err_here(
            "syntax_error",
            format!(
                "expected positive integer, found {}",
                p.peek_kind().describe()
            ),
        )),
    }
}

pub fn parse_pos_u64(p: &mut Parser<'_>) -> LangResult<(u64, Span)> {
    let (val, span) = parse_pos_int_bigint(p)?;
    let v = u64::try_from(&val).map_err(|_| {
        p.err_at(
            span,
            "integer_overflow",
            format!("integer literal `{val}` exceeds u64"),
        )
    })?;
    Ok((v, span))
}

pub fn parse_nonneg_u64(p: &mut Parser<'_>) -> LangResult<(u64, Span)> {
    let tok = p.peek().clone();
    match tok.kind {
        TokenKind::IntLit(n) => {
            p.bump();
            let v = u64::try_from(&n).map_err(|_| {
                p.err_at(
                    tok.span,
                    "integer_overflow",
                    format!("integer literal `{n}` exceeds u64"),
                )
            })?;
            Ok((v, tok.span))
        }
        _ => Err(p.err_here(
            "syntax_error",
            format!(
                "expected non-negative integer, found {}",
                p.peek_kind().describe()
            ),
        )),
    }
}

pub fn parse_nonneg_u32(p: &mut Parser<'_>) -> LangResult<(u32, Span)> {
    let tok = p.peek().clone();
    match tok.kind {
        TokenKind::IntLit(n) => {
            p.bump();
            let v = u32::try_from(&n).map_err(|_| {
                p.err_at(
                    tok.span,
                    "integer_overflow",
                    format!("exponent `{n}` exceeds u32"),
                )
            })?;
            Ok((v, tok.span))
        }
        _ => Err(p.err_here(
            "syntax_error",
            format!(
                "expected non-negative integer exponent, found {}",
                p.peek_kind().describe()
            ),
        )),
    }
}

pub fn parse_nonneg_rat_lit(p: &mut Parser<'_>) -> LangResult<(RatOrIntLit, Span)> {
    let tok = p.peek().clone();
    match tok.kind {
        TokenKind::IntLit(n) => {
            p.bump();
            Ok((RatOrIntLit::Int(n), tok.span))
        }
        TokenKind::RatLit { num, den } => {
            p.bump();
            Ok((RatOrIntLit::Rat { num, den }, tok.span))
        }
        _ => Err(p.err_here(
            "syntax_error",
            format!(
                "expected non-negative integer or rational literal, found {}",
                p.peek_kind().describe()
            ),
        )),
    }
}

pub fn parse_signed_number(p: &mut Parser<'_>) -> LangResult<(RatOrIntLit, Span)> {
    let start = p.peek().span.start;
    let neg = p.eat(&TokenKind::Minus);
    let tok = p.peek().clone();
    match tok.kind {
        TokenKind::IntLit(n) => {
            p.bump();
            if neg && n.is_zero() {
                return Err(p.err_at(
                    p.span_from(start),
                    "negative_zero_forbidden",
                    "`-0` is forbidden; write `0`",
                ));
            }
            let signed = if neg { -n } else { n };
            Ok((RatOrIntLit::Int(signed), p.span_from(start)))
        }
        TokenKind::RatLit { num, den } => {
            p.bump();
            if neg && num.is_zero() {
                return Err(p.err_at(
                    p.span_from(start),
                    "negative_zero_forbidden",
                    "`-0/k` is forbidden; write `0/1`",
                ));
            }
            let signed = if neg { -num } else { num };
            Ok((RatOrIntLit::Rat { num: signed, den }, p.span_from(start)))
        }
        _ => Err(p.err_here(
            "syntax_error",
            format!(
                "expected signed integer or rational literal, found {}",
                p.peek_kind().describe()
            ),
        )),
    }
}

pub fn parse_fp_lit_after_signed_int(
    p: &mut Parser<'_>,
    value: BigInt,
    start: usize,
) -> LangResult<(FpLit, Span)> {
    p.expect_kw("mod")?;
    let (modulus, _) = parse_pos_int_bigint(p)?;
    Ok((FpLit { value, modulus }, p.span_from(start)))
}

pub fn parse_type_expr(p: &mut Parser<'_>) -> LangResult<TypeExpr> {
    p.with_depth(parse_type_expr_inner)
}

fn parse_type_expr_inner(p: &mut Parser<'_>) -> LangResult<TypeExpr> {
    let start = p.peek().span.start;
    match p.peek_kind().clone() {
        TokenKind::BuiltinType(name) => {
            p.bump();
            let kind = match name.as_str() {
                "Unit" => TypeExprKind::Primitive(PrimitiveType::Unit),
                "Bool" => TypeExprKind::Primitive(PrimitiveType::Bool),
                "Text" => TypeExprKind::Primitive(PrimitiveType::Text),
                "Z" => TypeExprKind::Primitive(PrimitiveType::Z),
                "Q" => TypeExprKind::Primitive(PrimitiveType::Q),
                "Fp" => {
                    p.expect(&TokenKind::LParen)?;
                    let (modulus, _) = parse_pos_int_bigint(p)?;
                    p.expect(&TokenKind::RParen)?;
                    TypeExprKind::Primitive(PrimitiveType::Fp(modulus))
                }
                "Ref" => {
                    p.expect(&TokenKind::Lt)?;
                    let target = parse_type_ref(p)?;
                    p.expect(&TokenKind::Gt)?;
                    TypeExprKind::Ref(target)
                }
                "Owned" => {
                    p.expect(&TokenKind::Lt)?;
                    let target = parse_type_ref(p)?;
                    p.expect(&TokenKind::Comma)?;
                    let owner = if p.eat_kw("self") {
                        OwnerVar::SelfOwner
                    } else {
                        let (id, _) = p.expect_lower()?;
                        OwnerVar::Ident(id)
                    };
                    p.expect(&TokenKind::Gt)?;
                    TypeExprKind::Owned { target, owner }
                }
                "List" => {
                    p.expect(&TokenKind::Lt)?;
                    let inner = parse_type_expr(p)?;
                    p.expect(&TokenKind::Gt)?;
                    TypeExprKind::List(Box::new(inner))
                }
                "Set" => {
                    p.expect(&TokenKind::Lt)?;
                    let inner = parse_type_expr(p)?;
                    p.expect(&TokenKind::Gt)?;
                    TypeExprKind::Set(Box::new(inner))
                }
                "Option" => {
                    p.expect(&TokenKind::Lt)?;
                    let inner = parse_type_expr(p)?;
                    p.expect(&TokenKind::Gt)?;
                    TypeExprKind::Option(Box::new(inner))
                }
                "Map" => {
                    p.expect(&TokenKind::Lt)?;
                    let k = parse_type_expr(p)?;
                    p.expect(&TokenKind::Comma)?;
                    let v = parse_type_expr(p)?;
                    p.expect(&TokenKind::Gt)?;
                    TypeExprKind::Map(Box::new(k), Box::new(v))
                }
                "Fn" => {
                    p.expect(&TokenKind::Lt)?;
                    p.expect(&TokenKind::LParen)?;
                    let mut params = Vec::new();
                    if *p.peek_kind() != TokenKind::RParen {
                        params.push(parse_type_expr(p)?);
                        while p.eat(&TokenKind::Comma) {
                            params.push(parse_type_expr(p)?);
                        }
                    }
                    p.expect(&TokenKind::RParen)?;
                    p.expect(&TokenKind::Arrow)?;
                    let ret = parse_type_expr(p)?;
                    p.expect(&TokenKind::Gt)?;
                    TypeExprKind::Fn {
                        params,
                        ret: Box::new(ret),
                    }
                }
                other => {
                    return Err(p.err_at(
                        p.span_from(start),
                        "syntax_error",
                        format!("unknown builtin type `{other}`"),
                    ));
                }
            };
            Ok(TypeExpr {
                kind,
                span: p.span_from(start),
            })
        }
        TokenKind::LParen => {
            p.bump();
            let first = parse_type_expr(p)?;
            p.expect(&TokenKind::Comma)?;
            let mut items = vec![first];
            items.push(parse_type_expr(p)?);
            while p.eat(&TokenKind::Comma) {
                items.push(parse_type_expr(p)?);
            }
            p.expect(&TokenKind::RParen)?;
            Ok(TypeExpr {
                kind: TypeExprKind::Tuple(items),
                span: p.span_from(start),
            })
        }
        TokenKind::UpperIdent(_) => {
            let tr = parse_type_ref(p)?;
            Ok(TypeExpr {
                kind: TypeExprKind::Named(tr),
                span: p.span_from(start),
            })
        }
        _ => Err(p.err_here(
            "syntax_error",
            format!(
                "expected type expression, found {}",
                p.peek_kind().describe()
            ),
        )),
    }
}

pub fn parse_param(p: &mut Parser<'_>) -> LangResult<Param> {
    let start = p.peek().span.start;
    let (name, _) = p.expect_lower()?;
    p.expect(&TokenKind::Colon)?;
    let ty = parse_type_expr(p)?;
    Ok(Param {
        name,
        ty,
        span: p.span_from(start),
    })
}

pub fn parse_param_list(p: &mut Parser<'_>) -> LangResult<Vec<Param>> {
    let mut params = Vec::new();
    params.push(parse_param(p)?);
    while p.eat(&TokenKind::Comma) {
        params.push(parse_param(p)?);
    }
    Ok(params)
}

pub fn parse_opt_paren_params(p: &mut Parser<'_>) -> LangResult<Vec<Param>> {
    p.expect(&TokenKind::LParen)?;
    let mut params = Vec::new();
    if *p.peek_kind() != TokenKind::RParen {
        params = parse_param_list(p)?;
    }
    p.expect(&TokenKind::RParen)?;
    Ok(params)
}
