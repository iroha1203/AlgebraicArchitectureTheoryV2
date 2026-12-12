//! `Expr` 型検査：添字・二項演算検査。

use super::{ExprCheckEnv, check_expr, is_int_literal, types_ref_compatible};
use crate::ast::expr::{BinaryOp, Expr};
use crate::check::schema::{ResolvedType, span_err};
use crate::digest::format_resolved_type as fmt_ty;
use crate::error::LangResult;
use crate::span::{SourceFile, Span};
use crate::typed::{TypedExpr, TypedExprKind};

pub(crate) fn check_index(
    target: &Expr,
    index: &Expr,
    span: Span,
    env: &mut ExprCheckEnv<'_>,
    files: &[SourceFile],
) -> LangResult<TypedExpr> {
    let typed_target = check_expr(target, None, env, files)?;
    match typed_target.ty.clone() {
        ResolvedType::List(elem) => {
            let typed_index = check_expr(index, Some(&ResolvedType::Z), env, files)?;
            if typed_index.ty != ResolvedType::Z {
                return Err(span_err(
                    files,
                    index.span,
                    "type_mismatch",
                    format!(
                        "`List` index must have type `Z`, found `{}`",
                        fmt_ty(&typed_index.ty)
                    ),
                ));
            }
            Ok(TypedExpr {
                kind: TypedExprKind::Index {
                    target: Box::new(typed_target),
                    index: Box::new(typed_index),
                },
                ty: *elem,
            })
        }
        ResolvedType::Map(k, v) => {
            let typed_index = check_expr(index, Some(&k), env, files)?;
            if !types_ref_compatible(&typed_index.ty, &k) {
                return Err(span_err(
                    files,
                    index.span,
                    "type_mismatch",
                    format!(
                        "`Map` index expects `{}`, found `{}`",
                        fmt_ty(&k),
                        fmt_ty(&typed_index.ty)
                    ),
                ));
            }
            Ok(TypedExpr {
                kind: TypedExprKind::Index {
                    target: Box::new(typed_target),
                    index: Box::new(typed_index),
                },
                ty: *v,
            })
        }
        other => Err(span_err(
            files,
            span,
            "type_mismatch",
            format!("cannot index value of type `{}`", fmt_ty(&other)),
        )),
    }
}

pub(crate) fn check_binary(
    op: BinaryOp,
    lhs: &Expr,
    rhs: &Expr,
    expected: Option<&ResolvedType>,
    span: Span,
    env: &mut ExprCheckEnv<'_>,
    files: &[SourceFile],
) -> LangResult<TypedExpr> {
    match op {
        BinaryOp::Implies | BinaryOp::Or | BinaryOp::And => {
            let typed_lhs = check_expr(lhs, Some(&ResolvedType::Bool), env, files)?;
            let typed_rhs = check_expr(rhs, Some(&ResolvedType::Bool), env, files)?;
            if typed_lhs.ty != ResolvedType::Bool || typed_rhs.ty != ResolvedType::Bool {
                return Err(span_err(
                    files,
                    span,
                    "type_mismatch",
                    format!(
                        "logical operator expects `Bool`, found `{}` and `{}`",
                        fmt_ty(&typed_lhs.ty),
                        fmt_ty(&typed_rhs.ty)
                    ),
                ));
            }
            Ok(TypedExpr {
                kind: TypedExprKind::Binary {
                    op,
                    lhs: Box::new(typed_lhs),
                    rhs: Box::new(typed_rhs),
                },
                ty: ResolvedType::Bool,
            })
        }
        BinaryOp::In => {
            let typed_rhs = check_expr(rhs, None, env, files)?;
            let expected_elem = match &typed_rhs.ty {
                ResolvedType::Set(t) | ResolvedType::List(t) => t.as_ref().clone(),
                ResolvedType::Map(k, _) => k.as_ref().clone(),
                other => {
                    return Err(span_err(
                        files,
                        rhs.span,
                        "type_mismatch",
                        format!(
                            "`in` right-hand side must be `Set`, `List`, or `Map`, found `{}`",
                            fmt_ty(other)
                        ),
                    ));
                }
            };
            let typed_lhs = check_expr(lhs, Some(&expected_elem), env, files)?;
            if !types_ref_compatible(&typed_lhs.ty, &expected_elem) {
                return Err(span_err(
                    files,
                    lhs.span,
                    "type_mismatch",
                    format!(
                        "`in` left-hand side `{}` does not match `{}`",
                        fmt_ty(&typed_lhs.ty),
                        fmt_ty(&expected_elem)
                    ),
                ));
            }
            Ok(TypedExpr {
                kind: TypedExprKind::Binary {
                    op,
                    lhs: Box::new(typed_lhs),
                    rhs: Box::new(typed_rhs),
                },
                ty: ResolvedType::Bool,
            })
        }
        BinaryOp::Eq
        | BinaryOp::NotEq
        | BinaryOp::Lt
        | BinaryOp::LtEq
        | BinaryOp::Gt
        | BinaryOp::GtEq => {
            let (typed_lhs, typed_rhs) =
                check_pair_with_q_literal_inference(lhs, rhs, None, env, files)?;
            let is_order = matches!(
                op,
                BinaryOp::Lt | BinaryOp::LtEq | BinaryOp::Gt | BinaryOp::GtEq
            );
            let types_ok = if is_order {
                typed_lhs.ty == typed_rhs.ty
            } else {
                types_ref_compatible(&typed_lhs.ty, &typed_rhs.ty)
            };
            if !types_ok {
                return Err(span_err(
                    files,
                    span,
                    "coeff_domain_mismatch",
                    format!(
                        "cannot compare `{}` and `{}` without matching types",
                        fmt_ty(&typed_lhs.ty),
                        fmt_ty(&typed_rhs.ty)
                    ),
                ));
            }
            if is_order {
                match &typed_lhs.ty {
                    ResolvedType::Z | ResolvedType::Q => Ok(TypedExpr {
                        kind: TypedExprKind::Binary {
                            op,
                            lhs: Box::new(typed_lhs),
                            rhs: Box::new(typed_rhs),
                        },
                        ty: ResolvedType::Bool,
                    }),
                    other => Err(span_err(
                        files,
                        span,
                        "type_mismatch",
                        format!(
                            "ordering comparison is only valid for `Z` or `Q`, found `{}`",
                            fmt_ty(other)
                        ),
                    )),
                }
            } else {
                if typed_lhs.ty.contains_fn() || typed_rhs.ty.contains_fn() {
                    return Err(span_err(
                        files,
                        span,
                        "type_mismatch",
                        "cannot compare function values for equality",
                    ));
                }
                Ok(TypedExpr {
                    kind: TypedExprKind::Binary {
                        op,
                        lhs: Box::new(typed_lhs),
                        rhs: Box::new(typed_rhs),
                    },
                    ty: ResolvedType::Bool,
                })
            }
        }
        BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul => {
            let arith_exp = match expected {
                Some(t @ (ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_))) => Some(t),
                _ => None,
            };
            let (typed_lhs, typed_rhs) =
                check_pair_with_q_literal_inference(lhs, rhs, arith_exp, env, files)?;
            if typed_lhs.ty != typed_rhs.ty {
                return Err(span_err(
                    files,
                    span,
                    "coeff_domain_mismatch",
                    format!(
                        "arithmetic cannot mix `{}` and `{}`",
                        fmt_ty(&typed_lhs.ty),
                        fmt_ty(&typed_rhs.ty)
                    ),
                ));
            }
            match &typed_lhs.ty {
                ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_) => {
                    let ty = typed_lhs.ty.clone();
                    Ok(TypedExpr {
                        kind: TypedExprKind::Binary {
                            op,
                            lhs: Box::new(typed_lhs),
                            rhs: Box::new(typed_rhs),
                        },
                        ty,
                    })
                }
                other => Err(span_err(
                    files,
                    span,
                    "type_mismatch",
                    format!(
                        "arithmetic requires `Z`, `Q`, or `Fp(p)`, found `{}`",
                        fmt_ty(other)
                    ),
                )),
            }
        }
    }
}

fn check_pair_with_q_literal_inference(
    lhs: &Expr,
    rhs: &Expr,
    expected: Option<&ResolvedType>,
    env: &mut ExprCheckEnv<'_>,
    files: &[SourceFile],
) -> LangResult<(TypedExpr, TypedExpr)> {
    if is_int_literal(lhs) && !is_int_literal(rhs) {
        let rt = check_expr(rhs, expected, env, files)?;
        let lt = check_expr(lhs, Some(&rt.ty), env, files)?;
        Ok((lt, rt))
    } else {
        let lt = check_expr(lhs, expected, env, files)?;
        let rt = check_expr(rhs, Some(&lt.ty), env, files)?;
        Ok((lt, rt))
    }
}
