//! 統一 Law DSL 式 AST から TLA+ 式文字列への fail-closed 変換器（`archsig_tla_bridge.md §2.2`）。

use archsig_lang::ast::expr::{BinaryOp, Expr, ExprKind, UnaryOp};
use std::collections::BTreeMap;

/// TLA+ 式変換コンテキスト。
pub struct ExprContext<'a> {
    pub decl_name: &'a str,
    pub entity_param: &'a str,
    pub field_to_var: &'a BTreeMap<String, String>,
    pub extra_param_to_tla: &'a BTreeMap<String, String>,
}

/// 最小スカラー（`Z`, `Bool`）サブセットのみを TLA+ へ変換し、非対応構文は明示エラーで停止する。
pub fn translate_expr(ctx: &ExprContext<'_>, expr: &Expr) -> Result<String, String> {
    match &expr.kind {
        ExprKind::Bool(true) => Ok("TRUE".to_owned()),
        ExprKind::Bool(false) => Ok("FALSE".to_owned()),
        ExprKind::Int(n) => Ok(n.to_string()),
        ExprKind::Unary { op, expr: inner } => {
            let s = translate_expr(ctx, inner)?;
            match op {
                UnaryOp::Not => Ok(format!("(~({s}))")),
                UnaryOp::Neg => Ok(format!("(-({s}))")),
            }
        }
        ExprKind::Binary { op, lhs, rhs } => {
            let l = translate_expr(ctx, lhs)?;
            let r = translate_expr(ctx, rhs)?;
            let sym = match op {
                BinaryOp::Implies => "=>",
                BinaryOp::Or => "\\/",
                BinaryOp::And => "/\\",
                BinaryOp::Eq => "=",
                BinaryOp::NotEq => "#",
                BinaryOp::Lt => "<",
                BinaryOp::LtEq => "<=",
                BinaryOp::Gt => ">",
                BinaryOp::GtEq => ">=",
                BinaryOp::Add => "+",
                BinaryOp::Sub => "-",
                BinaryOp::Mul => "*",
                BinaryOp::In => {
                    return Err(format!(
                        "unsupported operator `in` in `{}`: set membership is outside TLA+ export subset",
                        ctx.decl_name
                    ));
                }
            };
            Ok(format!("({l} {sym} {r})"))
        }
        ExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let c = translate_expr(ctx, cond)?;
            let t = translate_expr(ctx, then_branch)?;
            let e = translate_expr(ctx, else_branch)?;
            Ok(format!("(IF {c} THEN {t} ELSE {e})"))
        }
        ExprKind::Var(name) => ctx.extra_param_to_tla.get(name).cloned().ok_or_else(|| {
            format!(
                "unsupported bare identifier `{name}` in `{}`: expected action parameter or `{}.<field>`",
                ctx.decl_name, ctx.entity_param
            )
        }),
        ExprKind::FieldAccess {
            target,
            field,
            primed,
        } => {
            if *primed {
                return Err(format!(
                    "unsupported primed field `{field}'` in `{}`",
                    ctx.decl_name
                ));
            }
            if let ExprKind::Var(base) = &target.kind
                && base == ctx.entity_param
            {
                return ctx.field_to_var.get(field).cloned().ok_or_else(|| {
                    format!(
                        "field `{field}` referenced in `{}` is not a supported Z/Bool field",
                        ctx.decl_name
                    )
                });
            }
            Err(format!(
                "unsupported nested field access `.{field}` in `{}`: only `{}.<field>` is supported",
                ctx.decl_name, ctx.entity_param
            ))
        }
        other => Err(format!(
            "unsupported expression `{}` in `{}`: TLA+ export fails closed without approximation",
            expr_kind_label(other),
            ctx.decl_name
        )),
    }
}

fn expr_kind_label(kind: &ExprKind) -> &'static str {
    match kind {
        ExprKind::Quant { .. } => "quantifier(forall/exists)",
        ExprKind::Match { .. } => "match",
        ExprKind::Let { .. } => "let",
        ExprKind::Call { .. } => "call",
        ExprKind::QualDecl(_) => "qualified_decl",
        ExprKind::Rem { .. } => "rem",
        ExprKind::OwnedAll { .. } => "owned_all",
        ExprKind::Tuple(_) => "tuple",
        ExprKind::ListLit(_) => "list_literal",
        ExprKind::SetLit(_) => "set_literal",
        ExprKind::ListComp { .. } => "list_comprehension",
        ExprKind::SetComp { .. } => "set_comprehension",
        ExprKind::None => "none",
        ExprKind::Some(_) => "some",
        ExprKind::Ctor(_) => "ctor",
        ExprKind::String(_) => "string_literal",
        ExprKind::Unit => "unit_literal",
        ExprKind::Rat { .. } => "rational_literal",
        ExprKind::Fp(_) => "fp_literal",
        ExprKind::Annotated { .. } => "type_annotation",
        ExprKind::Count(_) => "count",
        ExprKind::Sum(_) => "sum",
        ExprKind::Index { .. } => "index",
        ExprKind::TupleIndex { .. } => "tuple_index",
        ExprKind::Pow { .. } => "pow",
        _ => "expression",
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use archsig_lang::span::Span;
    use num_bigint::BigInt;

    fn mk(kind: ExprKind) -> Expr {
        Expr {
            kind,
            span: Span::new(0, 0, 0),
        }
    }

    #[test]
    fn translates_scalar_subset_and_rejects_in_or_quantifier() -> Result<(), String> {
        let field_to_var = BTreeMap::from([
            ("flag".to_owned(), "flag".to_owned()),
            ("count".to_owned(), "count".to_owned()),
        ]);
        let extra = BTreeMap::from([("count".to_owned(), "count_1".to_owned())]);
        let ctx = ExprContext {
            decl_name: "M.step",
            entity_param: "s",
            field_to_var: &field_to_var,
            extra_param_to_tla: &extra,
        };
        let expr = mk(ExprKind::If {
            cond: Box::new(mk(ExprKind::Unary {
                op: UnaryOp::Not,
                expr: Box::new(mk(ExprKind::FieldAccess {
                    target: Box::new(mk(ExprKind::Var("s".to_owned()))),
                    field: "flag".to_owned(),
                    primed: false,
                })),
            })),
            then_branch: Box::new(mk(ExprKind::Unary {
                op: UnaryOp::Neg,
                expr: Box::new(mk(ExprKind::Var("count".to_owned()))),
            })),
            else_branch: Box::new(mk(ExprKind::Binary {
                op: BinaryOp::Add,
                lhs: Box::new(mk(ExprKind::FieldAccess {
                    target: Box::new(mk(ExprKind::Var("s".to_owned()))),
                    field: "count".to_owned(),
                    primed: false,
                })),
                rhs: Box::new(mk(ExprKind::Var("count".to_owned()))),
            })),
        });
        let got = translate_expr(&ctx, &expr)?;
        assert_eq!(
            got,
            "(IF (~(flag)) THEN (-(count_1)) ELSE (count + count_1))"
        );

        let bad_in = mk(ExprKind::Binary {
            op: BinaryOp::In,
            lhs: Box::new(mk(ExprKind::Int(BigInt::from(1)))),
            rhs: Box::new(mk(ExprKind::SetLit(vec![mk(ExprKind::Int(BigInt::from(
                1,
            )))]))),
        });
        assert!(translate_expr(&ctx, &bad_in).is_err());
        Ok(())
    }
}
