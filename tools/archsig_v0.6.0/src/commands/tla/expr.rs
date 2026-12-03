//! ArchSig Law 式 AST から TLA+ 式文字列への fail-closed 変換器。
//!
//! 対応外の構文（量化・`match`・`let`・関数呼出し・集合/列/タプル等）は暗黙近似せず、
//! 宣言名と構文種別を添えて明示エラーを返す。

use archsig_input::law::ast::{BinOp, Expr, ExprId, ExprKind, UnOp};
use std::collections::BTreeMap;

pub struct ExprContext<'a> {
    pub decl_name: &'a str,
    pub entity_param: &'a str,
    pub field_to_var: &'a BTreeMap<String, String>,
    /// `change` 追加パラメータ名 → 衝突回避済み TLA+ 束縛変数名。
    pub extra_param_to_tla: &'a BTreeMap<String, String>,
    pub exprs: &'a [Expr],
}

pub fn translate_expr(ctx: &ExprContext<'_>, id: ExprId) -> Result<String, String> {
    let expr = ctx.exprs.get(id).ok_or_else(|| {
        format!(
            "declaration `{}` references invalid expression id {id}",
            ctx.decl_name
        )
    })?;
    match &expr.kind {
        ExprKind::Bool(true) => Ok("TRUE".to_owned()),
        ExprKind::Bool(false) => Ok("FALSE".to_owned()),
        ExprKind::Int(raw) => Ok(raw.clone()),
        ExprKind::Group(inner) => Ok(format!("({})", translate_expr(ctx, *inner)?)),
        ExprKind::Unary { op, operand } => {
            let inner = translate_expr(ctx, *operand)?;
            match op {
                UnOp::Not => Ok(format!("(~({inner}))")),
                UnOp::Neg => Ok(format!("(-({inner}))")),
            }
        }
        ExprKind::Binary { op, lhs, rhs } => {
            let l = translate_expr(ctx, *lhs)?;
            let r = translate_expr(ctx, *rhs)?;
            let sym = match op {
                BinOp::Implies => "=>",
                BinOp::Or => "\\/",
                BinOp::And => "/\\",
                BinOp::Eq => "=",
                BinOp::Ne => "#",
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::Gt => ">",
                BinOp::Ge => ">=",
                BinOp::Add => "+",
                BinOp::Sub => "-",
                BinOp::Mul => "*",
                BinOp::In => {
                    return Err(format!(
                        "unsupported operator `in` in `{}`: set membership is outside the minimal TLA+ export subset",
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
            let c = translate_expr(ctx, *cond)?;
            let t = translate_expr(ctx, *then_branch)?;
            let e = translate_expr(ctx, *else_branch)?;
            Ok(format!("(IF {c} THEN {t} ELSE {e})"))
        }
        ExprKind::Dotted(parts) => translate_dotted(ctx, parts),
        ExprKind::Field { base, name } => {
            let base_expr = ctx.exprs.get(*base).ok_or_else(|| {
                format!(
                    "declaration `{}` references invalid field base expression id {base}",
                    ctx.decl_name
                )
            })?;
            if let ExprKind::Dotted(parts) = &base_expr.kind
                && parts.len() == 1
                && parts[0].name == ctx.entity_param
            {
                return lookup_field_var(ctx, &name.name);
            }
            Err(format!(
                "unsupported nested field access `.{}` in `{}`: only direct entity field access `{}.<field>` is supported in TLA+ export",
                name.name, ctx.decl_name, ctx.entity_param
            ))
        }
        other => Err(format!(
            "unsupported expression `{}` in `{}`: TLA+ export fails closed without approximation",
            expr_kind_label(other),
            ctx.decl_name
        )),
    }
}

fn translate_dotted(
    ctx: &ExprContext<'_>,
    parts: &[archsig_input::law::ast::Ident],
) -> Result<String, String> {
    match parts {
        [single] => {
            if let Some(tla_ident) = ctx.extra_param_to_tla.get(&single.name) {
                Ok(tla_ident.clone())
            } else {
                Err(format!(
                    "unsupported bare identifier `{}` in `{}`: expected action parameter or `{}.<field>`",
                    single.name, ctx.decl_name, ctx.entity_param
                ))
            }
        }
        [base, field] if base.name == ctx.entity_param => lookup_field_var(ctx, &field.name),
        _ => {
            let joined: Vec<&str> = parts.iter().map(|p| p.name.as_str()).collect();
            Err(format!(
                "unsupported qualified expression `{}` in `{}`: only direct entity fields `{}.<field>` are supported in TLA+ export",
                joined.join("."),
                ctx.decl_name,
                ctx.entity_param
            ))
        }
    }
}

fn lookup_field_var(ctx: &ExprContext<'_>, field: &str) -> Result<String, String> {
    ctx.field_to_var.get(field).cloned().ok_or_else(|| {
        format!(
            "field `{field}` referenced in `{}` is not a supported scalar field of the exported entity",
            ctx.decl_name
        )
    })
}

fn expr_kind_label(kind: &ExprKind) -> &'static str {
    match kind {
        ExprKind::Let { .. } => "let",
        ExprKind::Match { .. } => "match",
        ExprKind::Quant { .. } => "quantifier(forall/exists)",
        ExprKind::Index { .. } => "tuple_index",
        ExprKind::Call { .. } => "call",
        ExprKind::With { .. } => "with",
        ExprKind::ThenOp => "then",
        ExprKind::Str(_) => "string_literal",
        ExprKind::Unit => "unit_literal",
        ExprKind::Tuple(_) => "tuple",
        ExprKind::ListLit { .. } => "list_literal",
        ExprKind::SetLit { .. } => "set_literal",
        ExprKind::Comprehension { .. } => "comprehension",
        ExprKind::None(_) => "none",
        ExprKind::Some(_) => "some",
        ExprKind::Fn { .. } => "fn",
        ExprKind::Family { .. } => "family",
        _ => "expression",
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use archsig_input::law::ast::Ident;

    fn ident(name: &str) -> Ident {
        Ident {
            name: name.to_owned(),
            span: (0, 0),
            tok: 0,
        }
    }

    fn mk(kind: ExprKind) -> Expr {
        Expr { kind, span: (0, 0) }
    }

    #[test]
    fn translates_if_unary_binary_and_renamed_param_without_shadowing() {
        // if (not (s.flag)) then (-count) else (s.count + count)
        let exprs = vec![
            mk(ExprKind::Dotted(vec![ident("s"), ident("flag")])), // 0
            mk(ExprKind::Unary {
                op: UnOp::Not,
                operand: 0,
            }), // 1
            mk(ExprKind::Dotted(vec![ident("count")])),            // 2
            mk(ExprKind::Unary {
                op: UnOp::Neg,
                operand: 2,
            }), // 3
            mk(ExprKind::Dotted(vec![ident("s"), ident("count")])), // 4
            mk(ExprKind::Binary {
                op: BinOp::Add,
                lhs: 4,
                rhs: 2,
            }), // 5
            mk(ExprKind::If {
                cond: 1,
                then_branch: 3,
                else_branch: 5,
            }), // 6
        ];
        let field_to_var = BTreeMap::from([
            ("flag".to_owned(), "flag".to_owned()),
            ("count".to_owned(), "count".to_owned()),
        ]);
        let extra_param_to_tla = BTreeMap::from([("count".to_owned(), "count_1".to_owned())]);
        let ctx = ExprContext {
            decl_name: "M.add",
            entity_param: "s",
            field_to_var: &field_to_var,
            extra_param_to_tla: &extra_param_to_tla,
            exprs: &exprs,
        };
        let rendered = translate_expr(&ctx, 6).expect("should translate");
        assert_eq!(rendered, "(IF (~(flag)) THEN (-(count_1)) ELSE (count + count_1))");
    }

    #[test]
    fn rejects_set_membership_and_unsupported_ast_nodes() {
        let exprs = vec![
            mk(ExprKind::Int("1".to_owned())),
            mk(ExprKind::Int("2".to_owned())),
            mk(ExprKind::Binary {
                op: BinOp::In,
                lhs: 0,
                rhs: 1,
            }),
            mk(ExprKind::Str("hello".to_owned())),
        ];
        let empty = BTreeMap::new();
        let ctx = ExprContext {
            decl_name: "M.bad",
            entity_param: "s",
            field_to_var: &empty,
            extra_param_to_tla: &empty,
            exprs: &exprs,
        };
        let err_in = translate_expr(&ctx, 2).expect_err("`in` must fail closed");
        assert!(err_in.contains("unsupported operator `in`") || err_in.contains("set_literal"));
        let err_str = translate_expr(&ctx, 3).expect_err("string literal must fail closed");
        assert!(err_str.contains("string_literal"));
    }
}
