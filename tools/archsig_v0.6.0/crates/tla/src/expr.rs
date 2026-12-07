//! 統一 Law DSL 式 AST から TLA+ 式文字列への fail-closed 変換器（`archsig_tla_bridge.md §2.2`）。

use archsig_ir::model::IrView;
use archsig_lang::ast::expr::{BinaryOp, Expr, ExprKind, UnaryOp};
use archsig_lang::ast::types::{PrimitiveType, TypeExpr, TypeExprKind};
use archsig_lang::check::schema::{CheckedData, ResolvedType};
use std::collections::{BTreeMap, BTreeSet};

const MAX_VIEW_EXPANSION_DEPTH: usize = 32;

/// TLA+ 式変換コンテキスト。
pub struct ExprContext<'a> {
    pub decl_name: &'a str,
    pub entity_param: &'a str,
    pub field_to_var: &'a BTreeMap<String, String>,
    pub extra_param_to_tla: &'a BTreeMap<String, String>,
    pub law_module: &'a str,
    pub views: &'a BTreeMap<String, IrView>,
    pub data_types: &'a BTreeMap<String, CheckedData>,
}

/// 引数なし有限 `data` 列挙型か判定し、全コンストラクタ短名一覧を返す。
pub fn nullary_enum_variants(data: &CheckedData) -> Option<Vec<String>> {
    if data.ctors.is_empty() || data.ctors.iter().any(|c| !c.args.is_empty()) {
        return None;
    }
    Some(data.ctors.iter().map(|c| c.name.clone()).collect())
}

/// 参照される非再帰 `view` 宣言修飾名を再帰的に収集する。
pub fn collect_called_view_qnames(
    expr: &Expr,
    law_module: &str,
    views: &BTreeMap<String, IrView>,
    out: &mut BTreeSet<String>,
) {
    let mut visiting = BTreeSet::new();
    collect_views_inner(expr, law_module, views, out, &mut visiting);
}

fn collect_views_inner(
    expr: &Expr,
    law_module: &str,
    views: &BTreeMap<String, IrView>,
    out: &mut BTreeSet<String>,
    visiting: &mut BTreeSet<String>,
) {
    match &expr.kind {
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Annotated { expr: inner, .. } => {
            collect_views_inner(inner, law_module, views, out, visiting);
        }
        ExprKind::Binary { lhs, rhs, .. } => {
            collect_views_inner(lhs, law_module, views, out, visiting);
            collect_views_inner(rhs, law_module, views, out, visiting);
        }
        ExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_views_inner(cond, law_module, views, out, visiting);
            collect_views_inner(then_branch, law_module, views, out, visiting);
            collect_views_inner(else_branch, law_module, views, out, visiting);
        }
        ExprKind::FieldAccess { target, .. } => {
            collect_views_inner(target, law_module, views, out, visiting);
        }
        ExprKind::Call { callee, args } => {
            for a in args {
                collect_views_inner(a, law_module, views, out, visiting);
            }
            if let Some(vq) = resolve_view_qname(&callee.kind, law_module, views)
                && out.insert(vq.clone())
                && visiting.insert(vq.clone())
            {
                if let Some(v) = views.get(&vq) {
                    collect_views_inner(&v.raw_ast.body, &v.module, views, out, visiting);
                }
                visiting.remove(&vq);
            }
        }
        _ => {}
    }
}

/// 最小スカラー（`Z`, `Bool`, 引数なし有限 `data` 列挙, 型注釈, 非再帰 `view`）サブセットのみを TLA+ へ変換し、非対応構文は明示エラーで停止する。
pub fn translate_expr(ctx: &ExprContext<'_>, expr: &Expr) -> Result<String, String> {
    let mut visiting = BTreeSet::new();
    translate_expr_inner(ctx, expr, &mut visiting, 0)
}

fn translate_expr_inner(
    ctx: &ExprContext<'_>,
    expr: &Expr,
    visiting: &mut BTreeSet<String>,
    depth: usize,
) -> Result<String, String> {
    match &expr.kind {
        ExprKind::Bool(true) => Ok("TRUE".to_owned()),
        ExprKind::Bool(false) => Ok("FALSE".to_owned()),
        ExprKind::Int(n) => Ok(n.to_string()),
        ExprKind::Annotated { expr: inner, ty } => {
            ensure_annotated_type_supported(ctx, ty)?;
            translate_expr_inner(ctx, inner, visiting, depth)
        }
        ExprKind::Ctor(tr) => resolve_nullary_ctor_tla(ctx, &tr.segments),
        ExprKind::Unary { op, expr: inner } => {
            let s = translate_expr_inner(ctx, inner, visiting, depth)?;
            match op {
                UnaryOp::Not => Ok(format!("(~({s}))")),
                UnaryOp::Neg => Ok(format!("(-({s}))")),
            }
        }
        ExprKind::Binary { op, lhs, rhs } => {
            let l = translate_expr_inner(ctx, lhs, visiting, depth)?;
            let r = translate_expr_inner(ctx, rhs, visiting, depth)?;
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
            let c = translate_expr_inner(ctx, cond, visiting, depth)?;
            let t = translate_expr_inner(ctx, then_branch, visiting, depth)?;
            let e = translate_expr_inner(ctx, else_branch, visiting, depth)?;
            Ok(format!("(IF {c} THEN {t} ELSE {e})"))
        }
        ExprKind::Call { callee, args } => {
            translate_view_call(ctx, callee, args, visiting, depth)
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
                        "field `{field}` referenced in `{}` is not a supported Z/Bool/enum field",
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

fn ensure_annotated_type_supported(ctx: &ExprContext<'_>, ty: &TypeExpr) -> Result<(), String> {
    match &ty.kind {
        TypeExprKind::Primitive(PrimitiveType::Z | PrimitiveType::Bool) => Ok(()),
        TypeExprKind::Named(tr) => {
            let mut valid_matches = 0usize;
            for data in ctx.data_types.values() {
                let matched = match tr.segments.as_slice() {
                    [d] => data.short_name == *d,
                    [s, d] => data.schema == *s && data.short_name == *d,
                    _ => false,
                };
                if matched && nullary_enum_variants(data).is_some() {
                    valid_matches += 1;
                }
            }
            if valid_matches == 1 {
                Ok(())
            } else {
                Err(format!(
                    "unsupported type annotation `{}` in `{}`: only `Z`, `Bool`, and nullary finite `data` enums are supported in TLA+ export",
                    tr.joined(),
                    ctx.decl_name
                ))
            }
        }
        _ => Err(format!(
            "unsupported type annotation in `{}`: only `Z`, `Bool`, and nullary finite `data` enums are supported in TLA+ export",
            ctx.decl_name
        )),
    }
}

fn resolve_nullary_ctor_tla(ctx: &ExprContext<'_>, segs: &[String]) -> Result<String, String> {
    let mut matches: Vec<String> = Vec::new();
    for data in ctx.data_types.values() {
        for ctor in &data.ctors {
            let matched = match segs {
                [c] => ctor.name == *c,
                [d, c] => data.short_name == *d && ctor.name == *c,
                [s, d, c] => data.schema == *s && data.short_name == *d && ctor.name == *c,
                _ => false,
            };
            if matched {
                if !ctor.args.is_empty() || data.ctors.iter().any(|cc| !cc.args.is_empty()) {
                    return Err(format!(
                        "unsupported constructor `{}` in `{}`: only nullary finite `data` enums are supported in TLA+ export",
                        segs.join("."),
                        ctx.decl_name
                    ));
                }
                matches.push(ctor.name.clone());
            }
        }
    }
    if matches.len() == 1 {
        Ok(format!("\"{}\"", matches[0]))
    } else {
        Err(format!(
            "unsupported or ambiguous constructor `{}` in `{}`",
            segs.join("."),
            ctx.decl_name
        ))
    }
}

fn resolve_view_qname(
    callee_kind: &ExprKind,
    law_module: &str,
    views: &BTreeMap<String, IrView>,
) -> Option<String> {
    let candidate = match callee_kind {
        ExprKind::Var(name) => format!("{law_module}.{name}"),
        ExprKind::QualDecl(d) => d.joined(),
        _ => return None,
    };
    views.contains_key(&candidate).then_some(candidate)
}

fn translate_view_call(
    ctx: &ExprContext<'_>,
    callee: &Expr,
    args: &[Expr],
    visiting: &mut BTreeSet<String>,
    depth: usize,
) -> Result<String, String> {
    let Some(view_qname) = resolve_view_qname(&callee.kind, ctx.law_module, ctx.views) else {
        return Err(format!(
            "unsupported function call in `{}`: only non-recursive Law `view` calls are supported",
            ctx.decl_name
        ));
    };
    let view = &ctx.views[&view_qname];
    if depth >= MAX_VIEW_EXPANSION_DEPTH {
        return Err(format!(
            "unsupported recursive `view` call `{}` in `{}`",
            view.qname, ctx.decl_name
        ));
    }
    if args.len() != view.params.len() {
        return Err(format!(
            "view `{}` arity mismatch in `{}`",
            view.qname, ctx.decl_name
        ));
    }

    let mut child_entity_param: Option<&str> = None;
    let mut child_extra = BTreeMap::new();
    for ((pname, pty), arg) in view.params.iter().zip(args.iter()) {
        match pty {
            ResolvedType::Entity(_) => {
                if let ExprKind::Var(caller_ent) = &arg.kind
                    && caller_ent == ctx.entity_param
                    && child_entity_param.is_none()
                {
                    child_entity_param = Some(pname.as_str());
                } else {
                    return Err(format!(
                        "unsupported entity argument `{pname}` to view `{}` in `{}`",
                        view.qname, ctx.decl_name
                    ));
                }
            }
            ResolvedType::Z | ResolvedType::Bool => {
                let arg_tla = translate_expr_inner(ctx, arg, visiting, depth + 1)?;
                child_extra.insert(pname.clone(), format!("({arg_tla})"));
            }
            ResolvedType::Data(dq)
                if ctx
                    .data_types
                    .get(dq)
                    .and_then(nullary_enum_variants)
                    .is_some() =>
            {
                let arg_tla = translate_expr_inner(ctx, arg, visiting, depth + 1)?;
                child_extra.insert(pname.clone(), format!("({arg_tla})"));
            }
            other => {
                return Err(format!(
                    "unsupported parameter `{pname}` type `{other:?}` on view `{}` in `{}`",
                    view.qname, ctx.decl_name
                ));
            }
        }
    }

    if !visiting.insert(view.qname.clone()) {
        return Err(format!(
            "unsupported recursive `view` call `{}` in `{}`",
            view.qname, ctx.decl_name
        ));
    }
    let child_ctx = ExprContext {
        decl_name: &view.qname,
        entity_param: child_entity_param.unwrap_or(ctx.entity_param),
        field_to_var: ctx.field_to_var,
        extra_param_to_tla: &child_extra,
        law_module: &view.module,
        views: ctx.views,
        data_types: ctx.data_types,
    };
    let body = translate_expr_inner(&child_ctx, &view.raw_ast.body, visiting, depth + 1);
    visiting.remove(&view.qname);
    body.map(|s| format!("({s})"))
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
        let empty_views = BTreeMap::new();
        let empty_data = BTreeMap::new();
        let ctx = ExprContext {
            decl_name: "M.step",
            entity_param: "s",
            field_to_var: &field_to_var,
            extra_param_to_tla: &extra,
            law_module: "M",
            views: &empty_views,
            data_types: &empty_data,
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
