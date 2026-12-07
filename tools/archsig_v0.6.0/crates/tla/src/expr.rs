//! 統一 Law DSL 型付き式 IR (`TypedExpr`) から TLA+ 式文字列への fail-closed 変換器（`archsig_tla_bridge.md §2.2`）。

use archsig_ir::model::IrView;
use archsig_ir::{BinaryOp, TypedExpr, TypedExprKind, UnaryOp, visit_typed_expr};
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
    expr: &TypedExpr,
    _law_module: &str,
    views: &BTreeMap<String, IrView>,
    out: &mut BTreeSet<String>,
) {
    let mut visiting = BTreeSet::new();
    collect_views_inner(expr, views, out, &mut visiting);
}

fn collect_views_inner(
    expr: &TypedExpr,
    views: &BTreeMap<String, IrView>,
    out: &mut BTreeSet<String>,
    visiting: &mut BTreeSet<String>,
) {
    let mut direct_views = Vec::new();
    visit_typed_expr(expr, &mut |node| {
        if let TypedExprKind::ViewCall { view_qname, .. } = &node.kind {
            direct_views.push(view_qname.clone());
        }
    });
    for vq in direct_views {
        if out.insert(vq.clone())
            && visiting.insert(vq.clone())
        {
            if let Some(v) = views.get(&vq) {
                collect_views_inner(&v.body, views, out, visiting);
            }
            visiting.remove(&vq);
        }
    }
}

/// 最小スカラー（`Z`, `Bool`, 引数なし有限 `data` 列挙, 非再帰 `view`）サブセットのみを TLA+ へ変換し、非対応構文は明示エラーで停止する。
pub fn translate_expr(ctx: &ExprContext<'_>, expr: &TypedExpr) -> Result<String, String> {
    let mut visiting = BTreeSet::new();
    translate_expr_inner(ctx, expr, &mut visiting, 0)
}

fn ensure_type_supported(ctx: &ExprContext<'_>, ty: &ResolvedType) -> Result<(), String> {
    match ty {
        ResolvedType::Z | ResolvedType::Bool => Ok(()),
        ResolvedType::Data(dq)
            if ctx
                .data_types
                .get(dq)
                .and_then(nullary_enum_variants)
                .is_some() =>
        {
            Ok(())
        }
        other => Err(format!(
            "unsupported type `{other:?}` in `{}`: only `Z`, `Bool`, and nullary finite `data` enums are supported in TLA+ export",
            ctx.decl_name
        )),
    }
}

fn translate_expr_inner(
    ctx: &ExprContext<'_>,
    expr: &TypedExpr,
    visiting: &mut BTreeSet<String>,
    depth: usize,
) -> Result<String, String> {
    ensure_type_supported(ctx, &expr.ty)?;
    match &expr.kind {
        TypedExprKind::Bool(true) => Ok("TRUE".to_owned()),
        TypedExprKind::Bool(false) => Ok("FALSE".to_owned()),
        TypedExprKind::Int(n) => Ok(n.to_string()),
        TypedExprKind::Ctor {
            data_qname,
            ctor_short,
            args,
            ..
        } => {
            if !args.is_empty()
                || ctx
                    .data_types
                    .get(data_qname)
                    .and_then(nullary_enum_variants)
                    .is_none()
            {
                return Err(format!(
                    "unsupported constructor `{ctor_short}` in `{}`: only nullary finite `data` enums are supported in TLA+ export",
                    ctx.decl_name
                ));
            }
            Ok(format!("\"{ctor_short}\""))
        }
        TypedExprKind::Unary { op, expr: inner } => {
            let s = translate_expr_inner(ctx, inner, visiting, depth)?;
            match op {
                UnaryOp::Not => Ok(format!("(~({s}))")),
                UnaryOp::Neg => Ok(format!("(-({s}))")),
            }
        }
        TypedExprKind::Binary { op, lhs, rhs } => {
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
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let c = translate_expr_inner(ctx, cond, visiting, depth)?;
            let t = translate_expr_inner(ctx, then_branch, visiting, depth)?;
            let e = translate_expr_inner(ctx, else_branch, visiting, depth)?;
            Ok(format!("(IF {c} THEN {t} ELSE {e})"))
        }
        TypedExprKind::ViewCall { view_qname, args } => {
            translate_view_call(ctx, view_qname, args, visiting, depth)
        }
        TypedExprKind::Var(name) => ctx.extra_param_to_tla.get(name).cloned().ok_or_else(|| {
            format!(
                "unsupported bare identifier `{name}` in `{}`: expected action parameter or `{}.<field>`",
                ctx.decl_name, ctx.entity_param
            )
        }),
        TypedExprKind::FieldAccess {
            target,
            field,
            primed,
            ..
        } => {
            if *primed {
                return Err(format!(
                    "unsupported primed field `{field}'` in `{}`",
                    ctx.decl_name
                ));
            }
            if let TypedExprKind::Var(base) = &target.kind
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

fn translate_view_call(
    ctx: &ExprContext<'_>,
    view_qname: &str,
    args: &[TypedExpr],
    visiting: &mut BTreeSet<String>,
    depth: usize,
) -> Result<String, String> {
    let Some(view) = ctx.views.get(view_qname) else {
        return Err(format!(
            "unsupported function call `{view_qname}` in `{}`: unknown Law `view`",
            ctx.decl_name
        ));
    };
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
                if let TypedExprKind::Var(caller_ent) = &arg.kind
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
    let body = translate_expr_inner(&child_ctx, &view.body, visiting, depth + 1);
    visiting.remove(&view.qname);
    body.map(|s| format!("({s})"))
}

fn expr_kind_label(kind: &TypedExprKind) -> &'static str {
    match kind {
        TypedExprKind::Quant { .. } => "quantifier(forall/exists)",
        TypedExprKind::Match { .. } => "match",
        TypedExprKind::Let { .. } => "let",
        TypedExprKind::FnCall { .. } => "fn_call",
        TypedExprKind::Rem { .. } => "rem",
        TypedExprKind::OwnedAll { .. } => "owned_all",
        TypedExprKind::Tuple(_) => "tuple",
        TypedExprKind::ListLit(_) => "list_literal",
        TypedExprKind::SetLit(_) => "set_literal",
        TypedExprKind::ListComp { .. } => "list_comprehension",
        TypedExprKind::SetComp { .. } => "set_comprehension",
        TypedExprKind::None => "none",
        TypedExprKind::Some(_) => "some",
        TypedExprKind::Ctor { .. } => "ctor",
        TypedExprKind::String(_) => "string_literal",
        TypedExprKind::Unit => "unit_literal",
        TypedExprKind::Rat { .. } => "rational_literal",
        TypedExprKind::Fp { .. } => "fp_literal",
        TypedExprKind::Count(_) => "count",
        TypedExprKind::Sum(_) => "sum",
        TypedExprKind::Index { .. } => "index",
        TypedExprKind::TupleIndex { .. } => "tuple_index",
        TypedExprKind::Pow { .. } => "pow",
        _ => "expression",
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigInt;

    fn mk(kind: TypedExprKind, ty: ResolvedType) -> TypedExpr {
        TypedExpr { kind, ty }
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
        let ent_ty = ResolvedType::Entity("S.Ent".to_owned());
        let expr = mk(
            TypedExprKind::If {
                cond: Box::new(mk(
                    TypedExprKind::Unary {
                        op: UnaryOp::Not,
                        expr: Box::new(mk(
                            TypedExprKind::FieldAccess {
                                target: Box::new(mk(
                                    TypedExprKind::Var("s".to_owned()),
                                    ent_ty.clone(),
                                )),
                                owner_type_qname: "S.Ent".to_owned(),
                                field: "flag".to_owned(),
                                primed: false,
                            },
                            ResolvedType::Bool,
                        )),
                    },
                    ResolvedType::Bool,
                )),
                then_branch: Box::new(mk(
                    TypedExprKind::Unary {
                        op: UnaryOp::Neg,
                        expr: Box::new(mk(
                            TypedExprKind::Var("count".to_owned()),
                            ResolvedType::Z,
                        )),
                    },
                    ResolvedType::Z,
                )),
                else_branch: Box::new(mk(
                    TypedExprKind::Binary {
                        op: BinaryOp::Add,
                        lhs: Box::new(mk(
                            TypedExprKind::FieldAccess {
                                target: Box::new(mk(TypedExprKind::Var("s".to_owned()), ent_ty)),
                                owner_type_qname: "S.Ent".to_owned(),
                                field: "count".to_owned(),
                                primed: false,
                            },
                            ResolvedType::Z,
                        )),
                        rhs: Box::new(mk(
                            TypedExprKind::Var("count".to_owned()),
                            ResolvedType::Z,
                        )),
                    },
                    ResolvedType::Z,
                )),
            },
            ResolvedType::Z,
        );
        let got = translate_expr(&ctx, &expr)?;
        assert_eq!(
            got,
            "(IF (~(flag)) THEN (-(count_1)) ELSE (count + count_1))"
        );

        let bad_in = mk(
            TypedExprKind::Binary {
                op: BinaryOp::In,
                lhs: Box::new(mk(TypedExprKind::Int(BigInt::from(1)), ResolvedType::Z)),
                rhs: Box::new(mk(
                    TypedExprKind::SetLit(vec![mk(
                        TypedExprKind::Int(BigInt::from(1)),
                        ResolvedType::Z,
                    )]),
                    ResolvedType::Set(Box::new(ResolvedType::Z)),
                )),
            },
            ResolvedType::Bool,
        );
        assert!(translate_expr(&ctx, &bad_in).is_err());
        Ok(())
    }
}
