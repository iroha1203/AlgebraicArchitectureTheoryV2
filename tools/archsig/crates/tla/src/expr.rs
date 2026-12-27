//! 統一 Law DSL 型付き式 IR (`TypedExpr`) から TLA+ 式文字列への fail-closed 変換器（`archsig_tla_bridge.md §2.2`）。

use crate::ident::allocate_tla_ident;
use archsig_ir::model::IrView;
use archsig_ir::{
    BinaryOp, TypedExpr, TypedExprKind, TypedPattern, TypedPatternKind, UnaryOp, visit_typed_expr,
};
use archsig_lang::check::schema::{CheckedData, ResolvedType};
use num_bigint::BigUint;
use std::collections::{BTreeMap, BTreeSet};

const MAX_VIEW_EXPANSION_DEPTH: usize = 32;

/// TLA+ 式変換コンテキスト（単一／複数エンティティ・複数主体対応）。
pub struct ExprContext<'a> {
    pub decl_name: &'a str,
    /// エンティティ仮引数名 -> 選択された主体 ID
    pub entity_param_to_subject: &'a BTreeMap<String, String>,
    /// `(subject_id, short_field)` -> TLA+ 状態変数名
    pub subj_field_to_var: &'a BTreeMap<(String, String), String>,
    /// 操作スカラー仮引数および `let` / `match` 束縛変数 -> TLA+ 式／識別子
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

/// TLA+ 射影でサポートする基底スカラー型（`Z`, `Bool`, 引数なし有限 `data` 列挙）か判定する。
pub fn is_supported_base_scalar(
    ty: &ResolvedType,
    data_types: &BTreeMap<String, CheckedData>,
) -> bool {
    match ty {
        ResolvedType::Z | ResolvedType::Bool => true,
        ResolvedType::Data(dq) => data_types.get(dq).and_then(nullary_enum_variants).is_some(),
        _ => false,
    }
}

/// TLA+ 射影でサポートする値型（基底スカラーおよびその 1 段 `Option<T>`）か判定する。
pub fn is_supported_tla_value_type(
    ty: &ResolvedType,
    data_types: &BTreeMap<String, CheckedData>,
) -> bool {
    if is_supported_base_scalar(ty, data_types) {
        return true;
    }
    matches!(ty, ResolvedType::Option(inner) if is_supported_base_scalar(inner, data_types))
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
        if out.insert(vq.clone()) && visiting.insert(vq.clone()) {
            if let Some(v) = views.get(&vq) {
                collect_views_inner(&v.body, views, out, visiting);
            }
            visiting.remove(&vq);
        }
    }
}

/// TLA+ 対応サブセット（`Z`, `Bool`, 引数なし有限 `data` 列挙, `Option<T>`, `if`, `match`, `let`, `rem`, 非再帰 `view`）
/// のみを TLA+ へ変換し、非対応構文・非対応型は明示エラーで fail-closed 停止する。
pub fn translate_expr(ctx: &ExprContext<'_>, expr: &TypedExpr) -> Result<String, String> {
    let mut used_idents: BTreeSet<String> = ctx
        .subj_field_to_var
        .values()
        .cloned()
        .chain(ctx.extra_param_to_tla.values().cloned())
        .collect();
    translate_expr_with_idents(ctx, expr, &mut used_idents)
}

/// 既存の予約済みトップレベル／アクション識別子集合を共有して TLA+ 式へ変換する。
pub fn translate_expr_with_idents(
    ctx: &ExprContext<'_>,
    expr: &TypedExpr,
    used_idents: &mut BTreeSet<String>,
) -> Result<String, String> {
    let mut visiting = BTreeSet::new();
    translate_expr_inner(ctx, expr, &mut visiting, used_idents, 0)
}

fn ensure_type_supported(ctx: &ExprContext<'_>, ty: &ResolvedType) -> Result<(), String> {
    if is_supported_tla_value_type(ty, ctx.data_types) {
        Ok(())
    } else {
        Err(format!(
            "unsupported type `{ty:?}` in `{}`: TLA+ export supports `Z`, `Bool`, nullary finite `data` enums, and `Option<T>` over those types only",
            ctx.decl_name
        ))
    }
}

fn translate_expr_inner(
    ctx: &ExprContext<'_>,
    expr: &TypedExpr,
    visiting: &mut BTreeSet<String>,
    used_idents: &mut BTreeSet<String>,
    depth: usize,
) -> Result<String, String> {
    ensure_type_supported(ctx, &expr.ty)?;
    match &expr.kind {
        TypedExprKind::Bool(true) => Ok("TRUE".to_owned()),
        TypedExprKind::Bool(false) => Ok("FALSE".to_owned()),
        TypedExprKind::Int(n) => Ok(n.to_string()),
        TypedExprKind::None => Ok("[tag |-> \"None\"]".to_owned()),
        TypedExprKind::Some(inner) => {
            let s = translate_expr_inner(ctx, inner, visiting, used_idents, depth)?;
            Ok(format!("[tag |-> \"Some\", val |-> ({s})]"))
        }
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
            let s = translate_expr_inner(ctx, inner, visiting, used_idents, depth)?;
            match op {
                UnaryOp::Not => Ok(format!("(~({s}))")),
                UnaryOp::Neg => Ok(format!("(-({s}))")),
            }
        }
        TypedExprKind::Rem {
            expr: inner,
            modulus,
        } => {
            if modulus == &BigUint::from(0u32) {
                return Err(format!(
                    "unsupported zero modulus in `rem` within `{}`",
                    ctx.decl_name
                ));
            }
            if inner.ty != ResolvedType::Z {
                return Err(format!(
                    "unsupported `rem` operand type `{:?}` in `{}`: expected `Z`",
                    inner.ty, ctx.decl_name
                ));
            }
            let s = translate_expr_inner(ctx, inner, visiting, used_idents, depth)?;
            Ok(format!("(({s}) % {modulus})"))
        }
        TypedExprKind::Binary { op, lhs, rhs } => {
            if matches!(op, BinaryOp::Eq | BinaryOp::NotEq)
                && matches!(lhs.ty, ResolvedType::Entity(_))
                && matches!(rhs.ty, ResolvedType::Entity(_))
                && let (TypedExprKind::Var(lp), TypedExprKind::Var(rp)) = (&lhs.kind, &rhs.kind)
                && let (Some(ls), Some(rs)) = (
                    ctx.entity_param_to_subject.get(lp),
                    ctx.entity_param_to_subject.get(rp),
                )
            {
                let same = ls == rs;
                let holds = if *op == BinaryOp::Eq { same } else { !same };
                return Ok(if holds { "TRUE" } else { "FALSE" }.to_owned());
            }
            let l = translate_expr_inner(ctx, lhs, visiting, used_idents, depth)?;
            let r = translate_expr_inner(ctx, rhs, visiting, used_idents, depth)?;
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
            let c = translate_expr_inner(ctx, cond, visiting, used_idents, depth)?;
            let t = translate_expr_inner(ctx, then_branch, visiting, used_idents, depth)?;
            let e = translate_expr_inner(ctx, else_branch, visiting, used_idents, depth)?;
            Ok(format!("(IF {c} THEN {t} ELSE {e})"))
        }
        TypedExprKind::Let { name, value, body } => {
            ensure_type_supported(ctx, &value.ty)?;
            let val_tla = translate_expr_inner(ctx, value, visiting, used_idents, depth)?;
            let tla_local = allocate_tla_ident(name, "l_", used_idents);
            let mut next_extra = ctx.extra_param_to_tla.clone();
            next_extra.insert(name.clone(), tla_local.clone());
            let mut next_ents = ctx.entity_param_to_subject.clone();
            next_ents.remove(name);
            let child_ctx = ExprContext {
                decl_name: ctx.decl_name,
                entity_param_to_subject: &next_ents,
                subj_field_to_var: ctx.subj_field_to_var,
                extra_param_to_tla: &next_extra,
                law_module: ctx.law_module,
                views: ctx.views,
                data_types: ctx.data_types,
            };
            let body_tla = translate_expr_inner(&child_ctx, body, visiting, used_idents, depth)?;
            Ok(format!("(LET {tla_local} == ({val_tla}) IN ({body_tla}))"))
        }
        TypedExprKind::Match { scrutinee, arms } => {
            translate_match(ctx, scrutinee, arms, visiting, used_idents, depth)
        }
        TypedExprKind::ViewCall { view_qname, args } => {
            translate_view_call(ctx, view_qname, args, visiting, used_idents, depth)
        }
        TypedExprKind::Var(name) => ctx.extra_param_to_tla.get(name).cloned().ok_or_else(|| {
            format!(
                "unsupported bare identifier `{name}` in `{}`: expected scalar parameter, local binding, or `<entity>.<field>`",
                ctx.decl_name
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
                && let Some(subj_id) = ctx.entity_param_to_subject.get(base)
            {
                return ctx
                    .subj_field_to_var
                    .get(&(subj_id.clone(), field.clone()))
                    .cloned()
                    .ok_or_else(|| {
                        format!(
                            "field `{field}` on subject `{subj_id}` referenced in `{}` is not a supported Z/Bool/enum/Option field",
                            ctx.decl_name
                        )
                    });
            }
            Err(format!(
                "unsupported nested field access `.{field}` in `{}`: only `<entity_param>.<field>` is supported",
                ctx.decl_name
            ))
        }
        other => Err(format!(
            "unsupported expression `{}` in `{}`: TLA+ export fails closed without approximation",
            expr_kind_label(other),
            ctx.decl_name
        )),
    }
}

fn translate_match(
    ctx: &ExprContext<'_>,
    scrutinee: &TypedExpr,
    arms: &[archsig_ir::TypedMatchArm],
    visiting: &mut BTreeSet<String>,
    used_idents: &mut BTreeSet<String>,
    depth: usize,
) -> Result<String, String> {
    if arms.is_empty() {
        return Err(format!("empty `match` expression in `{}`", ctx.decl_name));
    }
    ensure_type_supported(ctx, &scrutinee.ty)?;
    let scrut_tla = translate_expr_inner(ctx, scrutinee, visiting, used_idents, depth)?;
    let scrut_ident = allocate_tla_ident("match", "m_", used_idents);

    let mut prior_guards: Vec<String> = Vec::new();
    let mut case_arms: Vec<String> = Vec::new();
    let mut single_unconditional_body: Option<String> = None;

    for arm in arms {
        let (guard_opt, binds) = translate_pattern(ctx, &arm.pattern, &scrut_ident)?;
        let mut next_extra = ctx.extra_param_to_tla.clone();
        let mut next_ents = ctx.entity_param_to_subject.clone();
        let mut let_defs = Vec::new();
        for (vname, rhs_expr) in &binds {
            let tla_v = allocate_tla_ident(vname, "l_", used_idents);
            let_defs.push(format!("{tla_v} == ({rhs_expr})"));
            next_extra.insert(vname.clone(), tla_v);
            next_ents.remove(vname);
        }
        let arm_ctx = ExprContext {
            decl_name: ctx.decl_name,
            entity_param_to_subject: &next_ents,
            subj_field_to_var: ctx.subj_field_to_var,
            extra_param_to_tla: &next_extra,
            law_module: ctx.law_module,
            views: ctx.views,
            data_types: ctx.data_types,
        };
        let raw_body = translate_expr_inner(&arm_ctx, &arm.body, visiting, used_idents, depth)?;
        let arm_body = if let_defs.is_empty() {
            raw_body
        } else {
            format!("(LET {} IN ({raw_body}))", let_defs.join(" "))
        };

        match guard_opt {
            Some(g) => {
                // TLA+ CASE は複数ガード成立時に非決定的となるため、先行アームの否定を合接して
                // 統一 DSL の先頭優先マッチ意味論を厳密保存する。
                let eff_guard = if prior_guards.is_empty() {
                    g.clone()
                } else {
                    format!("(({g}) /\\ (~({})))", prior_guards.join(" \\/ "))
                };
                prior_guards.push(g);
                case_arms.push(format!("{eff_guard} -> ({arm_body})"));
            }
            None => {
                if case_arms.is_empty() {
                    single_unconditional_body = Some(arm_body);
                } else {
                    case_arms.push(format!("OTHER -> ({arm_body})"));
                }
                break;
            }
        }
    }

    if let Some(body) = single_unconditional_body {
        return Ok(format!("(LET {scrut_ident} == ({scrut_tla}) IN ({body}))"));
    }
    Ok(format!(
        "(LET {scrut_ident} == ({scrut_tla}) IN (CASE {}))",
        case_arms.join(" [] ")
    ))
}

type PatternMatchResult = (Option<String>, Vec<(String, String)>);

fn translate_pattern(
    ctx: &ExprContext<'_>,
    pat: &TypedPattern,
    target_tla: &str,
) -> Result<PatternMatchResult, String> {
    ensure_type_supported(ctx, &pat.ty)?;
    match &pat.kind {
        TypedPatternKind::Wildcard => Ok((None, Vec::new())),
        TypedPatternKind::Var(v) => Ok((None, vec![(v.clone(), target_tla.to_owned())])),
        TypedPatternKind::Bool(true) => Ok((Some(format!("({target_tla} = TRUE)")), Vec::new())),
        TypedPatternKind::Bool(false) => Ok((Some(format!("({target_tla} = FALSE)")), Vec::new())),
        TypedPatternKind::Int(n) => Ok((Some(format!("({target_tla} = {n})")), Vec::new())),
        TypedPatternKind::Ctor {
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
                    "unsupported constructor pattern `{ctor_short}` in `{}`: only nullary finite `data` enums are supported",
                    ctx.decl_name
                ));
            }
            Ok((
                Some(format!("({target_tla} = \"{ctor_short}\")")),
                Vec::new(),
            ))
        }
        TypedPatternKind::None => Ok((Some(format!("({target_tla}.tag = \"None\")")), Vec::new())),
        TypedPatternKind::Some(inner) => {
            let val_target = format!("{target_tla}.val");
            let (inner_guard, binds) = translate_pattern(ctx, inner, &val_target)?;
            let guard = match inner_guard {
                None => format!("({target_tla}.tag = \"Some\")"),
                Some(ig) => format!("(({target_tla}.tag = \"Some\") /\\ ({ig}))"),
            };
            Ok((Some(guard), binds))
        }
        other => Err(format!(
            "unsupported match pattern `{other:?}` in `{}`: TLA+ export fails closed",
            ctx.decl_name
        )),
    }
}

fn translate_view_call(
    ctx: &ExprContext<'_>,
    view_qname: &str,
    args: &[TypedExpr],
    visiting: &mut BTreeSet<String>,
    used_idents: &mut BTreeSet<String>,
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

    let mut child_ents = BTreeMap::new();
    let mut child_extra = BTreeMap::new();
    for ((pname, pty), arg) in view.params.iter().zip(args.iter()) {
        match pty {
            ResolvedType::Entity(_) => {
                if let TypedExprKind::Var(caller_ent) = &arg.kind
                    && let Some(subj_id) = ctx.entity_param_to_subject.get(caller_ent)
                {
                    child_ents.insert(pname.clone(), subj_id.clone());
                } else {
                    return Err(format!(
                        "unsupported entity argument `{pname}` to view `{}` in `{}`",
                        view.qname, ctx.decl_name
                    ));
                }
            }
            other if is_supported_tla_value_type(other, ctx.data_types) => {
                let arg_tla = translate_expr_inner(ctx, arg, visiting, used_idents, depth + 1)?;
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
        entity_param_to_subject: &child_ents,
        subj_field_to_var: ctx.subj_field_to_var,
        extra_param_to_tla: &child_extra,
        law_module: &view.module,
        views: ctx.views,
        data_types: ctx.data_types,
    };
    let body = translate_expr_inner(&child_ctx, &view.body, visiting, used_idents, depth + 1);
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
    use archsig_ir::TypedMatchArm;
    use num_bigint::BigInt;

    fn mk(kind: TypedExprKind, ty: ResolvedType) -> TypedExpr {
        TypedExpr { kind, ty }
    }

    #[test]
    fn translates_scalar_subset_and_rejects_in_or_quantifier() -> Result<(), String> {
        let ent_map = BTreeMap::from([("s".to_owned(), "s1".to_owned())]);
        let subj_field_to_var = BTreeMap::from([
            (("s1".to_owned(), "flag".to_owned()), "flag".to_owned()),
            (("s1".to_owned(), "count".to_owned()), "count".to_owned()),
        ]);
        let extra = BTreeMap::from([("count".to_owned(), "count_1".to_owned())]);
        let empty_views = BTreeMap::new();
        let empty_data = BTreeMap::new();
        let ctx = ExprContext {
            decl_name: "M.step",
            entity_param_to_subject: &ent_map,
            subj_field_to_var: &subj_field_to_var,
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
                        expr: Box::new(mk(TypedExprKind::Var("count".to_owned()), ResolvedType::Z)),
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
                        rhs: Box::new(mk(TypedExprKind::Var("count".to_owned()), ResolvedType::Z)),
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

        // F1: let, rem, Option<Z>, match -> CASE
        let rem_expr = mk(
            TypedExprKind::Rem {
                expr: Box::new(mk(TypedExprKind::Var("count".to_owned()), ResolvedType::Z)),
                modulus: BigUint::from(4u32),
            },
            ResolvedType::Z,
        );
        assert_eq!(translate_expr(&ctx, &rem_expr)?, "((count_1) % 4)");

        let let_expr = mk(
            TypedExprKind::Let {
                name: "tmp".to_owned(),
                value: Box::new(mk(TypedExprKind::Int(BigInt::from(3)), ResolvedType::Z)),
                body: Box::new(mk(
                    TypedExprKind::Binary {
                        op: BinaryOp::Add,
                        lhs: Box::new(mk(TypedExprKind::Var("tmp".to_owned()), ResolvedType::Z)),
                        rhs: Box::new(mk(TypedExprKind::Int(BigInt::from(1)), ResolvedType::Z)),
                    },
                    ResolvedType::Z,
                )),
            },
            ResolvedType::Z,
        );
        let let_tla = translate_expr(&ctx, &let_expr)?;
        assert!(
            let_tla.contains("LET tmp == (3) IN ((tmp + 1))"),
            "{let_tla}"
        );

        let opt_z = ResolvedType::Option(Box::new(ResolvedType::Z));
        let match_expr = mk(
            TypedExprKind::Match {
                scrutinee: Box::new(mk(
                    TypedExprKind::Some(Box::new(mk(
                        TypedExprKind::Int(BigInt::from(7)),
                        ResolvedType::Z,
                    ))),
                    opt_z.clone(),
                )),
                arms: vec![
                    TypedMatchArm {
                        pattern: TypedPattern {
                            kind: TypedPatternKind::None,
                            ty: opt_z.clone(),
                        },
                        body: mk(TypedExprKind::Int(BigInt::from(0)), ResolvedType::Z),
                    },
                    TypedMatchArm {
                        pattern: TypedPattern {
                            kind: TypedPatternKind::Some(Box::new(TypedPattern {
                                kind: TypedPatternKind::Var("v".to_owned()),
                                ty: ResolvedType::Z,
                            })),
                            ty: opt_z,
                        },
                        body: mk(TypedExprKind::Var("v".to_owned()), ResolvedType::Z),
                    },
                ],
            },
            ResolvedType::Z,
        );
        let match_tla = translate_expr(&ctx, &match_expr)?;
        assert!(match_tla.contains("CASE "), "{match_tla}");
        assert!(
            match_tla.contains("[tag |-> \"Some\", val |-> (7)]"),
            "{match_tla}"
        );
        assert!(match_tla.contains(".tag = \"None\""), "{match_tla}");
        assert!(match_tla.contains(".tag = \"Some\""), "{match_tla}");
        Ok(())
    }
}
