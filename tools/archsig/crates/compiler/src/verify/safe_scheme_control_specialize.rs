//! 第24章 問題 24.8：`view` インライン展開・変数置換・有限制御式特化ヘルパ。

use archsig_ir::typed_walk::{
    collect_pattern_bound_vars, inline_views_capture_avoiding, map_typed_expr_children,
};
use archsig_ir::{
    BinaryOp, IrValue, TypedExpr, TypedExprKind, TypedMatchArm, TypedPattern, TypedQuantDomain,
    UnaryOp, UnifiedIr,
};
use archsig_lang::check::schema::ResolvedType;
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn inline_views_with_limit(
    expr: &TypedExpr,
    ir: &UnifiedIr,
    visited: &mut BTreeSet<String>,
) -> TypedExpr {
    inline_views_capture_avoiding(expr, &ir.visibility_cover.views, visited)
}

/// 制御位置 `control_fields` と有限引数 `local_vals` の下で `TypedExpr` を特化・部分評価する。
pub(super) fn specialize_expr_for_control(
    expr: &TypedExpr,
    entity_param: &str,
    control_fields: &BTreeMap<String, IrValue>,
    local_vals: &BTreeMap<String, IrValue>,
    ir: &UnifiedIr,
) -> TypedExpr {
    let mut visited = BTreeSet::new();
    let inlined = inline_views_with_limit(expr, ir, &mut visited);
    specialize_inlined(&inlined, Some(entity_param), control_fields, local_vals, ir)
}

fn specialize_inlined(
    expr: &TypedExpr,
    entity_param: Option<&str>,
    control_fields: &BTreeMap<String, IrValue>,
    local_vals: &BTreeMap<String, IrValue>,
    ir: &UnifiedIr,
) -> TypedExpr {
    match &expr.kind {
        TypedExprKind::Var(name) => local_vals
            .get(name)
            .and_then(|v| crate::typed_expr_specialize::ir_value_to_typed_expr(ir, v, &expr.ty))
            .unwrap_or_else(|| expr.clone()),
        TypedExprKind::FieldAccess {
            target,
            owner_type_qname,
            field,
            primed,
        } => {
            if !*primed
                && let Some(ep) = entity_param
                && matches!(&target.kind, TypedExprKind::Var(v) if v == ep)
                && let Some(val) = control_fields.get(field)
                && let Some(te) =
                    crate::typed_expr_specialize::ir_value_to_typed_expr(ir, val, &expr.ty)
            {
                return te;
            }
            TypedExpr {
                kind: TypedExprKind::FieldAccess {
                    target: Box::new(specialize_inlined(
                        target,
                        entity_param,
                        control_fields,
                        local_vals,
                        ir,
                    )),
                    owner_type_qname: owner_type_qname.clone(),
                    field: field.clone(),
                    primed: *primed,
                },
                ty: expr.ty.clone(),
            }
        }
        TypedExprKind::TupleIndex { target, index } => {
            let t = specialize_inlined(target, entity_param, control_fields, local_vals, ir);
            if let TypedExprKind::Tuple(ref items) = t.kind
                && let Some(elem) = items.get(*index)
            {
                return elem.clone();
            }
            TypedExpr {
                kind: TypedExprKind::TupleIndex {
                    target: Box::new(t),
                    index: *index,
                },
                ty: expr.ty.clone(),
            }
        }
        TypedExprKind::Unary { op, expr: inner } => {
            let s = specialize_inlined(inner, entity_param, control_fields, local_vals, ir);
            if *op == UnaryOp::Not
                && let TypedExprKind::Bool(b) = s.kind
            {
                return bool_expr(!b);
            }
            TypedExpr {
                kind: TypedExprKind::Unary {
                    op: *op,
                    expr: Box::new(s),
                },
                ty: expr.ty.clone(),
            }
        }
        TypedExprKind::Binary { op, lhs, rhs } => {
            let l = specialize_inlined(lhs, entity_param, control_fields, local_vals, ir);
            let r = specialize_inlined(rhs, entity_param, control_fields, local_vals, ir);
            match op {
                BinaryOp::And => match (&l.kind, &r.kind) {
                    (TypedExprKind::Bool(false), _) | (_, TypedExprKind::Bool(false)) => {
                        return bool_expr(false);
                    }
                    (TypedExprKind::Bool(true), _) => return r,
                    (_, TypedExprKind::Bool(true)) => return l,
                    _ => {}
                },
                BinaryOp::Or => match (&l.kind, &r.kind) {
                    (TypedExprKind::Bool(true), _) | (_, TypedExprKind::Bool(true)) => {
                        return bool_expr(true);
                    }
                    (TypedExprKind::Bool(false), _) => return r,
                    (_, TypedExprKind::Bool(false)) => return l,
                    _ => {}
                },
                BinaryOp::Implies => match (&l.kind, &r.kind) {
                    (TypedExprKind::Bool(false), _) | (_, TypedExprKind::Bool(true)) => {
                        return bool_expr(true);
                    }
                    (TypedExprKind::Bool(true), _) => return r,
                    _ => {}
                },
                BinaryOp::Eq | BinaryOp::NotEq => {
                    if let (Some(lv), Some(rv)) =
                        (typed_expr_to_ir_value(&l), typed_expr_to_ir_value(&r))
                    {
                        let eq = archsig_eval::values_equal(&lv, &rv);
                        return bool_expr(if *op == BinaryOp::Eq { eq } else { !eq });
                    }
                }
                _ => {}
            }
            TypedExpr {
                kind: TypedExprKind::Binary {
                    op: *op,
                    lhs: Box::new(l),
                    rhs: Box::new(r),
                },
                ty: expr.ty.clone(),
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let sc = specialize_inlined(cond, entity_param, control_fields, local_vals, ir);
            match sc.kind {
                TypedExprKind::Bool(true) => {
                    specialize_inlined(then_branch, entity_param, control_fields, local_vals, ir)
                }
                TypedExprKind::Bool(false) => {
                    specialize_inlined(else_branch, entity_param, control_fields, local_vals, ir)
                }
                _ => TypedExpr {
                    kind: TypedExprKind::If {
                        cond: Box::new(sc),
                        then_branch: Box::new(specialize_inlined(
                            then_branch,
                            entity_param,
                            control_fields,
                            local_vals,
                            ir,
                        )),
                        else_branch: Box::new(specialize_inlined(
                            else_branch,
                            entity_param,
                            control_fields,
                            local_vals,
                            ir,
                        )),
                    },
                    ty: expr.ty.clone(),
                },
            }
        }
        TypedExprKind::Match { scrutinee, arms } => {
            let sc = specialize_inlined(scrutinee, entity_param, control_fields, local_vals, ir);
            if let Some(sv) = typed_expr_to_ir_value(&sc) {
                for arm in arms {
                    if let Some(bindings) = match_typed_pattern(&arm.pattern, &sv) {
                        let next_ep = entity_param.filter(|ep| !bindings.contains_key(*ep));
                        let mut inner_locals = local_vals.clone();
                        inner_locals.extend(bindings);
                        return specialize_inlined(
                            &arm.body,
                            next_ep,
                            control_fields,
                            &inner_locals,
                            ir,
                        );
                    }
                }
            }
            TypedExpr {
                kind: TypedExprKind::Match {
                    scrutinee: Box::new(sc),
                    arms: arms
                        .iter()
                        .map(|arm| {
                            let mut pvars = BTreeSet::new();
                            collect_pattern_vars(&arm.pattern, &mut pvars);
                            let next_ep = entity_param.filter(|ep| !pvars.contains(*ep));
                            let mut inner_locals = local_vals.clone();
                            for pv in pvars {
                                inner_locals.remove(&pv);
                            }
                            TypedMatchArm {
                                pattern: arm.pattern.clone(),
                                body: specialize_inlined(
                                    &arm.body,
                                    next_ep,
                                    control_fields,
                                    &inner_locals,
                                    ir,
                                ),
                            }
                        })
                        .collect(),
                },
                ty: expr.ty.clone(),
            }
        }
        TypedExprKind::Let { name, value, body } => {
            let sv = specialize_inlined(value, entity_param, control_fields, local_vals, ir);
            let next_ep = entity_param.filter(|ep| *ep != name);
            if let Some(iv) = typed_expr_to_ir_value(&sv) {
                let mut inner = local_vals.clone();
                inner.insert(name.clone(), iv);
                return specialize_inlined(body, next_ep, control_fields, &inner, ir);
            }
            let mut inner = local_vals.clone();
            inner.remove(name);
            TypedExpr {
                kind: TypedExprKind::Let {
                    name: name.clone(),
                    value: Box::new(sv),
                    body: Box::new(specialize_inlined(
                        body,
                        next_ep,
                        control_fields,
                        &inner,
                        ir,
                    )),
                },
                ty: expr.ty.clone(),
            }
        }
        TypedExprKind::ListComp {
            elem,
            var,
            var_ty,
            iter,
            filter,
        } => {
            let new_iter = specialize_inlined(iter, entity_param, control_fields, local_vals, ir);
            let next_ep = entity_param.filter(|ep| *ep != var);
            let mut inner = local_vals.clone();
            inner.remove(var);
            TypedExpr {
                kind: TypedExprKind::ListComp {
                    elem: Box::new(specialize_inlined(
                        elem,
                        next_ep,
                        control_fields,
                        &inner,
                        ir,
                    )),
                    var: var.clone(),
                    var_ty: var_ty.clone(),
                    iter: Box::new(new_iter),
                    filter: filter.as_ref().map(|f| {
                        Box::new(specialize_inlined(f, next_ep, control_fields, &inner, ir))
                    }),
                },
                ty: expr.ty.clone(),
            }
        }
        TypedExprKind::SetComp {
            elem,
            var,
            var_ty,
            iter,
            filter,
        } => {
            let new_iter = specialize_inlined(iter, entity_param, control_fields, local_vals, ir);
            let next_ep = entity_param.filter(|ep| *ep != var);
            let mut inner = local_vals.clone();
            inner.remove(var);
            TypedExpr {
                kind: TypedExprKind::SetComp {
                    elem: Box::new(specialize_inlined(
                        elem,
                        next_ep,
                        control_fields,
                        &inner,
                        ir,
                    )),
                    var: var.clone(),
                    var_ty: var_ty.clone(),
                    iter: Box::new(new_iter),
                    filter: filter.as_ref().map(|f| {
                        Box::new(specialize_inlined(f, next_ep, control_fields, &inner, ir))
                    }),
                },
                ty: expr.ty.clone(),
            }
        }
        TypedExprKind::Quant {
            kind: qkind,
            var,
            var_ty,
            domain,
            body,
        } => {
            let new_domain = match domain {
                TypedQuantDomain::Collection(c) => TypedQuantDomain::Collection(Box::new(
                    specialize_inlined(c, entity_param, control_fields, local_vals, ir),
                )),
                TypedQuantDomain::Type(t) => TypedQuantDomain::Type(t.clone()),
            };
            let next_ep = entity_param.filter(|ep| *ep != var);
            let mut inner = local_vals.clone();
            inner.remove(var);
            TypedExpr {
                kind: TypedExprKind::Quant {
                    kind: *qkind,
                    var: var.clone(),
                    var_ty: var_ty.clone(),
                    domain: new_domain,
                    body: Box::new(specialize_inlined(
                        body,
                        next_ep,
                        control_fields,
                        &inner,
                        ir,
                    )),
                },
                ty: expr.ty.clone(),
            }
        }
        _ => map_typed_expr_children(expr, |c| {
            specialize_inlined(c, entity_param, control_fields, local_vals, ir)
        }),
    }
}

fn bool_expr(b: bool) -> TypedExpr {
    TypedExpr {
        kind: TypedExprKind::Bool(b),
        ty: ResolvedType::Bool,
    }
}

pub(super) fn typed_expr_to_ir_value(expr: &TypedExpr) -> Option<IrValue> {
    crate::typed_expr_specialize::typed_expr_to_ir_value(expr)
}

fn match_typed_pattern(pat: &TypedPattern, val: &IrValue) -> Option<BTreeMap<String, IrValue>> {
    crate::typed_expr_specialize::match_typed_pattern(pat, val, false)
}

pub(super) fn collect_pattern_vars(pat: &TypedPattern, out: &mut BTreeSet<String>) {
    collect_pattern_bound_vars(pat, out);
}
