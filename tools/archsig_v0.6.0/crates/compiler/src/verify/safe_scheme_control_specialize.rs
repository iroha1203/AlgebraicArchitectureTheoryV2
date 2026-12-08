//! 第24章 問題 24.8：`view` インライン展開・変数置換・有限制御式特化ヘルパ。

use archsig_ir::{
    BinaryOp, IrRat, IrValue, TypedExpr, TypedExprKind, TypedMatchArm, TypedPattern,
    TypedPatternKind, TypedQuantDomain, UnaryOp, UnifiedIr,
};
use archsig_lang::check::schema::ResolvedType;
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn inline_views_with_limit(
    expr: &TypedExpr,
    ir: &UnifiedIr,
    visited: &mut BTreeSet<String>,
) -> TypedExpr {
    match &expr.kind {
        TypedExprKind::ViewCall { view_qname, args } => {
            let new_args: Vec<TypedExpr> = args
                .iter()
                .map(|a| inline_views_with_limit(a, ir, visited))
                .collect();
            if let Some(view) = ir.visibility_cover.views.get(view_qname)
                && view.params.len() == new_args.len()
                && visited.insert(view_qname.clone())
            {
                let subst: BTreeMap<String, TypedExpr> = view
                    .params
                    .iter()
                    .map(|(n, _)| n.clone())
                    .zip(new_args)
                    .collect();
                let expanded = substitute_vars(&view.body, &subst);
                let out = inline_views_with_limit(&expanded, ir, visited);
                visited.remove(view_qname);
                return out;
            }
            TypedExpr {
                kind: TypedExprKind::ViewCall {
                    view_qname: view_qname.clone(),
                    args: new_args,
                },
                ty: expr.ty.clone(),
            }
        }
        _ => map_typed_expr_children(expr, |c| inline_views_with_limit(c, ir, visited)),
    }
}

fn substitute_vars(expr: &TypedExpr, subst: &BTreeMap<String, TypedExpr>) -> TypedExpr {
    match &expr.kind {
        TypedExprKind::Var(name) => subst.get(name).cloned().unwrap_or_else(|| expr.clone()),
        TypedExprKind::Let { name, value, body } => {
            let v = substitute_vars(value, subst);
            let mut inner = subst.clone();
            inner.remove(name);
            TypedExpr {
                kind: TypedExprKind::Let {
                    name: name.clone(),
                    value: Box::new(v),
                    body: Box::new(substitute_vars(body, &inner)),
                },
                ty: expr.ty.clone(),
            }
        }
        TypedExprKind::Match { scrutinee, arms } => {
            let sc = substitute_vars(scrutinee, subst);
            let new_arms = arms
                .iter()
                .map(|arm| {
                    let mut pvars = BTreeSet::new();
                    collect_pattern_vars(&arm.pattern, &mut pvars);
                    let mut inner = subst.clone();
                    for pv in pvars {
                        inner.remove(&pv);
                    }
                    TypedMatchArm {
                        pattern: arm.pattern.clone(),
                        body: substitute_vars(&arm.body, &inner),
                    }
                })
                .collect();
            TypedExpr {
                kind: TypedExprKind::Match {
                    scrutinee: Box::new(sc),
                    arms: new_arms,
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
            let new_iter = substitute_vars(iter, subst);
            let mut inner = subst.clone();
            inner.remove(var);
            TypedExpr {
                kind: TypedExprKind::ListComp {
                    elem: Box::new(substitute_vars(elem, &inner)),
                    var: var.clone(),
                    var_ty: var_ty.clone(),
                    iter: Box::new(new_iter),
                    filter: filter.as_ref().map(|f| Box::new(substitute_vars(f, &inner))),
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
            let new_iter = substitute_vars(iter, subst);
            let mut inner = subst.clone();
            inner.remove(var);
            TypedExpr {
                kind: TypedExprKind::SetComp {
                    elem: Box::new(substitute_vars(elem, &inner)),
                    var: var.clone(),
                    var_ty: var_ty.clone(),
                    iter: Box::new(new_iter),
                    filter: filter.as_ref().map(|f| Box::new(substitute_vars(f, &inner))),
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
                TypedQuantDomain::Collection(c) => {
                    TypedQuantDomain::Collection(Box::new(substitute_vars(c, subst)))
                }
                TypedQuantDomain::Type(t) => TypedQuantDomain::Type(t.clone()),
            };
            let mut inner = subst.clone();
            inner.remove(var);
            TypedExpr {
                kind: TypedExprKind::Quant {
                    kind: *qkind,
                    var: var.clone(),
                    var_ty: var_ty.clone(),
                    domain: new_domain,
                    body: Box::new(substitute_vars(body, &inner)),
                },
                ty: expr.ty.clone(),
            }
        }
        _ => map_typed_expr_children(expr, |c| substitute_vars(c, subst)),
    }
}

fn map_typed_expr_children(
    expr: &TypedExpr,
    mut f: impl FnMut(&TypedExpr) -> TypedExpr,
) -> TypedExpr {
    let kind = match &expr.kind {
        TypedExprKind::Some(e) => TypedExprKind::Some(Box::new(f(e))),
        TypedExprKind::Count(e) => TypedExprKind::Count(Box::new(f(e))),
        TypedExprKind::Sum(e) => TypedExprKind::Sum(Box::new(f(e))),
        TypedExprKind::OwnedAll {
            target_qname,
            owner,
        } => TypedExprKind::OwnedAll {
            target_qname: target_qname.clone(),
            owner: Box::new(f(owner)),
        },
        TypedExprKind::Ctor {
            data_qname,
            ctor_qname,
            ctor_short,
            args,
        } => TypedExprKind::Ctor {
            data_qname: data_qname.clone(),
            ctor_qname: ctor_qname.clone(),
            ctor_short: ctor_short.clone(),
            args: args.iter().map(&mut f).collect(),
        },
        TypedExprKind::Tuple(xs) => TypedExprKind::Tuple(xs.iter().map(&mut f).collect()),
        TypedExprKind::ListLit(xs) => TypedExprKind::ListLit(xs.iter().map(&mut f).collect()),
        TypedExprKind::SetLit(xs) => TypedExprKind::SetLit(xs.iter().map(&mut f).collect()),
        TypedExprKind::FnCall { callee, args } => TypedExprKind::FnCall {
            callee: Box::new(f(callee)),
            args: args.iter().map(&mut f).collect(),
        },
        TypedExprKind::Index { target, index } => TypedExprKind::Index {
            target: Box::new(f(target)),
            index: Box::new(f(index)),
        },
        TypedExprKind::TupleIndex { target, index } => TypedExprKind::TupleIndex {
            target: Box::new(f(target)),
            index: *index,
        },
        TypedExprKind::Unary { op, expr: e } => TypedExprKind::Unary {
            op: *op,
            expr: Box::new(f(e)),
        },
        TypedExprKind::Binary { op, lhs, rhs } => TypedExprKind::Binary {
            op: *op,
            lhs: Box::new(f(lhs)),
            rhs: Box::new(f(rhs)),
        },
        TypedExprKind::Pow { base, exp } => TypedExprKind::Pow {
            base: Box::new(f(base)),
            exp: *exp,
        },
        TypedExprKind::Rem { expr: e, modulus } => TypedExprKind::Rem {
            expr: Box::new(f(e)),
            modulus: modulus.clone(),
        },
        TypedExprKind::FieldAccess {
            target,
            owner_type_qname,
            field,
            primed,
        } => TypedExprKind::FieldAccess {
            target: Box::new(f(target)),
            owner_type_qname: owner_type_qname.clone(),
            field: field.clone(),
            primed: *primed,
        },
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => TypedExprKind::If {
            cond: Box::new(f(cond)),
            then_branch: Box::new(f(then_branch)),
            else_branch: Box::new(f(else_branch)),
        },
        TypedExprKind::Match { scrutinee, arms } => TypedExprKind::Match {
            scrutinee: Box::new(f(scrutinee)),
            arms: arms
                .iter()
                .map(|a| TypedMatchArm {
                    pattern: a.pattern.clone(),
                    body: f(&a.body),
                })
                .collect(),
        },
        TypedExprKind::Let { name, value, body } => TypedExprKind::Let {
            name: name.clone(),
            value: Box::new(f(value)),
            body: Box::new(f(body)),
        },
        TypedExprKind::ListComp {
            elem,
            var,
            var_ty,
            iter,
            filter,
        } => TypedExprKind::ListComp {
            elem: Box::new(f(elem)),
            var: var.clone(),
            var_ty: var_ty.clone(),
            iter: Box::new(f(iter)),
            filter: filter.as_ref().map(|flt| Box::new(f(flt))),
        },
        TypedExprKind::SetComp {
            elem,
            var,
            var_ty,
            iter,
            filter,
        } => TypedExprKind::SetComp {
            elem: Box::new(f(elem)),
            var: var.clone(),
            var_ty: var_ty.clone(),
            iter: Box::new(f(iter)),
            filter: filter.as_ref().map(|flt| Box::new(f(flt))),
        },
        TypedExprKind::Quant {
            kind: qkind,
            var,
            var_ty,
            domain,
            body,
        } => TypedExprKind::Quant {
            kind: *qkind,
            var: var.clone(),
            var_ty: var_ty.clone(),
            domain: match domain {
                TypedQuantDomain::Collection(c) => TypedQuantDomain::Collection(Box::new(f(c))),
                TypedQuantDomain::Type(t) => TypedQuantDomain::Type(t.clone()),
            },
            body: Box::new(f(body)),
        },
        TypedExprKind::ViewCall { view_qname, args } => TypedExprKind::ViewCall {
            view_qname: view_qname.clone(),
            args: args.iter().map(&mut f).collect(),
        },
        TypedExprKind::Unit
        | TypedExprKind::Bool(_)
        | TypedExprKind::String(_)
        | TypedExprKind::Int(_)
        | TypedExprKind::Rat { .. }
        | TypedExprKind::Fp { .. }
        | TypedExprKind::None
        | TypedExprKind::Var(_) => expr.kind.clone(),
    };
    TypedExpr {
        kind,
        ty: expr.ty.clone(),
    }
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
    specialize_inlined(&inlined, entity_param, control_fields, local_vals, ir)
}

fn specialize_inlined(
    expr: &TypedExpr,
    entity_param: &str,
    control_fields: &BTreeMap<String, IrValue>,
    local_vals: &BTreeMap<String, IrValue>,
    ir: &UnifiedIr,
) -> TypedExpr {
    match &expr.kind {
        TypedExprKind::Var(name) => local_vals
            .get(name)
            .map(|v| ir_value_to_typed_expr(v, &expr.ty, ir))
            .unwrap_or_else(|| expr.clone()),
        TypedExprKind::FieldAccess {
            target,
            owner_type_qname,
            field,
            primed,
        } => {
            if !*primed
                && matches!(&target.kind, TypedExprKind::Var(v) if v == entity_param)
                && let Some(val) = control_fields.get(field)
            {
                return ir_value_to_typed_expr(val, &expr.ty, ir);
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
                        let eq = lv == rv;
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
                        let mut inner_locals = local_vals.clone();
                        inner_locals.extend(bindings);
                        return specialize_inlined(
                            &arm.body,
                            entity_param,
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
                            let mut inner_locals = local_vals.clone();
                            for pv in pvars {
                                inner_locals.remove(&pv);
                            }
                            TypedMatchArm {
                                pattern: arm.pattern.clone(),
                                body: specialize_inlined(
                                    &arm.body,
                                    entity_param,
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
            if let Some(iv) = typed_expr_to_ir_value(&sv) {
                let mut inner = local_vals.clone();
                inner.insert(name.clone(), iv);
                return specialize_inlined(body, entity_param, control_fields, &inner, ir);
            }
            let mut inner = local_vals.clone();
            inner.remove(name);
            TypedExpr {
                kind: TypedExprKind::Let {
                    name: name.clone(),
                    value: Box::new(sv),
                    body: Box::new(specialize_inlined(
                        body,
                        entity_param,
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
    match &expr.kind {
        TypedExprKind::Unit => Some(IrValue::Unit),
        TypedExprKind::Bool(b) => Some(IrValue::Bool(*b)),
        TypedExprKind::String(s) => Some(IrValue::Str(s.clone())),
        TypedExprKind::Int(n) => Some(IrValue::Int(n.clone())),
        TypedExprKind::Rat { num, den } => Some(IrValue::Rat(IrRat {
            num: num.clone(),
            den: den.clone(),
        })),
        TypedExprKind::Fp { value, modulus } => Some(IrValue::Fp {
            value: value.clone(),
            modulus: modulus.clone(),
        }),
        TypedExprKind::None => Some(IrValue::None),
        TypedExprKind::Some(inner) => {
            typed_expr_to_ir_value(inner).map(|v| IrValue::Some(Box::new(v)))
        }
        TypedExprKind::Tuple(items) => items
            .iter()
            .map(typed_expr_to_ir_value)
            .collect::<Option<Vec<_>>>()
            .map(IrValue::Tuple),
        TypedExprKind::Ctor {
            ctor_qname, args, ..
        } => args
            .iter()
            .map(typed_expr_to_ir_value)
            .collect::<Option<Vec<_>>>()
            .map(|av| IrValue::Ctor {
                path: ctor_qname.clone(),
                args: av,
            }),
        _ => None,
    }
}

fn ir_value_to_typed_expr(val: &IrValue, ty: &ResolvedType, ir: &UnifiedIr) -> TypedExpr {
    let kind = match val {
        IrValue::Unit => TypedExprKind::Unit,
        IrValue::Bool(b) => TypedExprKind::Bool(*b),
        IrValue::Str(s) => TypedExprKind::String(s.clone()),
        IrValue::Int(n) => TypedExprKind::Int(n.clone()),
        IrValue::Rat(r) => TypedExprKind::Rat {
            num: r.num.clone(),
            den: r.den.clone(),
        },
        IrValue::Fp { value, modulus } => TypedExprKind::Fp {
            value: value.clone(),
            modulus: modulus.clone(),
        },
        IrValue::None => TypedExprKind::None,
        IrValue::Some(inner) => {
            let inner_ty = match ty {
                ResolvedType::Option(it) => it.as_ref().clone(),
                _ => ResolvedType::Unit,
            };
            TypedExprKind::Some(Box::new(ir_value_to_typed_expr(inner, &inner_ty, ir)))
        }
        IrValue::Tuple(items) => {
            let tys: Vec<ResolvedType> = match ty {
                ResolvedType::Tuple(ts) => ts.clone(),
                _ => vec![ResolvedType::Unit; items.len()],
            };
            TypedExprKind::Tuple(
                items
                    .iter()
                    .enumerate()
                    .map(|(i, v)| {
                        ir_value_to_typed_expr(v, tys.get(i).unwrap_or(&ResolvedType::Unit), ir)
                    })
                    .collect(),
            )
        }
        IrValue::Ctor { path, args } => {
            let arg_tys: Vec<ResolvedType> = match ty {
                ResolvedType::Data(dq) => ir
                    .object_model
                    .data_types
                    .get(dq)
                    .and_then(|dt| {
                        dt.ctors
                            .iter()
                            .find(|c| {
                                crate::verify::safe_scheme_control_spec::ctor_paths_match(
                                    &c.qname, path,
                                )
                            })
                            .map(|c| c.args.clone())
                    })
                    .unwrap_or_else(|| vec![ResolvedType::Unit; args.len()]),
                _ => vec![ResolvedType::Unit; args.len()],
            };
            let (data_qname, ctor_short) = path
                .rsplit_once('.')
                .map_or((String::new(), path.clone()), |(d, s)| {
                    (d.to_owned(), s.to_owned())
                });
            TypedExprKind::Ctor {
                data_qname,
                ctor_qname: path.clone(),
                ctor_short,
                args: args
                    .iter()
                    .enumerate()
                    .map(|(i, a)| {
                        ir_value_to_typed_expr(a, arg_tys.get(i).unwrap_or(&ResolvedType::Unit), ir)
                    })
                    .collect(),
            }
        }
        _ => TypedExprKind::Unit,
    };
    TypedExpr {
        kind,
        ty: ty.clone(),
    }
}

fn match_typed_pattern(
    pat: &TypedPattern,
    val: &IrValue,
) -> Option<BTreeMap<String, IrValue>> {
    match (&pat.kind, val) {
        (TypedPatternKind::Wildcard, _) => Some(BTreeMap::new()),
        (TypedPatternKind::Var(name), _) => Some(BTreeMap::from([(name.clone(), val.clone())])),
        (TypedPatternKind::Unit, IrValue::Unit) => Some(BTreeMap::new()),
        (TypedPatternKind::Bool(a), IrValue::Bool(b)) if a == b => Some(BTreeMap::new()),
        (TypedPatternKind::None, IrValue::None) => Some(BTreeMap::new()),
        (TypedPatternKind::Some(inner_p), IrValue::Some(inner_v)) => {
            match_typed_pattern(inner_p, inner_v)
        }
        (TypedPatternKind::Tuple(ps), IrValue::Tuple(vs)) if ps.len() == vs.len() => {
            let mut merged = BTreeMap::new();
            for (p, v) in ps.iter().zip(vs) {
                merged.extend(match_typed_pattern(p, v)?);
            }
            Some(merged)
        }
        (
            TypedPatternKind::Ctor {
                ctor_qname, args: ps, ..
            },
            IrValue::Ctor { path, args: vs },
        ) if (ctor_qname == path
            || ctor_qname.ends_with(&format!(".{path}"))
            || path.ends_with(&format!(".{ctor_qname}")))
            && ps.len() == vs.len() => {
            let mut merged = BTreeMap::new();
            for (p, v) in ps.iter().zip(vs) {
                merged.extend(match_typed_pattern(p, v)?);
            }
            Some(merged)
        }
        _ => None,
    }
}

pub(super) fn collect_pattern_vars(pat: &TypedPattern, out: &mut BTreeSet<String>) {
    match &pat.kind {
        TypedPatternKind::Var(n) => {
            out.insert(n.clone());
        }
        TypedPatternKind::Some(inner) => collect_pattern_vars(inner, out),
        TypedPatternKind::Tuple(ps) | TypedPatternKind::Ctor { args: ps, .. } => {
            for p in ps {
                collect_pattern_vars(p, out);
            }
        }
        _ => {}
    }
}
