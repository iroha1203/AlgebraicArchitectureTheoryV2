//! `TypedExpr` の子ノード写像・capture-avoiding 同時置換・`view` インライン展開。

use crate::model::IrView;
use crate::typed_walk::{
    collect_all_vars, collect_free_vars, collect_pattern_bound_vars, rename_pattern_vars,
};
use archsig_lang::typed::{
    TypedExpr, TypedExprKind, TypedMatchArm, TypedPattern, TypedPatternKind, TypedQuantDomain,
};
use std::collections::{BTreeMap, BTreeSet};

/// `TypedExpr` の直接子ノードを変換関数 `f` で一括写像する共通ヘルパ。
#[must_use]
pub fn map_typed_expr_children(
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

fn fresh_var_name(base: &str, avoid: &BTreeSet<String>, counter: &mut usize) -> String {
    loop {
        let cand = format!("{base}__alpha_{}", *counter);
        *counter += 1;
        if !avoid.contains(&cand) {
            return cand;
        }
    }
}

fn collect_subst_rhs_free_vars(
    subst: &BTreeMap<String, TypedExpr>,
    scope_free_vars: &BTreeSet<String>,
) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for (k, v) in subst {
        if scope_free_vars.contains(k) {
            collect_free_vars(v, &mut out);
        }
    }
    out
}

/// 変数捕捉を防ぐ capture-avoiding 同時置換。
///
/// `Let`・`Match`・`ListComp`・`SetComp`・`Quant` の全束縛構文で、置換先式の自由変数と
/// 衝突する束縛変数を決定論的に α-変換してから本体へ置換を適用する。
#[must_use]
pub fn substitute_typed_expr(expr: &TypedExpr, subst: &BTreeMap<String, TypedExpr>) -> TypedExpr {
    if subst.is_empty() {
        return expr.clone();
    }
    let mut counter = 0usize;
    subst_inner(expr, subst, &mut counter)
}

fn subst_inner(
    expr: &TypedExpr,
    subst: &BTreeMap<String, TypedExpr>,
    counter: &mut usize,
) -> TypedExpr {
    if subst.is_empty() {
        return expr.clone();
    }
    match &expr.kind {
        TypedExprKind::Var(name) => subst.get(name).cloned().unwrap_or_else(|| expr.clone()),
        TypedExprKind::Let { name, value, body } => {
            let new_val = subst_inner(value, subst, counter);
            let mut inner = subst.clone();
            inner.remove(name);
            let mut scope_fv = BTreeSet::new();
            collect_free_vars(body, &mut scope_fv);
            let rhs_fv = collect_subst_rhs_free_vars(&inner, &scope_fv);
            let new_name = if rhs_fv.contains(name) {
                let mut avoid = rhs_fv;
                collect_all_vars(body, &mut avoid);
                avoid.extend(inner.keys().cloned());
                avoid.insert(name.clone());
                let fresh = fresh_var_name(name, &avoid, counter);
                inner.insert(
                    name.clone(),
                    TypedExpr {
                        kind: TypedExprKind::Var(fresh.clone()),
                        ty: value.ty.clone(),
                    },
                );
                fresh
            } else {
                name.clone()
            };
            TypedExpr {
                kind: TypedExprKind::Let {
                    name: new_name,
                    value: Box::new(new_val),
                    body: Box::new(subst_inner(body, &inner, counter)),
                },
                ty: expr.ty.clone(),
            }
        }
        TypedExprKind::Match { scrutinee, arms } => {
            let new_sc = subst_inner(scrutinee, subst, counter);
            let new_arms = arms
                .iter()
                .map(|arm| {
                    let mut pat_vars = BTreeSet::new();
                    collect_pattern_bound_vars(&arm.pattern, &mut pat_vars);
                    let mut inner = subst.clone();
                    for pv in &pat_vars {
                        inner.remove(pv);
                    }
                    let mut scope_fv = BTreeSet::new();
                    collect_free_vars(&arm.body, &mut scope_fv);
                    let rhs_fv = collect_subst_rhs_free_vars(&inner, &scope_fv);
                    let mut renames = BTreeMap::new();
                    let mut avoid = rhs_fv.clone();
                    if pat_vars.iter().any(|pv| rhs_fv.contains(pv)) {
                        collect_all_vars(&arm.body, &mut avoid);
                        avoid.extend(inner.keys().cloned());
                        avoid.extend(pat_vars.iter().cloned());
                        for pv in &pat_vars {
                            if rhs_fv.contains(pv) {
                                let fresh = fresh_var_name(pv, &avoid, counter);
                                avoid.insert(fresh.clone());
                                renames.insert(pv.clone(), fresh.clone());
                                let pv_ty = find_pattern_var_type(&arm.pattern, pv)
                                    .unwrap_or_else(|| arm.pattern.ty.clone());
                                inner.insert(
                                    pv.clone(),
                                    TypedExpr {
                                        kind: TypedExprKind::Var(fresh),
                                        ty: pv_ty,
                                    },
                                );
                            }
                        }
                    }
                    let new_pat = if renames.is_empty() {
                        arm.pattern.clone()
                    } else {
                        rename_pattern_vars(&arm.pattern, &renames)
                    };
                    TypedMatchArm {
                        pattern: new_pat,
                        body: subst_inner(&arm.body, &inner, counter),
                    }
                })
                .collect();
            TypedExpr {
                kind: TypedExprKind::Match {
                    scrutinee: Box::new(new_sc),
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
            let new_iter = subst_inner(iter, subst, counter);
            let (new_var, inner) =
                prepare_single_binder(var, var_ty, elem, filter.as_deref(), subst, counter);
            TypedExpr {
                kind: TypedExprKind::ListComp {
                    elem: Box::new(subst_inner(elem, &inner, counter)),
                    var: new_var,
                    var_ty: var_ty.clone(),
                    iter: Box::new(new_iter),
                    filter: filter
                        .as_ref()
                        .map(|f| Box::new(subst_inner(f, &inner, counter))),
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
            let new_iter = subst_inner(iter, subst, counter);
            let (new_var, inner) =
                prepare_single_binder(var, var_ty, elem, filter.as_deref(), subst, counter);
            TypedExpr {
                kind: TypedExprKind::SetComp {
                    elem: Box::new(subst_inner(elem, &inner, counter)),
                    var: new_var,
                    var_ty: var_ty.clone(),
                    iter: Box::new(new_iter),
                    filter: filter
                        .as_ref()
                        .map(|f| Box::new(subst_inner(f, &inner, counter))),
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
                    TypedQuantDomain::Collection(Box::new(subst_inner(c, subst, counter)))
                }
                TypedQuantDomain::Type(t) => TypedQuantDomain::Type(t.clone()),
            };
            let (new_var, inner) = prepare_single_binder(var, var_ty, body, None, subst, counter);
            TypedExpr {
                kind: TypedExprKind::Quant {
                    kind: *qkind,
                    var: new_var,
                    var_ty: var_ty.clone(),
                    domain: new_domain,
                    body: Box::new(subst_inner(body, &inner, counter)),
                },
                ty: expr.ty.clone(),
            }
        }
        _ => map_typed_expr_children(expr, |c| subst_inner(c, subst, counter)),
    }
}

fn prepare_single_binder(
    var: &str,
    var_ty: &archsig_lang::check::schema::ResolvedType,
    primary_body: &TypedExpr,
    secondary_body: Option<&TypedExpr>,
    subst: &BTreeMap<String, TypedExpr>,
    counter: &mut usize,
) -> (String, BTreeMap<String, TypedExpr>) {
    let mut inner = subst.clone();
    inner.remove(var);
    let mut scope_fv = BTreeSet::new();
    collect_free_vars(primary_body, &mut scope_fv);
    if let Some(sb) = secondary_body {
        collect_free_vars(sb, &mut scope_fv);
    }
    let rhs_fv = collect_subst_rhs_free_vars(&inner, &scope_fv);
    if rhs_fv.contains(var) {
        let mut avoid = rhs_fv;
        collect_all_vars(primary_body, &mut avoid);
        if let Some(sb) = secondary_body {
            collect_all_vars(sb, &mut avoid);
        }
        avoid.extend(inner.keys().cloned());
        avoid.insert(var.to_owned());
        let fresh = fresh_var_name(var, &avoid, counter);
        inner.insert(
            var.to_owned(),
            TypedExpr {
                kind: TypedExprKind::Var(fresh.clone()),
                ty: var_ty.clone(),
            },
        );
        (fresh, inner)
    } else {
        (var.to_owned(), inner)
    }
}

fn find_pattern_var_type(
    pat: &TypedPattern,
    target: &str,
) -> Option<archsig_lang::check::schema::ResolvedType> {
    match &pat.kind {
        TypedPatternKind::Var(n) if n == target => Some(pat.ty.clone()),
        TypedPatternKind::Some(inner) => find_pattern_var_type(inner, target),
        TypedPatternKind::Tuple(ps) | TypedPatternKind::Ctor { args: ps, .. } => {
            ps.iter().find_map(|p| find_pattern_var_type(p, target))
        }
        _ => None,
    }
}

/// `ViewCall` を capture-avoiding 置換で展開する共通ヘルパ（再帰サイクルは `visited` で停止）。
#[must_use]
pub fn inline_views_capture_avoiding(
    expr: &TypedExpr,
    views: &BTreeMap<String, IrView>,
    visited: &mut BTreeSet<String>,
) -> TypedExpr {
    match &expr.kind {
        TypedExprKind::ViewCall { view_qname, args } => {
            let new_args: Vec<TypedExpr> = args
                .iter()
                .map(|a| inline_views_capture_avoiding(a, views, visited))
                .collect();
            if let Some(view) = views.get(view_qname)
                && view.params.len() == new_args.len()
                && visited.insert(view_qname.clone())
            {
                let subst: BTreeMap<String, TypedExpr> = view
                    .params
                    .iter()
                    .map(|(n, _)| n.clone())
                    .zip(new_args)
                    .collect();
                let expanded = substitute_typed_expr(&view.body, &subst);
                let out = inline_views_capture_avoiding(&expanded, views, visited);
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
        _ => map_typed_expr_children(expr, |c| inline_views_capture_avoiding(c, views, visited)),
    }
}
