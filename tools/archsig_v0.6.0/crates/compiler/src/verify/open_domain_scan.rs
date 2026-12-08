//! 開領域検査用の全称量化子・ファイバー条件走査ヘルパ。

use archsig_ir::{IrInvariant, IrSnapshot, UnifiedIr};
use archsig_lang::ast::expr::{BinaryOp, QuantKind, UnaryOp};
use archsig_lang::check::schema::ResolvedType;
use archsig_lang::typed::{TypedExpr, TypedExprKind, TypedQuantDomain};
use std::collections::BTreeSet;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum OpenQuantKind {
    TypeWide {
        type_qname: String,
        filter: Option<FiberFilterSpec>,
    },
    OwnedCollection {
        target_qname: String,
    },
    Collection {
        elem_type_qname: String,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct FiberFilterSpec {
    pub(crate) field: String,
    pub(crate) target_type_qname: Option<String>,
    pub(crate) required_targets: Vec<String>,
    pub(crate) unresolved_target: bool,
}

pub(crate) fn collect_quantifiers_in_expr(
    ir: &UnifiedIr,
    snap: &IrSnapshot,
    inv: &IrInvariant,
    expr: &TypedExpr,
    positive: bool,
    visited_views: &mut BTreeSet<(String, bool)>,
    out: &mut Vec<OpenQuantKind>,
) {
    match &expr.kind {
        TypedExprKind::Quant {
            kind,
            var,
            var_ty,
            domain,
            body,
        } => {
            let is_universal = matches!(
                (kind, positive),
                (QuantKind::Forall, true) | (QuantKind::Exists, false)
            );
            if is_universal {
                match domain {
                    TypedQuantDomain::Collection(col) => {
                        collect_quantifiers_in_expr(ir, snap, inv, col, true, visited_views, out);
                        if let TypedExprKind::OwnedAll { target_qname, owner } = &col.kind {
                            collect_quantifiers_in_expr(
                                ir,
                                snap,
                                inv,
                                owner,
                                true,
                                visited_views,
                                out,
                            );
                            out.push(OpenQuantKind::OwnedCollection {
                                target_qname: target_qname.clone(),
                            });
                        } else if let Some(type_qname) = entity_or_arrow_qname(var_ty) {
                            out.push(OpenQuantKind::Collection {
                                elem_type_qname: type_qname,
                            });
                        }
                    }
                    TypedQuantDomain::Type(ty) => {
                        if let Some(type_qname) = entity_or_arrow_qname(ty) {
                            let filter = extract_fiber_filter(snap, inv, var, *kind, body);
                            out.push(OpenQuantKind::TypeWide { type_qname, filter });
                        }
                    }
                }
            } else if let TypedQuantDomain::Collection(col) = domain {
                collect_quantifiers_in_expr(ir, snap, inv, col, true, visited_views, out);
            }
            collect_quantifiers_in_expr(ir, snap, inv, body, positive, visited_views, out);
        }
        TypedExprKind::ViewCall { view_qname, args } => {
            for a in args {
                collect_quantifiers_in_expr(ir, snap, inv, a, positive, visited_views, out);
            }
            let view_key = (view_qname.clone(), positive);
            if visited_views.insert(view_key.clone())
                && let Some(view) = ir.visibility_cover.views.get(view_qname)
            {
                collect_quantifiers_in_expr(
                    ir,
                    snap,
                    inv,
                    &view.body,
                    positive,
                    visited_views,
                    out,
                );
                visited_views.remove(&view_key);
            }
        }
        TypedExprKind::Unary {
            op: UnaryOp::Not,
            expr: inner,
        } => {
            collect_quantifiers_in_expr(ir, snap, inv, inner, !positive, visited_views, out);
        }
        TypedExprKind::Binary {
            op: BinaryOp::Implies,
            lhs,
            rhs,
        } => {
            collect_quantifiers_in_expr(ir, snap, inv, lhs, !positive, visited_views, out);
            collect_quantifiers_in_expr(ir, snap, inv, rhs, positive, visited_views, out);
        }
        TypedExprKind::Binary {
            op: BinaryOp::Eq | BinaryOp::NotEq,
            lhs,
            rhs,
        } => {
            let is_eq = matches!(
                expr.kind,
                TypedExprKind::Binary {
                    op: BinaryOp::Eq,
                    ..
                }
            );
            let rhs_bool = if let TypedExprKind::Bool(b) = rhs.kind {
                Some(b)
            } else {
                None
            };
            let lhs_bool = if let TypedExprKind::Bool(b) = lhs.kind {
                Some(b)
            } else {
                None
            };
            if let Some(b) = rhs_bool {
                let eff_pos = if b == is_eq { positive } else { !positive };
                collect_quantifiers_in_expr(ir, snap, inv, lhs, eff_pos, visited_views, out);
            } else if let Some(b) = lhs_bool {
                let eff_pos = if b == is_eq { positive } else { !positive };
                collect_quantifiers_in_expr(ir, snap, inv, rhs, eff_pos, visited_views, out);
            } else if matches!(lhs.ty, ResolvedType::Bool) || matches!(rhs.ty, ResolvedType::Bool) {
                // 非定数 Bool 等式/非等式は肯定・否定の両文脈で内部量化子が効くため両極性で走査する。
                for pol in [true, false] {
                    collect_quantifiers_in_expr(ir, snap, inv, lhs, pol, visited_views, out);
                    collect_quantifiers_in_expr(ir, snap, inv, rhs, pol, visited_views, out);
                }
            } else {
                collect_quantifiers_in_expr(ir, snap, inv, lhs, positive, visited_views, out);
                collect_quantifiers_in_expr(ir, snap, inv, rhs, positive, visited_views, out);
            }
        }
        TypedExprKind::Binary { lhs, rhs, .. } => {
            collect_quantifiers_in_expr(ir, snap, inv, lhs, positive, visited_views, out);
            collect_quantifiers_in_expr(ir, snap, inv, rhs, positive, visited_views, out);
        }
        TypedExprKind::Some(inner)
        | TypedExprKind::Count(inner)
        | TypedExprKind::Sum(inner)
        | TypedExprKind::Rem { expr: inner, .. }
        | TypedExprKind::TupleIndex { target: inner, .. }
        | TypedExprKind::Pow { base: inner, .. }
        | TypedExprKind::Unary { expr: inner, .. }
        | TypedExprKind::FieldAccess { target: inner, .. }
        | TypedExprKind::OwnedAll { owner: inner, .. } => {
            collect_quantifiers_in_expr(ir, snap, inv, inner, positive, visited_views, out);
        }
        TypedExprKind::Tuple(items)
        | TypedExprKind::ListLit(items)
        | TypedExprKind::SetLit(items) => {
            for item in items {
                collect_quantifiers_in_expr(ir, snap, inv, item, positive, visited_views, out);
            }
        }
        TypedExprKind::Ctor { args, .. } => {
            for a in args {
                collect_quantifiers_in_expr(ir, snap, inv, a, positive, visited_views, out);
            }
        }
        TypedExprKind::FnCall { callee, args } => {
            collect_quantifiers_in_expr(ir, snap, inv, callee, positive, visited_views, out);
            for a in args {
                collect_quantifiers_in_expr(ir, snap, inv, a, positive, visited_views, out);
            }
        }
        TypedExprKind::Index { target, index } => {
            collect_quantifiers_in_expr(ir, snap, inv, target, positive, visited_views, out);
            collect_quantifiers_in_expr(ir, snap, inv, index, positive, visited_views, out);
        }
        TypedExprKind::ListComp {
            elem, iter, filter, ..
        }
        | TypedExprKind::SetComp {
            elem, iter, filter, ..
        } => {
            collect_quantifiers_in_expr(ir, snap, inv, iter, positive, visited_views, out);
            collect_quantifiers_in_expr(ir, snap, inv, elem, positive, visited_views, out);
            if let Some(f) = filter {
                collect_quantifiers_in_expr(ir, snap, inv, f, positive, visited_views, out);
            }
        }
        TypedExprKind::Let { value, body, .. } => {
            collect_quantifiers_in_expr(ir, snap, inv, value, positive, visited_views, out);
            collect_quantifiers_in_expr(ir, snap, inv, body, positive, visited_views, out);
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_quantifiers_in_expr(ir, snap, inv, cond, true, visited_views, out);
            collect_quantifiers_in_expr(ir, snap, inv, cond, false, visited_views, out);
            collect_quantifiers_in_expr(ir, snap, inv, then_branch, positive, visited_views, out);
            collect_quantifiers_in_expr(ir, snap, inv, else_branch, positive, visited_views, out);
        }
        TypedExprKind::Match { scrutinee, arms } => {
            collect_quantifiers_in_expr(ir, snap, inv, scrutinee, positive, visited_views, out);
            for arm in arms {
                collect_quantifiers_in_expr(ir, snap, inv, &arm.body, positive, visited_views, out);
            }
        }
        TypedExprKind::Unit
        | TypedExprKind::Bool(_)
        | TypedExprKind::String(_)
        | TypedExprKind::Int(_)
        | TypedExprKind::Rat { .. }
        | TypedExprKind::Fp { .. }
        | TypedExprKind::None
        | TypedExprKind::Var(_) => {}
    }
}

fn entity_or_arrow_qname(ty: &ResolvedType) -> Option<String> {
    match ty {
        ResolvedType::Entity(q)
        | ResolvedType::Arrow(q)
        | ResolvedType::Ref(q)
        | ResolvedType::Owned { target: q, .. } => Some(q.clone()),
        _ => None,
    }
}

fn extract_fiber_filter(
    snap: &IrSnapshot,
    inv: &IrInvariant,
    qvar: &str,
    qkind: QuantKind,
    body: &TypedExpr,
) -> Option<FiberFilterSpec> {
    let mut guards = Vec::new();
    match qkind {
        QuantKind::Forall => collect_positive_forall_guards(body, &mut guards),
        QuantKind::Exists => collect_conjunction_terms(body, &mut guards),
    }
    for g in guards {
        if let Some((field, target_expr)) = match_field_eq_var(qvar, g) {
            return Some(resolve_filter_target(snap, inv, field, target_expr));
        }
    }
    None
}

fn collect_positive_forall_guards<'a>(expr: &'a TypedExpr, out: &mut Vec<&'a TypedExpr>) {
    match &expr.kind {
        TypedExprKind::Binary {
            op: BinaryOp::Implies,
            lhs,
            ..
        } => {
            collect_conjunction_terms(lhs, out);
        }
        TypedExprKind::Binary {
            op: BinaryOp::Or,
            lhs,
            ..
        } => {
            if let TypedExprKind::Unary {
                op: UnaryOp::Not,
                expr: inner,
            } = &lhs.kind
            {
                collect_conjunction_terms(inner, out);
            }
        }
        _ => {}
    }
}

fn collect_conjunction_terms<'a>(expr: &'a TypedExpr, out: &mut Vec<&'a TypedExpr>) {
    if let TypedExprKind::Binary {
        op: BinaryOp::And,
        lhs,
        rhs,
    } = &expr.kind
    {
        collect_conjunction_terms(lhs, out);
        collect_conjunction_terms(rhs, out);
    } else {
        out.push(expr);
    }
}

fn match_field_eq_var<'a>(qvar: &str, expr: &'a TypedExpr) -> Option<(&'a str, &'a TypedExpr)> {
    let TypedExprKind::Binary {
        op: BinaryOp::Eq,
        lhs,
        rhs,
    } = &expr.kind
    else {
        return None;
    };
    if let TypedExprKind::FieldAccess { target, field, .. } = &lhs.kind
        && matches!(&target.kind, TypedExprKind::Var(v) if v == qvar)
    {
        return Some((field.as_str(), rhs));
    }
    if let TypedExprKind::FieldAccess { target, field, .. } = &rhs.kind
        && matches!(&target.kind, TypedExprKind::Var(v) if v == qvar)
    {
        return Some((field.as_str(), lhs));
    }
    None
}

fn resolve_filter_target(
    snap: &IrSnapshot,
    inv: &IrInvariant,
    field: &str,
    target_expr: &TypedExpr,
) -> FiberFilterSpec {
    if let TypedExprKind::Var(name) = &target_expr.kind {
        if let Some((_, param_ty)) = inv.entity_params.iter().find(|(p, _)| p == name)
            && let Some(target_type) = entity_or_arrow_qname(param_ty)
        {
            let subjects = snap
                .subjects_by_type
                .get(&target_type)
                .cloned()
                .unwrap_or_default();
            return FiberFilterSpec {
                field: field.to_owned(),
                target_type_qname: Some(target_type),
                required_targets: subjects,
                unresolved_target: false,
            };
        }
        if let Some(subj) = snap.subjects.get(name) {
            return FiberFilterSpec {
                field: field.to_owned(),
                target_type_qname: Some(subj.type_qname.clone()),
                required_targets: vec![name.clone()],
                unresolved_target: false,
            };
        }
    }
    FiberFilterSpec {
        field: field.to_owned(),
        target_type_qname: entity_or_arrow_qname(&target_expr.ty),
        required_targets: Vec::new(),
        unresolved_target: true,
    }
}
