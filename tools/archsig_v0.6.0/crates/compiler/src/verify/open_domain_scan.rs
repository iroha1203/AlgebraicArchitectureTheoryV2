//! 開領域検査用の全称量化子・ファイバー条件走査ヘルパ。

use archsig_ir::typed_walk::{
    ExprPolarity, PolarityMode, collect_free_var_polarities_memo, for_each_scoped_child,
};
use archsig_ir::{IrInvariant, IrSnapshot, UnifiedIr};
use archsig_lang::ast::expr::{BinaryOp, QuantKind, UnaryOp};
use archsig_lang::check::schema::ResolvedType;
use archsig_lang::typed::{TypedExpr, TypedExprKind, TypedQuantDomain};
use std::collections::{BTreeMap, BTreeSet};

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
    out: &mut Vec<OpenQuantKind>,
) {
    let mut visited_pol = BTreeSet::new();
    let mut view_memo = BTreeMap::new();
    let mut shadowed = BTreeSet::new();
    collect_quantifiers_with_polarity(
        ir,
        snap,
        inv,
        expr,
        ExprPolarity::from_bool(positive),
        &mut shadowed,
        &mut visited_pol,
        &mut view_memo,
        out,
    );
}

#[allow(clippy::too_many_arguments)]
fn collect_quantifiers_with_polarity(
    ir: &UnifiedIr,
    snap: &IrSnapshot,
    inv: &IrInvariant,
    expr: &TypedExpr,
    pol: ExprPolarity,
    shadowed: &mut BTreeSet<String>,
    visited_views: &mut BTreeSet<(String, ExprPolarity)>,
    view_memo: &mut BTreeMap<(String, PolarityMode), BTreeMap<String, ExprPolarity>>,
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
            let is_universal = match kind {
                QuantKind::Forall => pol.includes_positive(),
                QuantKind::Exists => pol.includes_negative(),
            };
            if is_universal {
                match domain {
                    TypedQuantDomain::Collection(col) => {
                        collect_quantifiers_with_polarity(
                            ir,
                            snap,
                            inv,
                            col,
                            ExprPolarity::Both,
                            shadowed,
                            visited_views,
                            view_memo,
                            out,
                        );
                        if let TypedExprKind::OwnedAll {
                            target_qname,
                            owner,
                        } = &col.kind
                        {
                            collect_quantifiers_with_polarity(
                                ir,
                                snap,
                                inv,
                                owner,
                                ExprPolarity::Both,
                                shadowed,
                                visited_views,
                                view_memo,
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
                            let filter =
                                extract_fiber_filter(snap, inv, var, *kind, body, shadowed);
                            out.push(OpenQuantKind::TypeWide { type_qname, filter });
                        }
                    }
                }
            } else if let TypedQuantDomain::Collection(col) = domain {
                collect_quantifiers_with_polarity(
                    ir,
                    snap,
                    inv,
                    col,
                    ExprPolarity::Both,
                    shadowed,
                    visited_views,
                    view_memo,
                    out,
                );
            }
            let was_new = shadowed.insert(var.clone());
            collect_quantifiers_with_polarity(
                ir,
                snap,
                inv,
                body,
                pol,
                shadowed,
                visited_views,
                view_memo,
                out,
            );
            if was_new {
                shadowed.remove(var);
            }
        }
        TypedExprKind::Let { name, value, body } => {
            let body_pols = collect_free_var_polarities_memo(
                body,
                &ir.visibility_cover.views,
                PolarityMode::Logical,
                view_memo,
            );
            if let Some(&usage_pol) = body_pols.get(name) {
                collect_quantifiers_with_polarity(
                    ir,
                    snap,
                    inv,
                    value,
                    pol.compose(usage_pol),
                    shadowed,
                    visited_views,
                    view_memo,
                    out,
                );
            }
            let was_new = shadowed.insert(name.clone());
            collect_quantifiers_with_polarity(
                ir,
                snap,
                inv,
                body,
                pol,
                shadowed,
                visited_views,
                view_memo,
                out,
            );
            if was_new {
                shadowed.remove(name);
            }
        }
        TypedExprKind::ViewCall { view_qname, args } => {
            if let Some(view) = ir.visibility_cover.views.get(view_qname) {
                let same_name_active = visited_views.iter().any(|(vq, _)| vq == view_qname);
                if same_name_active {
                    // 再帰呼出し中の実引数は安全側（両極性）で走査する。
                    for a in args {
                        collect_quantifiers_with_polarity(
                            ir,
                            snap,
                            inv,
                            a,
                            ExprPolarity::Both,
                            shadowed,
                            visited_views,
                            view_memo,
                            out,
                        );
                    }
                } else {
                    let memo_key = (view_qname.clone(), PolarityMode::Logical);
                    let param_pols = if let Some(cached) = view_memo.get(&memo_key) {
                        cached.clone()
                    } else {
                        let computed = collect_free_var_polarities_memo(
                            &view.body,
                            &ir.visibility_cover.views,
                            PolarityMode::Logical,
                            view_memo,
                        );
                        view_memo.insert(memo_key, computed.clone());
                        computed
                    };
                    for (idx, a) in args.iter().enumerate() {
                        if let Some((pname, _)) = view.params.get(idx) {
                            if let Some(&p_pol) = param_pols.get(pname) {
                                collect_quantifiers_with_polarity(
                                    ir,
                                    snap,
                                    inv,
                                    a,
                                    pol.compose(p_pol),
                                    shadowed,
                                    visited_views,
                                    view_memo,
                                    out,
                                );
                            }
                        } else {
                            collect_quantifiers_with_polarity(
                                ir,
                                snap,
                                inv,
                                a,
                                ExprPolarity::Both,
                                shadowed,
                                visited_views,
                                view_memo,
                                out,
                            );
                        }
                    }
                }
                // 構造的自己再帰 view でも極性反転（例: Positive -> Negative）を落とさないよう
                // `(view_qname, pol)` 単位で再入を制御する（ExprPolarity は 3 値のため有限停止）。
                let view_key = (view_qname.clone(), pol);
                if visited_views.insert(view_key.clone()) {
                    let mut view_shadowed = BTreeSet::new();
                    for (pname, _) in &view.params {
                        view_shadowed.insert(pname.clone());
                    }
                    collect_quantifiers_with_polarity(
                        ir,
                        snap,
                        inv,
                        &view.body,
                        pol,
                        &mut view_shadowed,
                        visited_views,
                        view_memo,
                        out,
                    );
                    visited_views.remove(&view_key);
                }
            } else {
                for a in args {
                    collect_quantifiers_with_polarity(
                        ir,
                        snap,
                        inv,
                        a,
                        ExprPolarity::Both,
                        shadowed,
                        visited_views,
                        view_memo,
                        out,
                    );
                }
            }
        }
        _ => {
            for_each_scoped_child(expr, &mut |child| {
                let mut added = Vec::new();
                for b in child.newly_bound {
                    if shadowed.insert(b.clone()) {
                        added.push(b);
                    }
                }
                collect_quantifiers_with_polarity(
                    ir,
                    snap,
                    inv,
                    child.expr,
                    pol.compose(child.rel_polarity),
                    shadowed,
                    visited_views,
                    view_memo,
                    out,
                );
                for b in added {
                    shadowed.remove(&b);
                }
            });
        }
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
    shadowed: &BTreeSet<String>,
) -> Option<FiberFilterSpec> {
    let mut guards = Vec::new();
    match qkind {
        QuantKind::Forall => collect_positive_forall_guards(body, &mut guards),
        QuantKind::Exists => collect_conjunction_terms(body, &mut guards),
    }
    for g in guards {
        if let Some((field, target_expr)) = match_field_eq_var(qvar, g) {
            return Some(resolve_filter_target(
                snap,
                inv,
                field,
                target_expr,
                shadowed,
            ));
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
    shadowed: &BTreeSet<String>,
) -> FiberFilterSpec {
    if let TypedExprKind::Var(name) = &target_expr.kind
        && !shadowed.contains(name)
    {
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
