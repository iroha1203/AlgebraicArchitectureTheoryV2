//! 開領域検査用の全称量化子・ファイバー条件走査ヘルパ。

use archsig_ir::typed_walk::{
    ExprPolarity, PolarityMode, collect_free_var_polarities_memo, collect_let_bound_polarities,
    for_each_scoped_child,
};
use archsig_ir::{IrInvariant, IrSnapshot, UnifiedIr};
use archsig_lang::ast::expr::{BinaryOp, QuantKind, UnaryOp};
use archsig_lang::typed::{TypedExpr, TypedExprKind, TypedQuantDomain};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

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
    let sctx = ScanCtx { ir, snap, inv };
    let mut state = ScanState {
        shadowed: BTreeSet::new(),
        active_views: BTreeSet::new(),
        scanned_views: BTreeSet::new(),
        view_memo: BTreeMap::new(),
        let_pols: HashMap::new(),
        let_pols_views: HashSet::new(),
        out,
    };
    state.let_pols = collect_let_bound_polarities(
        expr,
        &ir.visibility_cover.views,
        PolarityMode::Logical,
        &mut state.view_memo,
    );
    collect_quantifiers_with_polarity(&sctx, expr, ExprPolarity::from_bool(positive), &mut state);
}

struct ScanCtx<'a> {
    ir: &'a UnifiedIr,
    snap: &'a IrSnapshot,
    inv: &'a IrInvariant,
}

struct ScanState<'a> {
    shadowed: BTreeSet<String>,
    active_views: BTreeSet<String>,
    scanned_views: BTreeSet<(String, ExprPolarity)>,
    view_memo: BTreeMap<(String, PolarityMode), BTreeMap<String, ExprPolarity>>,
    let_pols: HashMap<usize, Option<ExprPolarity>>,
    let_pols_views: HashSet<String>,
    out: &'a mut Vec<OpenQuantKind>,
}

fn collect_quantifiers_with_polarity(
    sctx: &ScanCtx<'_>,
    expr: &TypedExpr,
    pol: ExprPolarity,
    state: &mut ScanState<'_>,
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
                        collect_quantifiers_with_polarity(sctx, col, ExprPolarity::Both, state);
                        if let TypedExprKind::OwnedAll { target_qname, .. } = &col.kind {
                            state.out.push(OpenQuantKind::OwnedCollection {
                                target_qname: target_qname.clone(),
                            });
                        } else if let Some(type_qname) = var_ty.target_qname() {
                            state.out.push(OpenQuantKind::Collection {
                                elem_type_qname: type_qname.to_owned(),
                            });
                        }
                    }
                    TypedQuantDomain::Type(ty) => {
                        if let Some(type_qname) = ty.target_qname() {
                            let was_new = state.shadowed.insert(var.clone());
                            let filter = extract_fiber_filter(
                                sctx.snap,
                                sctx.inv,
                                var,
                                *kind,
                                body,
                                &state.shadowed,
                            );
                            if was_new {
                                state.shadowed.remove(var);
                            }
                            state.out.push(OpenQuantKind::TypeWide {
                                type_qname: type_qname.to_owned(),
                                filter,
                            });
                        }
                    }
                }
            } else if let TypedQuantDomain::Collection(col) = domain {
                collect_quantifiers_with_polarity(sctx, col, ExprPolarity::Both, state);
            }
            let was_new = state.shadowed.insert(var.clone());
            collect_quantifiers_with_polarity(sctx, body, pol, state);
            if was_new {
                state.shadowed.remove(var);
            }
        }
        TypedExprKind::Let { name, value, body } => {
            if let Some(usage_pol) = state
                .let_pols
                .get(&(expr as *const TypedExpr as usize))
                .copied()
                .flatten()
            {
                collect_quantifiers_with_polarity(sctx, value, pol.compose(usage_pol), state);
            }
            let was_new = state.shadowed.insert(name.clone());
            collect_quantifiers_with_polarity(sctx, body, pol, state);
            if was_new {
                state.shadowed.remove(name);
            }
        }
        TypedExprKind::ViewCall { view_qname, args } => {
            if let Some(view) = sctx.ir.visibility_cover.views.get(view_qname) {
                let same_name_active = state.active_views.contains(view_qname);
                if same_name_active {
                    // 再帰呼出し中の実引数は安全側（両極性）で走査する。
                    for a in args {
                        collect_quantifiers_with_polarity(sctx, a, ExprPolarity::Both, state);
                    }
                } else {
                    let memo_key = (view_qname.clone(), PolarityMode::Logical);
                    let param_pols = if let Some(cached) = state.view_memo.get(&memo_key) {
                        cached.clone()
                    } else {
                        let computed = collect_free_var_polarities_memo(
                            &view.body,
                            &sctx.ir.visibility_cover.views,
                            PolarityMode::Logical,
                            &mut state.view_memo,
                        );
                        state.view_memo.insert(memo_key, computed.clone());
                        computed
                    };
                    for (idx, a) in args.iter().enumerate() {
                        if let Some((pname, _)) = view.params.get(idx) {
                            if let Some(&p_pol) = param_pols.get(pname) {
                                collect_quantifiers_with_polarity(
                                    sctx,
                                    a,
                                    pol.compose(p_pol),
                                    state,
                                );
                            }
                        } else {
                            collect_quantifiers_with_polarity(sctx, a, ExprPolarity::Both, state);
                        }
                    }
                }
                // 構造的自己再帰 view でも極性反転（例: Positive -> Negative）を落とさないよう
                // `(view_qname, pol)` 単位で一度だけ走査し（ExprPolarity は 3 値のため有限停止）、
                // ダイヤモンド DAG で同一 `(view_qname, pol)` を指数回再走査するのを防ぐ。
                let view_key = (view_qname.clone(), pol);
                if state.scanned_views.insert(view_key) {
                    if state.let_pols_views.insert(view_qname.clone()) {
                        let view_lets = collect_let_bound_polarities(
                            &view.body,
                            &sctx.ir.visibility_cover.views,
                            PolarityMode::Logical,
                            &mut state.view_memo,
                        );
                        state.let_pols.extend(view_lets);
                    }
                    let mut view_shadowed = BTreeSet::new();
                    for (pname, _) in &view.params {
                        view_shadowed.insert(pname.clone());
                    }
                    let saved_shadowed = std::mem::replace(&mut state.shadowed, view_shadowed);
                    let pushed_active = state.active_views.insert(view_qname.clone());
                    collect_quantifiers_with_polarity(sctx, &view.body, pol, state);
                    if pushed_active {
                        state.active_views.remove(view_qname);
                    }
                    state.shadowed = saved_shadowed;
                }
            } else {
                for a in args {
                    collect_quantifiers_with_polarity(sctx, a, ExprPolarity::Both, state);
                }
            }
        }
        _ => {
            for_each_scoped_child(expr, &mut |child| {
                let mut added = Vec::new();
                for b in child.newly_bound {
                    if state.shadowed.insert(b.clone()) {
                        added.push(b);
                    }
                }
                collect_quantifiers_with_polarity(
                    sctx,
                    child.expr,
                    pol.compose(child.rel_polarity),
                    state,
                );
                for b in added {
                    state.shadowed.remove(&b);
                }
            });
        }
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
            && let Some(target_type) = param_ty.target_qname()
        {
            let subjects = snap
                .subjects_by_type
                .get(target_type)
                .cloned()
                .unwrap_or_default();
            return FiberFilterSpec {
                field: field.to_owned(),
                target_type_qname: Some(target_type.to_owned()),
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
        target_type_qname: target_expr.ty.target_qname().map(str::to_owned),
        required_targets: Vec::new(),
        unresolved_target: true,
    }
}
