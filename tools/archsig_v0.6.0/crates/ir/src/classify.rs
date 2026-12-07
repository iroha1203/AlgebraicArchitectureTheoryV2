//! 型付きコア式（`TypedExpr`）のフィールド依存抽出・`ExprClass` / `OperationClass` 分類（`computations.md §1`）。

use crate::model::{ExprClass, IrView, OperationClass};
use crate::typed::{
    BinaryOp, CoeffDomainStats, TypedExpr, TypedExprKind, collect_typed_coeff_stats,
    visit_typed_expr,
};
use archsig_lang::ast::types::DeclRef;
use archsig_lang::check::law::CheckedLawCatalog;
use archsig_lang::check::schema::{CheckedSchemaCatalog, ResolvedType};
use archsig_lang::typed::CheckedOperation;
use std::collections::{BTreeMap, BTreeSet, HashSet};

/// 型付き式から直接参照される `(TypeQName, field)` と `ViewQName` の集合を収集する。
#[derive(Clone, Debug, Default)]
pub struct ExprRefs {
    pub type_fields: BTreeSet<(String, String)>,
    pub view_qnames: BTreeSet<String>,
}

pub fn collect_typed_expr_refs(expr: &TypedExpr) -> ExprRefs {
    let mut refs = ExprRefs::default();
    visit_typed_expr(expr, &mut |node| match &node.kind {
        TypedExprKind::ViewCall { view_qname, .. } => {
            refs.view_qnames.insert(view_qname.clone());
        }
        TypedExprKind::FieldAccess {
            owner_type_qname,
            field,
            ..
        } => {
            refs.type_fields
                .insert((owner_type_qname.clone(), field.clone()));
        }
        _ => {}
    });
    refs
}

/// 型付き式群の代数的・論理的複雑度を `ExprClass`（7 分類）へ判定する。
pub fn classify_typed_expr_class(
    exprs: &[&TypedExpr],
    views: &BTreeMap<String, IrView>,
) -> ExprClass {
    let mut stats = ClassStats::default();
    let mut visited_views = HashSet::new();
    for &expr in exprs {
        analyze_typed_expr_rec(expr, views, &mut stats, &mut visited_views);
    }
    let has_z = stats.coeff.effective_has_z();
    if stats.has_nonpoly || stats.has_quant {
        return ExprClass::General;
    }
    let ring_count =
        usize::from(has_z) + usize::from(stats.coeff.has_q) + stats.coeff.fp_moduli.len();
    if ring_count == 0 {
        return ExprClass::Finite;
    }
    if ring_count != 1 {
        return ExprClass::General;
    }
    if stats.is_nonlinear {
        return if stats.has_ineq || stats.has_num_neq_or_in {
            ExprClass::General
        } else {
            ExprClass::Polynomial
        };
    }
    if has_z {
        return if stats.has_ineq || stats.has_num_neq_or_in {
            ExprClass::General
        } else {
            ExprClass::AffineZ
        };
    }
    if stats.coeff.has_q {
        if stats.has_strict_ineq || stats.has_num_neq_or_in {
            return ExprClass::General;
        }
        return if stats.has_ineq {
            ExprClass::RationalHalfspace
        } else {
            ExprClass::AffineQ
        };
    }
    if let Some(p) = stats.coeff.fp_moduli.iter().next() {
        return if stats.has_ineq || stats.has_num_neq_or_in {
            ExprClass::General
        } else {
            ExprClass::AffineFp(p.clone())
        };
    }
    ExprClass::General
}

#[derive(Default)]
struct ClassStats {
    coeff: CoeffDomainStats,
    has_ineq: bool,
    has_strict_ineq: bool,
    has_num_neq_or_in: bool,
    is_nonlinear: bool,
    has_quant: bool,
    has_nonpoly: bool,
}

fn is_numeric_ty(ty: &ResolvedType) -> bool {
    matches!(
        ty,
        ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_)
    )
}

fn contains_runtime_value(expr: &TypedExpr) -> bool {
    match &expr.kind {
        TypedExprKind::Unit
        | TypedExprKind::Bool(_)
        | TypedExprKind::String(_)
        | TypedExprKind::Int(_)
        | TypedExprKind::Rat { .. }
        | TypedExprKind::Fp { .. }
        | TypedExprKind::None
        | TypedExprKind::Ctor { args: _, .. }
            if matches!(&expr.kind, TypedExprKind::Ctor { args, .. } if args.is_empty()) =>
        {
            false
        }
        TypedExprKind::Unit
        | TypedExprKind::Bool(_)
        | TypedExprKind::String(_)
        | TypedExprKind::Int(_)
        | TypedExprKind::Rat { .. }
        | TypedExprKind::Fp { .. }
        | TypedExprKind::None => false,
        TypedExprKind::Some(inner)
        | TypedExprKind::Pow { base: inner, .. }
        | TypedExprKind::Unary { expr: inner, .. }
        | TypedExprKind::TupleIndex { target: inner, .. } => contains_runtime_value(inner),
        TypedExprKind::Binary { lhs, rhs, .. } => {
            contains_runtime_value(lhs) || contains_runtime_value(rhs)
        }
        TypedExprKind::Ctor { args, .. } | TypedExprKind::ViewCall { args, .. } => {
            matches!(&expr.kind, TypedExprKind::ViewCall { .. })
                || args.iter().any(contains_runtime_value)
        }
        TypedExprKind::FnCall { callee, args } => {
            contains_runtime_value(callee) || args.iter().any(contains_runtime_value)
        }
        TypedExprKind::Tuple(args) => args.iter().any(contains_runtime_value),
        _ => true,
    }
}

fn analyze_typed_expr_rec(
    expr: &TypedExpr,
    views: &BTreeMap<String, IrView>,
    stats: &mut ClassStats,
    visited_views: &mut HashSet<String>,
) {
    let mut dummy_visited = HashSet::new();
    collect_typed_coeff_stats(expr, views, &mut stats.coeff, &mut dummy_visited);

    let mut called_views = Vec::new();
    visit_typed_expr(expr, &mut |node| match &node.kind {
        TypedExprKind::ViewCall { view_qname, .. } => {
            called_views.push(view_qname.clone());
        }
        TypedExprKind::Count(_)
        | TypedExprKind::Sum(_)
        | TypedExprKind::Rem { .. }
        | TypedExprKind::ListComp { .. }
        | TypedExprKind::SetComp { .. } => stats.has_nonpoly = true,
        TypedExprKind::Pow { base, exp } if *exp > 1 && contains_runtime_value(base) => {
            stats.is_nonlinear = true;
        }
        TypedExprKind::Binary { op, lhs, rhs } => match op {
            BinaryOp::Lt | BinaryOp::Gt => {
                stats.has_ineq = true;
                stats.has_strict_ineq = true;
            }
            BinaryOp::LtEq | BinaryOp::GtEq => stats.has_ineq = true,
            BinaryOp::NotEq => {
                if is_numeric_ty(&lhs.ty) || is_numeric_ty(&rhs.ty) {
                    stats.has_num_neq_or_in = true;
                }
            }
            BinaryOp::In => {
                if is_numeric_ty(&lhs.ty) {
                    stats.has_num_neq_or_in = true;
                }
            }
            BinaryOp::Mul if contains_runtime_value(lhs) && contains_runtime_value(rhs) => {
                stats.is_nonlinear = true;
            }
            _ => {}
        },
        TypedExprKind::Quant { .. } => stats.has_quant = true,
        _ => {}
    });

    for vq in called_views {
        if visited_views.insert(vq.clone())
            && let Some(v) = views.get(&vq)
        {
            analyze_typed_expr_rec(&v.body, views, stats, visited_views);
        }
    }
}

/// `Operation` の状態遷移クラス分類（`computations.md §1`）。
pub fn classify_typed_operation_class(
    op: &CheckedOperation,
    views: &BTreeMap<String, IrView>,
    catalog: &CheckedSchemaCatalog,
) -> OperationClass {
    if op.when_expr.is_some() {
        return OperationClass::GuardedTransition;
    }
    let mut mutated_targets = BTreeSet::new();
    let mut all_finite = true;
    for pa in &op.post_assigns {
        mutated_targets.insert(pa.owner_type_qname.clone());
        if !is_finite_type(&pa.value.ty, catalog) {
            all_finite = false;
        }
    }
    let per_assign_classes: Vec<ExprClass> = op
        .post_assigns
        .iter()
        .map(|p| classify_typed_expr_class(&[&p.value], views))
        .collect();
    if all_finite && per_assign_classes.iter().all(|c| *c == ExprClass::Finite) {
        return OperationClass::FiniteRelation;
    }
    let is_linear = per_assign_classes.iter().all(|c| {
        matches!(
            c,
            ExprClass::Finite | ExprClass::AffineZ | ExprClass::AffineQ | ExprClass::AffineFp(_)
        )
    });
    if mutated_targets.len() > 1 && is_linear {
        return OperationClass::MultiSortLinear;
    }
    OperationClass::UnguardedPolynomial
}

fn is_finite_type(ty: &ResolvedType, catalog: &CheckedSchemaCatalog) -> bool {
    match ty {
        ResolvedType::Unit | ResolvedType::Bool | ResolvedType::Fp(_) => true,
        ResolvedType::Data(q) => catalog.data_types.get(q).is_some_and(|d| d.is_finite),
        ResolvedType::Option(inner) => is_finite_type(inner, catalog),
        ResolvedType::Tuple(ts) => ts.iter().all(|t| is_finite_type(t, catalog)),
        _ => false,
    }
}

/// 短縮名 / 別名付き `DeclRef` を完全修飾宣言名へ解決する補助。
pub fn resolve_law_decl_qname(
    dref: &DeclRef,
    module_name: &str,
    laws: &CheckedLawCatalog,
) -> Option<String> {
    let m = laws.modules.get(module_name)?;
    if let Some(alias_or_mod) = &dref.module {
        let target = m
            .uses
            .iter()
            .find(|u| u.alias.as_deref() == Some(alias_or_mod.as_str()))
            .map(|u| u.target.as_str())
            .unwrap_or(alias_or_mod.as_str());
        if laws
            .modules
            .get(target)
            .is_some_and(|lm| lm.decl_kinds.contains_key(&dref.name))
        {
            return Some(format!("{target}.{}", dref.name));
        }
        return None;
    }
    if m.decl_kinds.contains_key(&dref.name) {
        return Some(format!("{module_name}.{}", dref.name));
    }
    for u in &m.uses {
        if u.alias.is_none()
            && laws
                .modules
                .get(&u.target)
                .is_some_and(|lm| lm.decl_kinds.contains_key(&dref.name))
        {
            return Some(format!("{}.{}", u.target, dref.name));
        }
    }
    None
}
