//! `when` ガードおよび式内の可変スロット・探索変数依存走査（`view` / `Let` / `Quant` 再帰展開付き）。

use crate::poly_lower::{resolve_view, resolve_view_declref};
use crate::solve_lower_expr::entity_or_arrow_qname;
use archsig_ir::UnifiedIr;
use archsig_lang::ast::expr::{Expr, ExprKind, QuantDomain};
use archsig_lang::ast::types::{TypeExpr, TypeExprKind};
use archsig_lang::check::schema::ResolvedType;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct MutableScanCtx<'a> {
    pub(crate) ir: &'a UnifiedIr,
    pub(crate) module_name: &'a str,
    pub(crate) using_schemas: &'a [String],
    pub(crate) entity_params: &'a [(String, ResolvedType)],
    pub(crate) search_vars: &'a [String],
    pub(crate) mutable_type_fields: &'a BTreeSet<(String, String)>,
}

struct ScanEnv<'a> {
    ir: &'a UnifiedIr,
    using_schemas: &'a [String],
    mutable_type_fields: &'a BTreeSet<(String, String)>,
}

pub(crate) fn expr_touches_mutable_or_search(expr: &Expr, ctx: &MutableScanCtx<'_>) -> bool {
    let mut param_types = BTreeMap::new();
    for (pname, pty) in ctx.entity_params {
        if let Some(tq) = entity_or_arrow_qname(pty) {
            param_types.insert(pname.as_str(), tq);
        }
    }
    let search_set: BTreeSet<&str> = ctx.search_vars.iter().map(String::as_str).collect();
    let senv = ScanEnv {
        ir: ctx.ir,
        using_schemas: ctx.using_schemas,
        mutable_type_fields: ctx.mutable_type_fields,
    };
    scan_expr_mutable(expr, &senv, ctx.module_name, &param_types, &search_set, 0)
}

fn scan_expr_mutable(
    expr: &Expr,
    senv: &ScanEnv<'_>,
    module_name: &str,
    param_types: &BTreeMap<&str, &str>,
    search_set: &BTreeSet<&str>,
    depth: usize,
) -> bool {
    if depth > 64 {
        return true;
    }
    match &expr.kind {
        ExprKind::Var(name) => {
            if search_set.contains(name.as_str()) {
                return true;
            }
            if let Some(v) = resolve_view(senv.ir, module_name, name, None) {
                let empty_pt = BTreeMap::new();
                let empty_sv = BTreeSet::new();
                return scan_expr_mutable(
                    &v.raw_ast.body,
                    senv,
                    &v.module,
                    &empty_pt,
                    &empty_sv,
                    depth + 1,
                );
            }
            false
        }
        ExprKind::QualDecl(dref) => {
            if let Some(v) = resolve_view_declref(senv.ir, module_name, dref) {
                let empty_pt = BTreeMap::new();
                let empty_sv = BTreeSet::new();
                return scan_expr_mutable(
                    &v.raw_ast.body,
                    senv,
                    &v.module,
                    &empty_pt,
                    &empty_sv,
                    depth + 1,
                );
            }
            false
        }
        ExprKind::FieldAccess { target, field, .. } => {
            let mut cur = target.as_ref();
            while let ExprKind::Annotated { expr: inner, .. } = &cur.kind {
                cur = inner;
            }
            if let ExprKind::Var(pname) = &cur.kind
                && let Some(tq) = param_types.get(pname.as_str())
                && senv
                    .mutable_type_fields
                    .contains(&((*tq).to_owned(), field.clone()))
            {
                return true;
            }
            scan_expr_mutable(cur, senv, module_name, param_types, search_set, depth)
        }
        ExprKind::Some(a)
        | ExprKind::Count(a)
        | ExprKind::Sum(a)
        | ExprKind::Rem { expr: a, .. }
        | ExprKind::Annotated { expr: a, .. }
        | ExprKind::TupleIndex { target: a, .. }
        | ExprKind::Unary { expr: a, .. }
        | ExprKind::Pow { base: a, .. }
        | ExprKind::OwnedAll { owner: a, .. } => {
            scan_expr_mutable(a, senv, module_name, param_types, search_set, depth)
        }
        ExprKind::Let {
            name,
            value: a,
            body: b,
        } => {
            if scan_expr_mutable(a, senv, module_name, param_types, search_set, depth) {
                return true;
            }
            let mut sub_pt = param_types.clone();
            if let ExprKind::Var(orig) = &a.kind
                && let Some(&tq) = param_types.get(orig.as_str())
            {
                sub_pt.insert(name.as_str(), tq);
            }
            let mut sub_sv = search_set.clone();
            sub_sv.remove(name.as_str());
            scan_expr_mutable(b, senv, module_name, &sub_pt, &sub_sv, depth)
        }
        ExprKind::Binary { lhs: a, rhs: b, .. }
        | ExprKind::Index {
            target: a,
            index: b,
        } => {
            scan_expr_mutable(a, senv, module_name, param_types, search_set, depth)
                || scan_expr_mutable(b, senv, module_name, param_types, search_set, depth)
        }
        ExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            scan_expr_mutable(cond, senv, module_name, param_types, search_set, depth)
                || scan_expr_mutable(
                    then_branch,
                    senv,
                    module_name,
                    param_types,
                    search_set,
                    depth,
                )
                || scan_expr_mutable(
                    else_branch,
                    senv,
                    module_name,
                    param_types,
                    search_set,
                    depth,
                )
        }
        ExprKind::Tuple(xs) | ExprKind::ListLit(xs) | ExprKind::SetLit(xs) => xs
            .iter()
            .any(|x| scan_expr_mutable(x, senv, module_name, param_types, search_set, depth)),
        ExprKind::Call { callee, args } => {
            if args
                .iter()
                .any(|a| scan_expr_mutable(a, senv, module_name, param_types, search_set, depth))
            {
                return true;
            }
            let view_opt = match &callee.kind {
                ExprKind::Var(name) => resolve_view(senv.ir, module_name, name, None),
                ExprKind::QualDecl(dref) => resolve_view_declref(senv.ir, module_name, dref),
                _ => None,
            };
            if let Some(v) = view_opt {
                let mut sub_pt = BTreeMap::new();
                for ((vp, vty), arg) in v.params.iter().zip(args) {
                    if let Some(tq) = entity_or_arrow_qname(vty) {
                        sub_pt.insert(vp.as_str(), tq);
                    } else if let ExprKind::Var(orig) = &arg.kind
                        && let Some(&tq) = param_types.get(orig.as_str())
                    {
                        sub_pt.insert(vp.as_str(), tq);
                    }
                }
                let empty_sv = BTreeSet::new();
                return scan_expr_mutable(
                    &v.raw_ast.body,
                    senv,
                    &v.module,
                    &sub_pt,
                    &empty_sv,
                    depth + 1,
                );
            }
            scan_expr_mutable(callee, senv, module_name, param_types, search_set, depth)
        }
        ExprKind::Match { scrutinee, arms } => {
            scan_expr_mutable(scrutinee, senv, module_name, param_types, search_set, depth)
                || arms.iter().any(|a| {
                    scan_expr_mutable(&a.body, senv, module_name, param_types, search_set, depth)
                })
        }
        ExprKind::Quant {
            var, domain, body, ..
        } => {
            let d_hit = match domain {
                QuantDomain::Collection(e) => {
                    scan_expr_mutable(e, senv, module_name, param_types, search_set, depth)
                }
                QuantDomain::Type(_) => false,
            };
            if d_hit {
                return true;
            }
            let mut next_pt = param_types.clone();
            let mut next_sv = search_set.clone();
            next_sv.remove(var.as_str());
            if let QuantDomain::Type(ty_expr) = domain
                && let Some(tq) = quant_domain_entity_qname(senv.ir, senv.using_schemas, ty_expr)
            {
                next_pt.insert(var.as_str(), tq);
            } else {
                next_pt.remove(var.as_str());
            }
            scan_expr_mutable(body, senv, module_name, &next_pt, &next_sv, depth)
        }
        _ => false,
    }
}

fn quant_domain_entity_qname<'a>(
    ir: &'a UnifiedIr,
    using_schemas: &[String],
    ty_expr: &TypeExpr,
) -> Option<&'a str> {
    let raw = match &ty_expr.kind {
        TypeExprKind::Named(tr)
        | TypeExprKind::Ref(tr)
        | TypeExprKind::Owned { target: tr, .. } => tr.joined(),
        _ => return None,
    };
    if let Some(q) = ir
        .object_model
        .entities
        .keys()
        .chain(ir.object_model.arrows.keys())
        .find(|q| q.as_str() == raw)
    {
        return Some(q.as_str());
    }
    for sch in using_schemas {
        let candidate = format!("{sch}.{raw}");
        if let Some(q) = ir
            .object_model
            .entities
            .keys()
            .chain(ir.object_model.arrows.keys())
            .find(|q| q.as_str() == candidate)
        {
            return Some(q.as_str());
        }
    }
    let suffix = format!(".{raw}");
    ir.object_model
        .entities
        .keys()
        .chain(ir.object_model.arrows.keys())
        .find(|q| q.ends_with(&suffix))
        .map(String::as_str)
}
