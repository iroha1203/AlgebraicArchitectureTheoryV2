//! `*.law` `view` 再帰・相互再帰閉路・構造自己再帰検査。

use super::ModuleScope;
use crate::ast::expr::{Expr, ExprKind, Pattern, PatternKind};
use crate::ast::law::{LawDecl, LawModule, ViewDecl};
use crate::check::dag::topo_sort_dag;
use crate::check::schema::span_err;
use crate::check::type_resolve::ResolvedType;
use crate::error::LangResult;
use crate::span::SourceFile;
use crate::typed::CheckedParam;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

pub(crate) fn check_view_recursion_graph(
    m: &LawModule,
    scope: &ModuleScope,
    files: &[SourceFile],
) -> LangResult<()> {
    let local_views: HashSet<&str> = m
        .decls
        .iter()
        .filter_map(|d| match d {
            LawDecl::View(v) => Some(v.name.as_str()),
            _ => None,
        })
        .collect();
    let mut adj: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut view_spans = HashMap::new();
    for d in &m.decls {
        if let LawDecl::View(v) = d {
            let mut calls = BTreeSet::new();
            let bound: HashSet<String> = v.params.iter().map(|p| p.name.clone()).collect();
            collect_local_view_calls(
                &v.body,
                m.name.as_str(),
                &bound,
                &local_views,
                scope,
                &mut calls,
            );
            calls.remove(&v.name);
            adj.insert(v.name.clone(), calls);
            view_spans.insert(v.name.clone(), v.span);
        }
    }

    topo_sort_dag(
        m.decls.iter().filter_map(|d| match d {
            LawDecl::View(v) => Some(v.name.as_str()),
            _ => None,
        }),
        |node| {
            Ok(adj
                .get(node)
                .map(|s| s.iter().map(String::as_str).collect())
                .unwrap_or_default())
        },
        |cycle_node| {
            let span = view_spans.get(cycle_node).copied().unwrap_or(m.span);
            span_err(
                files,
                span,
                "view_mutual_recursion_forbidden",
                format!("mutual recursion between views involving `{cycle_node}` is forbidden"),
            )
        },
    )?;
    Ok(())
}

fn collect_local_view_calls(
    expr: &Expr,
    mod_name: &str,
    bound: &HashSet<String>,
    local_views: &HashSet<&str>,
    scope: &ModuleScope,
    out: &mut BTreeSet<String>,
) {
    let mut inspect_call = |callee: &Expr| match &callee.kind {
        ExprKind::Var(name) if !bound.contains(name) && local_views.contains(name.as_str()) => {
            out.insert(name.clone());
        }
        ExprKind::QualDecl(dref) => {
            let resolved_mod = dref
                .module
                .as_deref()
                .map(|m| scope.view_aliases.get(m).map(String::as_str).unwrap_or(m));
            if (resolved_mod == Some(mod_name) || resolved_mod.is_none())
                && local_views.contains(dref.name.as_str())
            {
                out.insert(dref.name.clone());
            }
        }
        _ => {}
    };

    match &expr.kind {
        ExprKind::Call { callee, args } => {
            inspect_call(callee);
            collect_local_view_calls(callee, mod_name, bound, local_views, scope, out);
            for a in args {
                collect_local_view_calls(a, mod_name, bound, local_views, scope, out);
            }
        }
        ExprKind::QualDecl(_) => inspect_call(expr),
        ExprKind::Let { name, value, body } => {
            collect_local_view_calls(value, mod_name, bound, local_views, scope, out);
            let mut next = bound.clone();
            next.insert(name.clone());
            collect_local_view_calls(body, mod_name, &next, local_views, scope, out);
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_local_view_calls(scrutinee, mod_name, bound, local_views, scope, out);
            for arm in arms {
                let mut next = bound.clone();
                collect_pattern_vars(&arm.pattern, &mut next);
                collect_local_view_calls(&arm.body, mod_name, &next, local_views, scope, out);
            }
        }
        ExprKind::Quant {
            var, domain, body, ..
        } => {
            if let crate::ast::expr::QuantDomain::Collection(col) = domain {
                collect_local_view_calls(col, mod_name, bound, local_views, scope, out);
            }
            let mut next = bound.clone();
            next.insert(var.clone());
            collect_local_view_calls(body, mod_name, &next, local_views, scope, out);
        }
        ExprKind::ListComp {
            elem,
            var,
            iter,
            filter,
        }
        | ExprKind::SetComp {
            elem,
            var,
            iter,
            filter,
        } => {
            collect_local_view_calls(iter, mod_name, bound, local_views, scope, out);
            let mut next = bound.clone();
            next.insert(var.clone());
            if let Some(f) = filter {
                collect_local_view_calls(f, mod_name, &next, local_views, scope, out);
            }
            collect_local_view_calls(elem, mod_name, &next, local_views, scope, out);
        }
        _ => visit_expr_children(expr, |sub| {
            collect_local_view_calls(sub, mod_name, bound, local_views, scope, out);
        }),
    }
}

fn collect_pattern_vars(pat: &Pattern, out: &mut HashSet<String>) {
    match &pat.kind {
        PatternKind::Var(v) => {
            out.insert(v.clone());
        }
        PatternKind::Some(inner) => collect_pattern_vars(inner, out),
        PatternKind::Tuple(items) | PatternKind::Ctor { args: items, .. } => {
            for item in items {
                collect_pattern_vars(item, out);
            }
        }
        _ => {}
    }
}

pub(crate) fn check_structural_self_recursion(
    v: &ViewDecl,
    params: &[CheckedParam],
    mod_name: &str,
    view_aliases: &HashMap<String, String>,
    files: &[SourceFile],
) -> LangResult<()> {
    let first_param = params.first().map(|p| (&p.name, &p.ty));
    let can_struct_rec = matches!(first_param, Some((_, ResolvedType::Data(_))));
    let rec_param_name = first_param.map(|(n, _)| n.as_str());
    let ctx = SelfRecCtx {
        mod_name,
        view_name: &v.name,
        rec_param: rec_param_name,
        can_struct_rec,
        view_aliases,
        files,
    };
    check_expr_self_recursion(&v.body, &ctx, &HashSet::new(), false)
}

struct SelfRecCtx<'a> {
    mod_name: &'a str,
    view_name: &'a str,
    rec_param: Option<&'a str>,
    can_struct_rec: bool,
    view_aliases: &'a HashMap<String, String>,
    files: &'a [SourceFile],
}

fn check_expr_self_recursion(
    expr: &Expr,
    ctx: &SelfRecCtx<'_>,
    subterms: &HashSet<String>,
    shadowed: bool,
) -> LangResult<()> {
    match &expr.kind {
        ExprKind::QualDecl(d) => {
            let resolved_mod = d
                .module
                .as_deref()
                .map(|m| ctx.view_aliases.get(m).map(String::as_str).unwrap_or(m));
            if d.name == ctx.view_name
                && (resolved_mod.is_none() || resolved_mod == Some(ctx.mod_name))
            {
                return Err(span_err(
                    ctx.files,
                    expr.span,
                    "non_structural_view_recursion",
                    format!(
                        "zero-argument recursive reference to `view {}` is non-structural",
                        ctx.view_name
                    ),
                ));
            }
            Ok(())
        }
        ExprKind::Call { callee, args } => {
            let is_self = match &callee.kind {
                ExprKind::Var(n) => n == ctx.view_name,
                ExprKind::QualDecl(d) => {
                    let resolved_mod = d
                        .module
                        .as_deref()
                        .map(|m| ctx.view_aliases.get(m).map(String::as_str).unwrap_or(m));
                    d.name == ctx.view_name
                        && (resolved_mod.is_none() || resolved_mod == Some(ctx.mod_name))
                }
                _ => false,
            };
            if is_self {
                let valid = ctx.can_struct_rec
                    && args.first().is_some_and(|a0| match &a0.kind {
                        ExprKind::Var(name) => subterms.contains(name),
                        _ => false,
                    });
                if !valid {
                    return Err(span_err(
                        ctx.files,
                        expr.span,
                        "non_structural_view_recursion",
                        format!(
                            "recursive call to `view {}` must pass a strict constructor subterm of the first `data` parameter",
                            ctx.view_name
                        ),
                    ));
                }
            }
            for a in args {
                check_expr_self_recursion(a, ctx, subterms, shadowed)?;
            }
            Ok(())
        }
        ExprKind::Match { scrutinee, arms } => {
            check_expr_self_recursion(scrutinee, ctx, subterms, shadowed)?;
            let matched_param = match &scrutinee.kind {
                ExprKind::Var(n) if !shadowed && Some(n.as_str()) == ctx.rec_param => true,
                ExprKind::Var(n) if subterms.contains(n) => true,
                _ => false,
            };
            for arm in arms {
                let mut next_subterms = subterms.clone();
                if matched_param && let PatternKind::Ctor { args, .. } = &arm.pattern.kind {
                    for arg in args {
                        collect_pattern_vars(arg, &mut next_subterms);
                    }
                }
                let next_shadow = shadowed
                    || ctx.rec_param.is_some_and(|rp| {
                        let mut pvars = HashSet::new();
                        collect_pattern_vars(&arm.pattern, &mut pvars);
                        pvars.contains(rp)
                    });
                check_expr_self_recursion(&arm.body, ctx, &next_subterms, next_shadow)?;
            }
            Ok(())
        }
        ExprKind::Let { name, value, body } => {
            check_expr_self_recursion(value, ctx, subterms, shadowed)?;
            let mut next_sub = subterms.clone();
            next_sub.remove(name);
            let next_shadow = shadowed || Some(name.as_str()) == ctx.rec_param;
            check_expr_self_recursion(body, ctx, &next_sub, next_shadow)
        }
        _ => try_visit_expr_children(expr, |sub| {
            check_expr_self_recursion(sub, ctx, subterms, shadowed)
        }),
    }
}

fn visit_expr_children(expr: &Expr, mut f: impl FnMut(&Expr)) {
    let _ = try_visit_expr_children(expr, |sub| {
        f(sub);
        Ok(())
    });
}

fn try_visit_expr_children(
    expr: &Expr,
    mut f: impl FnMut(&Expr) -> LangResult<()>,
) -> LangResult<()> {
    match &expr.kind {
        ExprKind::Some(e)
        | ExprKind::Annotated { expr: e, .. }
        | ExprKind::OwnedAll { owner: e, .. }
        | ExprKind::Count(e)
        | ExprKind::Sum(e)
        | ExprKind::Rem { expr: e, .. }
        | ExprKind::FieldAccess { target: e, .. }
        | ExprKind::TupleIndex { target: e, .. }
        | ExprKind::Pow { base: e, .. }
        | ExprKind::Unary { expr: e, .. } => f(e),
        ExprKind::Tuple(es) | ExprKind::ListLit(es) | ExprKind::SetLit(es) => {
            for e in es {
                f(e)?;
            }
            Ok(())
        }
        ExprKind::Call { callee, args } => {
            f(callee)?;
            for a in args {
                f(a)?;
            }
            Ok(())
        }
        ExprKind::Index { target, index } => {
            f(target)?;
            f(index)
        }
        ExprKind::Binary { lhs, rhs, .. } => {
            f(lhs)?;
            f(rhs)
        }
        ExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            f(cond)?;
            f(then_branch)?;
            f(else_branch)
        }
        ExprKind::ListComp {
            elem, iter, filter, ..
        }
        | ExprKind::SetComp {
            elem, iter, filter, ..
        } => {
            f(iter)?;
            if let Some(flt) = filter {
                f(flt)?;
            }
            f(elem)
        }
        ExprKind::Let { value, body, .. } => {
            f(value)?;
            f(body)
        }
        ExprKind::Match { scrutinee, arms } => {
            f(scrutinee)?;
            for arm in arms {
                f(&arm.body)?;
            }
            Ok(())
        }
        ExprKind::Quant { domain, body, .. } => {
            if let crate::ast::expr::QuantDomain::Collection(col) = domain {
                f(col)?;
            }
            f(body)
        }
        _ => Ok(()),
    }
}
