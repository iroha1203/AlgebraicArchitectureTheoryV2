//! `*.law` 検査補助（`view` 再帰・`change`・`correspondence`・`migration`）。

use crate::ast::expr::{Expr, ExprKind, Pattern, PatternKind};
use crate::ast::law::{
    ChangeClause, ChangeDecl, CorrClause, CorrespondenceDecl, FixTarget, LawDecl, LawModule,
    MigrationClause, MigrationDecl, ViewDecl,
};
use crate::check::conclusion_injection::reject_conclusion_injection;
use crate::check::expr_type::check_expr;
use crate::check::law::{
    CheckedView, LawDeclKind, ModuleScope, check_bool_expr, check_nonneg_cost, check_op_ref,
    check_param_field, make_expr_env, resolve_decl_ref, resolve_params,
};
use crate::check::schema::{CheckedSchemaCatalog, ResolvedType, span_err};
use crate::error::LangResult;
use crate::span::{SourceFile, Span};
use std::collections::{HashMap, HashSet};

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
    let mut adj: HashMap<String, HashSet<String>> = HashMap::new();
    for d in &m.decls {
        if let LawDecl::View(v) = d {
            let mut calls = HashSet::new();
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
        }
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Mark {
        Visiting,
        Visited,
    }
    fn has_cycle(
        node: &str,
        adj: &HashMap<String, HashSet<String>>,
        marks: &mut HashMap<String, Mark>,
    ) -> bool {
        match marks.get(node) {
            Some(Mark::Visited) => return false,
            Some(Mark::Visiting) => return true,
            None => {}
        }
        marks.insert(node.to_owned(), Mark::Visiting);
        if let Some(nexts) = adj.get(node) {
            for next in nexts {
                if has_cycle(next, adj, marks) {
                    return true;
                }
            }
        }
        marks.insert(node.to_owned(), Mark::Visited);
        false
    }

    let mut marks = HashMap::new();
    for d in &m.decls {
        if let LawDecl::View(v) = d
            && has_cycle(&v.name, &adj, &mut marks)
        {
            return Err(span_err(
                files,
                v.span,
                "view_mutual_recursion_forbidden",
                format!(
                    "mutual recursion between views involving `{}` is forbidden",
                    v.name
                ),
            ));
        }
    }
    Ok(())
}

fn collect_local_view_calls(
    expr: &Expr,
    mod_name: &str,
    bound: &HashSet<String>,
    local_views: &HashSet<&str>,
    scope: &ModuleScope,
    out: &mut HashSet<String>,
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
    cv: &CheckedView,
    mod_name: &str,
    view_aliases: &HashMap<String, String>,
    files: &[SourceFile],
) -> LangResult<()> {
    let first_param = cv.params.first().map(|p| (&p.name, &p.ty));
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

pub(crate) fn check_change_decl(
    ch: &ChangeDecl,
    using_schemas: &[String],
    schemas: &CheckedSchemaCatalog,
    scope: &ModuleScope,
    files: &[SourceFile],
) -> LangResult<()> {
    let params = resolve_params(&ch.params, using_schemas, schemas, files)?;
    if let Some(cost) = &ch.default_cost {
        check_nonneg_cost(cost, ch.span, files)?;
    }
    let mut base_env = make_expr_env(&params, using_schemas, schemas, scope, false);
    if let Some(w) = &ch.when_expr {
        check_bool_expr(w, &mut base_env, "`change` `when` guard", files)?;
    }

    let mut fixed_fields: HashSet<(String, String)> = HashSet::new();
    let mut allowed_fields: HashSet<(String, String)> = HashSet::new();

    for clause in &ch.clauses {
        match clause {
            ChangeClause::Fix { target, span } => match target {
                FixTarget::Decl(dref) => {
                    let kind = resolve_decl_ref(dref, scope, *span, files)?;
                    if !matches!(kind, LawDeclKind::Invariant | LawDeclKind::View) {
                        return Err(span_err(
                            files,
                            *span,
                            "invalid_fix_target",
                            format!(
                                "`fix {}` must target an `invariant` or `view`",
                                dref.joined()
                            ),
                        ));
                    }
                }
                FixTarget::Field { target, field } => {
                    let _ = check_param_field(target, field, *span, &base_env, schemas, files)?;
                    let key = (target.clone(), field.clone());
                    if allowed_fields.contains(&key) {
                        return Err(span_err(
                            files,
                            *span,
                            "conclusion_injection",
                            format!("field `{target}.{field}` cannot be both `fix` and `allow`"),
                        ));
                    }
                    fixed_fields.insert(key);
                }
            },
            ChangeClause::Allow {
                target,
                field,
                value,
                cost,
                span,
            } => {
                let fty = check_param_field(target, field, *span, &base_env, schemas, files)?;
                let key = (target.clone(), field.clone());
                if fixed_fields.contains(&key) {
                    return Err(span_err(
                        files,
                        *span,
                        "conclusion_injection",
                        format!("field `{target}.{field}` is fixed and cannot appear in `allow`"),
                    ));
                }
                allowed_fields.insert(key);
                if let Some(c) = cost {
                    check_nonneg_cost(c, *span, files)?;
                }
                let vty = check_expr(value, Some(&fty), &mut base_env, files)?;
                if vty != fty {
                    return Err(span_err(
                        files,
                        value.span,
                        "type_mismatch",
                        format!("`allow {target}.{field}` expects `{fty:?}`, got `{vty:?}`"),
                    ));
                }
            }
            ChangeClause::ObserveCost { expr, cost, span } => {
                let _ = check_expr(expr, None, &mut base_env, files)?;
                check_nonneg_cost(cost, *span, files)?;
            }
            ChangeClause::Goal { expr, .. } => {
                let mut goal_env = make_expr_env(&params, using_schemas, schemas, scope, true);
                check_bool_expr(expr, &mut goal_env, "`change` `goal`", files)?;
            }
            ChangeClause::Invertible { expr, span } => {
                let mut inv_env = make_expr_env(&params, using_schemas, schemas, scope, true);
                let ty = check_expr(expr, None, &mut inv_env, files)?;
                if !matches!(ty, ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_)) {
                    return Err(span_err(
                        files,
                        *span,
                        "invertible_non_ring_type",
                        format!(
                            "`invertible` expression must have ring type `Z`, `Q`, or `Fp(p)`, found `{ty:?}`"
                        ),
                    ));
                }
            }
        }
    }
    Ok(())
}

pub(crate) fn check_correspondence_decl(
    corr: &CorrespondenceDecl,
    using_schemas: &[String],
    schemas: &CheckedSchemaCatalog,
    scope: &ModuleScope,
    files: &[SourceFile],
) -> LangResult<()> {
    let mut combined_ast_params = corr.left_params.clone();
    combined_ast_params.extend(corr.right_params.iter().cloned());
    let params = resolve_params(&combined_ast_params, using_schemas, schemas, files)?;
    let mut env = make_expr_env(&params, using_schemas, schemas, scope, false);

    let mut symmetries = HashSet::new();
    for clause in &corr.clauses {
        if let CorrClause::Symmetry { name, span, .. } = clause {
            reject_conclusion_injection(name, "symmetry", *span, files)?;
            symmetries.insert(name.clone());
        }
    }

    for clause in &corr.clauses {
        match clause {
            CorrClause::Map { left, right, span } => {
                let lty = check_expr(left, None, &mut env, files);
                let rty = match &lty {
                    Ok(lt) => check_expr(right, Some(lt), &mut env, files)?,
                    Err(_) => check_expr(right, None, &mut env, files)?,
                };
                let lt = match lty {
                    Ok(lt) => lt,
                    Err(_) => check_expr(left, Some(&rty), &mut env, files)?,
                };
                if lt != rty {
                    return Err(span_err(
                        files,
                        *span,
                        "type_mismatch",
                        format!("`correspondence` `map` types differ: `{lt:?}` vs `{rty:?}`"),
                    ));
                }
            }
            CorrClause::Lift {
                target,
                field,
                expr,
                span,
            } => {
                let fty = check_param_field(target, field, *span, &env, schemas, files)?;
                let ety = check_expr(expr, Some(&fty), &mut env, files)?;
                if ety != fty {
                    return Err(span_err(
                        files,
                        expr.span,
                        "type_mismatch",
                        format!("`lift {target}.{field}` expects `{fty:?}`, got `{ety:?}`"),
                    ));
                }
            }
            CorrClause::Domain { expr, .. } => {
                check_bool_expr(expr, &mut env, "`correspondence` `domain`", files)?;
            }
            CorrClause::Preserve { target, span } => {
                let kind = resolve_decl_ref(target, scope, *span, files)?;
                if !matches!(kind, LawDeclKind::Invariant | LawDeclKind::View) {
                    return Err(span_err(
                        files,
                        *span,
                        "invalid_preserve_target",
                        format!(
                            "`preserve {}` must target an `invariant` or `view`",
                            target.joined()
                        ),
                    ));
                }
            }
            CorrClause::Translate {
                from_op,
                to_ops,
                span,
            } => {
                check_op_ref(from_op, scope, *span, files)?;
                for to in to_ops {
                    check_op_ref(to, scope, *span, files)?;
                }
            }
            CorrClause::CheckWord {
                name,
                params: wparams,
                steps,
                span,
            }
            | CorrClause::LiftWord {
                name,
                params: wparams,
                steps,
                span,
                ..
            } => {
                reject_conclusion_injection(name, "word", *span, files)?;
                let mut combined = combined_ast_params.clone();
                combined.extend(wparams.iter().cloned());
                let resolved = resolve_params(&combined, using_schemas, schemas, files)?;
                let mut w_env = make_expr_env(&resolved, using_schemas, schemas, scope, false);
                for step in steps {
                    let ptys = check_op_ref(&step.op, scope, step.span, files)?;
                    if ptys.len() != step.args.len() {
                        return Err(span_err(
                            files,
                            step.span,
                            "arity_mismatch",
                            format!(
                                "operation `{}` expects {} args, got {}",
                                step.op,
                                ptys.len(),
                                step.args.len()
                            ),
                        ));
                    }
                    for (arg, exp) in step.args.iter().zip(ptys.iter()) {
                        let act = check_expr(arg, Some(exp), &mut w_env, files)?;
                        if &act != exp {
                            return Err(span_err(
                                files,
                                arg.span,
                                "type_mismatch",
                                format!(
                                    "word step `{}` arg expects `{exp:?}`, got `{act:?}`",
                                    step.op
                                ),
                            ));
                        }
                    }
                }
            }
            CorrClause::Symmetry { .. } => {}
            CorrClause::Transition { name, span } => {
                if !symmetries.contains(name) && !scope.op_params.contains_key(name) {
                    return Err(span_err(
                        files,
                        *span,
                        "unknown_transition",
                        format!("unknown symmetry/operation `{name}` in `transition`"),
                    ));
                }
            }
            CorrClause::AllowSymmetry { names, span } => {
                for n in names {
                    if !symmetries.contains(n) {
                        return Err(span_err(
                            files,
                            *span,
                            "unknown_symmetry",
                            format!("unknown symmetry `{n}` in `allow_symmetry`"),
                        ));
                    }
                }
            }
        }
    }
    Ok(())
}

pub(crate) fn check_migration_decl(
    mig: &MigrationDecl,
    using_schemas: &[String],
    schemas: &CheckedSchemaCatalog,
    scope: &ModuleScope,
    files: &[SourceFile],
) -> LangResult<()> {
    let params = resolve_params(&mig.params, using_schemas, schemas, files)?;
    let mut env = make_expr_env(&params, using_schemas, schemas, scope, false);

    let mut bridge_ids = HashSet::new();
    let mut phases = HashSet::new();
    let mut step_ids = HashSet::new();
    let mut step_edges: HashMap<String, (Span, Vec<String>)> = HashMap::new();

    for clause in &mig.clauses {
        match clause {
            MigrationClause::Bridge { id, span, .. } => {
                reject_conclusion_injection(id, "bridge", *span, files)?;
                if !bridge_ids.insert(id.clone()) {
                    return Err(span_err(
                        files,
                        *span,
                        "duplicate_bridge",
                        format!("duplicate bridge `{id}` in migration `{}`", mig.name),
                    ));
                }
            }
            MigrationClause::Phase {
                id,
                when_expr,
                span,
                ..
            } => {
                reject_conclusion_injection(id, "phase", *span, files)?;
                if !phases.insert(id.clone()) {
                    return Err(span_err(
                        files,
                        *span,
                        "duplicate_phase",
                        format!("duplicate phase `{id}` in migration `{}`", mig.name),
                    ));
                }
                if let Some(w) = when_expr {
                    check_bool_expr(w, &mut env, "`migration` `phase` `when`", files)?;
                }
            }
            MigrationClause::Step {
                id, span, after, ..
            } => {
                reject_conclusion_injection(id, "step", *span, files)?;
                if !step_ids.insert(id.clone()) {
                    return Err(span_err(
                        files,
                        *span,
                        "duplicate_step",
                        format!("duplicate step `{id}` in migration `{}`", mig.name),
                    ));
                }
                step_edges.insert(id.clone(), (*span, after.clone()));
            }
            _ => {}
        }
    }

    for clause in &mig.clauses {
        if let MigrationClause::Step {
            id,
            from_phase,
            to_phase,
            via,
            changes,
            cost,
            after,
            span,
            ..
        } = clause
        {
            for p in from_phase.iter().chain(to_phase.iter()) {
                if !phases.contains(p) {
                    return Err(span_err(
                        files,
                        *span,
                        "unknown_phase",
                        format!("unknown phase `{p}` referenced by step `{id}`"),
                    ));
                }
            }
            if let Some(dref) = via {
                let kind = resolve_decl_ref(dref, scope, dref.span, files)?;
                if !matches!(kind, LawDeclKind::Operation | LawDeclKind::Change) {
                    return Err(span_err(
                        files,
                        dref.span,
                        "invalid_step_via",
                        format!(
                            "`via {}` must reference an `operation` or `change`",
                            dref.joined()
                        ),
                    ));
                }
            }
            for fref in changes {
                let _ =
                    check_param_field(&fref.target, &fref.field, fref.span, &env, schemas, files)?;
            }
            if let Some(c) = cost {
                check_nonneg_cost(c, *span, files)?;
            }
            for dep in after {
                if !step_ids.contains(dep) {
                    return Err(span_err(
                        files,
                        *span,
                        "unknown_step",
                        format!("step `{id}` depends on unknown step `{dep}`"),
                    ));
                }
            }
        }
    }

    check_step_dag(&step_edges, files)
}

fn check_step_dag(
    edges: &HashMap<String, (Span, Vec<String>)>,
    files: &[SourceFile],
) -> LangResult<()> {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Mark {
        Visiting,
        Visited,
    }
    fn dfs(
        id: &str,
        edges: &HashMap<String, (Span, Vec<String>)>,
        marks: &mut HashMap<String, Mark>,
        files: &[SourceFile],
    ) -> LangResult<()> {
        match marks.get(id) {
            Some(Mark::Visited) => return Ok(()),
            Some(Mark::Visiting) => {
                return Err(span_err(
                    files,
                    edges[id].0,
                    "migration_step_cycle",
                    format!("cyclic `after` dependency involving step `{id}`"),
                ));
            }
            None => {}
        }
        marks.insert(id.to_owned(), Mark::Visiting);
        for dep in &edges[id].1 {
            dfs(dep, edges, marks, files)?;
        }
        marks.insert(id.to_owned(), Mark::Visited);
        Ok(())
    }
    let mut marks = HashMap::new();
    for id in edges.keys() {
        dfs(id, edges, &mut marks, files)?;
    }
    Ok(())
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
