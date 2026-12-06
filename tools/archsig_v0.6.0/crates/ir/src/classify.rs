//! IR 式の型フィールド依存抽出・`ExprClass` / `OperationClass` 分類（`computations.md §1`）。

use crate::model::{ExprClass, OperationClass};
use archsig_lang::ast::expr::{BinaryOp, Expr, ExprKind, Pattern, PatternKind, QuantDomain};
use archsig_lang::ast::law::{ChangeClause, ChangeDecl, OperationDecl, ViewDecl};
use archsig_lang::ast::types::DeclRef;
use archsig_lang::check::law::CheckedLawCatalog;
use archsig_lang::check::schema::{
    CheckedSchemaCatalog, ResolvedType, resolve_type_in_schemas, resolve_type_ref_in_schemas,
};
use num_bigint::BigUint;
use std::collections::{BTreeSet, HashMap, HashSet};

/// 式から参照される `(TypeQName, field)` と `ViewQName` の集合を収集する。
#[derive(Clone, Debug, Default)]
pub struct ExprRefs {
    pub type_fields: BTreeSet<(String, String)>,
    pub view_qnames: BTreeSet<String>,
}

struct WalkCtx<'a> {
    module_name: &'a str,
    using_schemas: &'a [String],
    laws: &'a CheckedLawCatalog,
    catalog: &'a CheckedSchemaCatalog,
}

pub fn collect_expr_refs(
    expr: &Expr,
    init_vars: &[(String, ResolvedType)],
    module_name: &str,
    using_schemas: &[String],
    laws: &CheckedLawCatalog,
    catalog: &CheckedSchemaCatalog,
) -> ExprRefs {
    let mut vars: HashMap<String, ResolvedType> = init_vars.iter().cloned().collect();
    let mut refs = ExprRefs::default();
    let ctx = WalkCtx {
        module_name,
        using_schemas,
        laws,
        catalog,
    };
    walk_scoped(expr, &mut vars, &ctx, &mut |e, cur_vars, c| match &e.kind {
        ExprKind::Var(name) if !cur_vars.contains_key(name) => {
            let dref = DeclRef {
                module: None,
                name: name.clone(),
                span: e.span,
            };
            if let Some(q) = resolve_view_qname(&dref, c) {
                refs.view_qnames.insert(q);
            }
        }
        ExprKind::QualDecl(dref) => {
            if let Some(q) = resolve_view_qname(dref, c) {
                refs.view_qnames.insert(q);
            }
        }
        ExprKind::FieldAccess { target, field, .. } => {
            if let Some(ty) = infer_type(target, cur_vars, c)
                && let Some(tq) = target_type_qname(&ty)
            {
                refs.type_fields.insert((tq, field.clone()));
            }
        }
        _ => {}
    });
    refs
}

fn walk_scoped(
    expr: &Expr,
    vars: &mut HashMap<String, ResolvedType>,
    ctx: &WalkCtx<'_>,
    on_node: &mut impl FnMut(&Expr, &HashMap<String, ResolvedType>, &WalkCtx<'_>),
) {
    on_node(expr, vars, ctx);
    match &expr.kind {
        ExprKind::Some(inner)
        | ExprKind::Annotated { expr: inner, .. }
        | ExprKind::Count(inner)
        | ExprKind::Sum(inner)
        | ExprKind::Rem { expr: inner, .. }
        | ExprKind::Pow { base: inner, .. }
        | ExprKind::Unary { expr: inner, .. }
        | ExprKind::OwnedAll { owner: inner, .. }
        | ExprKind::FieldAccess { target: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. } => walk_scoped(inner, vars, ctx, on_node),
        ExprKind::Tuple(items) | ExprKind::ListLit(items) | ExprKind::SetLit(items) => {
            for item in items {
                walk_scoped(item, vars, ctx, on_node);
            }
        }
        ExprKind::Call { callee, args } => {
            walk_scoped(callee, vars, ctx, on_node);
            for a in args {
                walk_scoped(a, vars, ctx, on_node);
            }
        }
        ExprKind::Index { target, index } => {
            walk_scoped(target, vars, ctx, on_node);
            walk_scoped(index, vars, ctx, on_node);
        }
        ExprKind::Binary { lhs, rhs, .. } => {
            walk_scoped(lhs, vars, ctx, on_node);
            walk_scoped(rhs, vars, ctx, on_node);
        }
        ExprKind::Let { name, value, body } => {
            walk_scoped(value, vars, ctx, on_node);
            let saved = vars.get(name).cloned();
            if let Some(vt) = infer_type(value, vars, ctx) {
                vars.insert(name.clone(), vt);
            }
            walk_scoped(body, vars, ctx, on_node);
            restore_var(vars, name, saved);
        }
        ExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            walk_scoped(cond, vars, ctx, on_node);
            walk_scoped(then_branch, vars, ctx, on_node);
            walk_scoped(else_branch, vars, ctx, on_node);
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
            walk_scoped(iter, vars, ctx, on_node);
            let saved = vars.get(var).cloned();
            if let Some(ResolvedType::List(t) | ResolvedType::Set(t)) = infer_type(iter, vars, ctx)
            {
                vars.insert(var.clone(), *t);
            }
            if let Some(flt) = filter {
                walk_scoped(flt, vars, ctx, on_node);
            }
            walk_scoped(elem, vars, ctx, on_node);
            restore_var(vars, var, saved);
        }
        ExprKind::Match { scrutinee, arms } => {
            walk_scoped(scrutinee, vars, ctx, on_node);
            let scr_ty = infer_type(scrutinee, vars, ctx);
            for arm in arms {
                let mut bound = Vec::new();
                collect_pattern_vars(&arm.pattern, scr_ty.as_ref(), &mut bound);
                let mut saved = Vec::new();
                for (k, t) in bound {
                    saved.push((k.clone(), vars.get(&k).cloned()));
                    if let Some(ty) = t {
                        vars.insert(k, ty);
                    }
                }
                walk_scoped(&arm.body, vars, ctx, on_node);
                for (k, prev) in saved {
                    restore_var(vars, &k, prev);
                }
            }
        }
        ExprKind::Quant {
            var, domain, body, ..
        } => {
            let elem_ty = match domain {
                QuantDomain::Collection(col) => {
                    walk_scoped(col, vars, ctx, on_node);
                    match infer_type(col, vars, ctx) {
                        Some(ResolvedType::Set(t) | ResolvedType::List(t)) => Some(*t),
                        _ => None,
                    }
                }
                QuantDomain::Type(ty) => resolve_type_in_schemas(
                    ty,
                    ctx.using_schemas,
                    ctx.catalog,
                    &HashMap::new(),
                    false,
                    &[],
                )
                .ok(),
            };
            let saved = vars.get(var).cloned();
            if let Some(t) = elem_ty {
                vars.insert(var.clone(), t);
            }
            walk_scoped(body, vars, ctx, on_node);
            restore_var(vars, var, saved);
        }
        _ => {}
    }
}

fn resolve_view_qname(dref: &DeclRef, ctx: &WalkCtx<'_>) -> Option<String> {
    let m = ctx.laws.modules.get(ctx.module_name)?;
    let (mod_name, name) = match &dref.module {
        Some(alias_or_mod) => {
            let target = m
                .uses
                .iter()
                .find(|u| u.alias.as_deref() == Some(alias_or_mod.as_str()))
                .map(|u| u.target.as_str())
                .unwrap_or(alias_or_mod.as_str());
            (target, dref.name.as_str())
        }
        None => (ctx.module_name, dref.name.as_str()),
    };
    let q = format!("{mod_name}.{name}");
    if ctx
        .laws
        .modules
        .get(mod_name)
        .is_some_and(|lm| lm.views.contains_key(&q))
    {
        return Some(q);
    }
    for u in &m.uses {
        if u.alias.is_none() {
            let cand = format!("{}.{name}", u.target);
            if ctx
                .laws
                .modules
                .get(&u.target)
                .is_some_and(|lm| lm.views.contains_key(&cand))
            {
                return Some(cand);
            }
        }
    }
    None
}

fn infer_type(
    expr: &Expr,
    vars: &HashMap<String, ResolvedType>,
    ctx: &WalkCtx<'_>,
) -> Option<ResolvedType> {
    match &expr.kind {
        ExprKind::Unit => Some(ResolvedType::Unit),
        ExprKind::Bool(_) => Some(ResolvedType::Bool),
        ExprKind::String(_) => Some(ResolvedType::Text),
        ExprKind::Int(_) => Some(ResolvedType::Z),
        ExprKind::Rat { .. } => Some(ResolvedType::Q),
        ExprKind::Fp(fp) => Some(ResolvedType::Fp(fp.modulus.clone())),
        ExprKind::Var(v) => vars.get(v).cloned().or_else(|| {
            view_ret_ty(
                &DeclRef {
                    module: None,
                    name: v.clone(),
                    span: expr.span,
                },
                ctx,
            )
        }),
        ExprKind::QualDecl(dref) => view_ret_ty(dref, ctx),
        ExprKind::Ctor(tr) => {
            if let Ok(q) = resolve_type_ref_in_schemas(tr, ctx.using_schemas, ctx.catalog, &[])
                && ctx.catalog.data_types.contains_key(&q)
            {
                return Some(ResolvedType::Data(q));
            }
            if tr.segments.len() >= 2 {
                let data_tr = archsig_lang::ast::types::TypeRef {
                    segments: tr.segments[..tr.segments.len() - 1].to_vec(),
                    span: tr.span,
                };
                if let Ok(q) =
                    resolve_type_ref_in_schemas(&data_tr, ctx.using_schemas, ctx.catalog, &[])
                {
                    return Some(ResolvedType::Data(q));
                }
            }
            None
        }
        ExprKind::Annotated { ty, .. } => resolve_type_in_schemas(
            ty,
            ctx.using_schemas,
            ctx.catalog,
            &HashMap::new(),
            false,
            &[],
        )
        .ok(),
        ExprKind::Some(inner) => {
            infer_type(inner, vars, ctx).map(|t| ResolvedType::Option(Box::new(t)))
        }
        ExprKind::Tuple(items) => items
            .iter()
            .map(|e| infer_type(e, vars, ctx))
            .collect::<Option<Vec<_>>>()
            .map(ResolvedType::Tuple),
        ExprKind::TupleIndex { target, index } => match infer_type(target, vars, ctx)? {
            ResolvedType::Tuple(ts) => ts.get(*index).cloned(),
            _ => None,
        },
        ExprKind::FieldAccess { target, field, .. } => {
            field_result_type(&infer_type(target, vars, ctx)?, field, ctx.catalog)
        }
        ExprKind::Call { callee, .. } => match &callee.kind {
            ExprKind::Var(v) => match vars.get(v) {
                Some(ResolvedType::Fn { ret, .. }) => Some((**ret).clone()),
                _ => view_ret_ty(
                    &DeclRef {
                        module: None,
                        name: v.clone(),
                        span: callee.span,
                    },
                    ctx,
                ),
            },
            ExprKind::QualDecl(dref) => view_ret_ty(dref, ctx),
            _ => match infer_type(callee, vars, ctx)? {
                ResolvedType::Fn { ret, .. } => Some(*ret),
                _ => None,
            },
        },
        ExprKind::Index { target, .. } => match infer_type(target, vars, ctx)? {
            ResolvedType::List(t) | ResolvedType::Map(_, t) => Some(*t),
            _ => None,
        },
        ExprKind::Let { name, value, body } => {
            let mut sub = vars.clone();
            if let Some(vt) = infer_type(value, vars, ctx) {
                sub.insert(name.clone(), vt);
            }
            infer_type(body, &sub, ctx)
        }
        ExprKind::If { then_branch, .. } => infer_type(then_branch, vars, ctx),
        ExprKind::ListLit(items) | ExprKind::SetLit(items) => {
            let elem = items.first().and_then(|e| infer_type(e, vars, ctx))?;
            if matches!(expr.kind, ExprKind::ListLit(_)) {
                Some(ResolvedType::List(Box::new(elem)))
            } else {
                Some(ResolvedType::Set(Box::new(elem)))
            }
        }
        ExprKind::ListComp {
            elem, var, iter, ..
        }
        | ExprKind::SetComp {
            elem, var, iter, ..
        } => {
            let mut sub = vars.clone();
            if let Some(ResolvedType::List(t) | ResolvedType::Set(t)) = infer_type(iter, vars, ctx)
            {
                sub.insert(var.clone(), *t);
            }
            let et = infer_type(elem, &sub, ctx)?;
            if matches!(expr.kind, ExprKind::ListComp { .. }) {
                Some(ResolvedType::List(Box::new(et)))
            } else {
                Some(ResolvedType::Set(Box::new(et)))
            }
        }
        ExprKind::OwnedAll { target, .. } => {
            let q =
                resolve_type_ref_in_schemas(target, ctx.using_schemas, ctx.catalog, &[]).ok()?;
            Some(ResolvedType::Set(Box::new(ResolvedType::Owned {
                target: q,
                owner: "_".to_owned(),
            })))
        }
        ExprKind::Count(_) | ExprKind::Sum(_) | ExprKind::Rem { .. } => Some(ResolvedType::Z),
        ExprKind::Pow { base, .. } | ExprKind::Unary { expr: base, .. } => {
            infer_type(base, vars, ctx)
        }
        ExprKind::Binary { op, lhs, rhs } => match op {
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul => {
                match (infer_type(lhs, vars, ctx), infer_type(rhs, vars, ctx)) {
                    (Some(ResolvedType::Q), _) | (_, Some(ResolvedType::Q)) => {
                        Some(ResolvedType::Q)
                    }
                    (Some(t), _) | (_, Some(t)) => Some(t),
                    _ => None,
                }
            }
            _ => Some(ResolvedType::Bool),
        },
        ExprKind::Quant { .. } => Some(ResolvedType::Bool),
        ExprKind::None | ExprKind::Match { .. } => None,
    }
}

fn view_ret_ty(dref: &DeclRef, ctx: &WalkCtx<'_>) -> Option<ResolvedType> {
    let q = resolve_view_qname(dref, ctx)?;
    let mod_name = q.split('.').next()?;
    ctx.laws
        .modules
        .get(mod_name)?
        .views
        .get(&q)
        .map(|v| v.ret_ty.clone())
}

fn field_result_type(
    target_ty: &ResolvedType,
    field: &str,
    catalog: &CheckedSchemaCatalog,
) -> Option<ResolvedType> {
    let q = target_type_qname(target_ty)?;
    if let Some(ent) = catalog.entities.get(&q) {
        return ent
            .fields
            .iter()
            .find(|f| f.name == field)
            .map(|f| f.ty.clone());
    }
    if let Some(arr) = catalog.arrows.get(&q) {
        if field == "from" {
            return Some(ResolvedType::Ref(arr.from_entity.clone()));
        }
        if field == "to" {
            return Some(ResolvedType::Ref(arr.to_entity.clone()));
        }
        return arr
            .fields
            .iter()
            .find(|f| f.name == field)
            .map(|f| f.ty.clone());
    }
    None
}

fn target_type_qname(ty: &ResolvedType) -> Option<String> {
    match ty {
        ResolvedType::Entity(q)
        | ResolvedType::Ref(q)
        | ResolvedType::Owned { target: q, .. }
        | ResolvedType::Arrow(q) => Some(q.clone()),
        _ => None,
    }
}

fn collect_pattern_vars(
    pat: &Pattern,
    ty: Option<&ResolvedType>,
    out: &mut Vec<(String, Option<ResolvedType>)>,
) {
    match &pat.kind {
        PatternKind::Var(v) => out.push((v.clone(), ty.cloned())),
        PatternKind::Some(inner) => {
            let sub = match ty {
                Some(ResolvedType::Option(t)) => Some(t.as_ref()),
                _ => None,
            };
            collect_pattern_vars(inner, sub, out);
        }
        PatternKind::Tuple(items) => {
            for (idx, item) in items.iter().enumerate() {
                let sub = match ty {
                    Some(ResolvedType::Tuple(ts)) => ts.get(idx),
                    _ => None,
                };
                collect_pattern_vars(item, sub, out);
            }
        }
        PatternKind::Ctor { args, .. } => {
            for a in args {
                collect_pattern_vars(a, None, out);
            }
        }
        _ => {}
    }
}

fn restore_var(vars: &mut HashMap<String, ResolvedType>, name: &str, prev: Option<ResolvedType>) {
    match prev {
        Some(t) => {
            vars.insert(name.to_owned(), t);
        }
        None => {
            vars.remove(name);
        }
    }
}

/// 式の代数的・論理的複雑度を `ExprClass`（7 分類）へ判定する。
pub fn classify_expr_class(
    exprs: &[&Expr],
    init_vars: &[(String, ResolvedType)],
    module_name: &str,
    using_schemas: &[String],
    laws: &CheckedLawCatalog,
    catalog: &CheckedSchemaCatalog,
) -> ExprClass {
    let mut stats = ClassStats::default();
    let mut visited_views = HashSet::new();
    let mut vars: HashMap<String, ResolvedType> = init_vars.iter().cloned().collect();
    let ctx = WalkCtx {
        module_name,
        using_schemas,
        laws,
        catalog,
    };
    for &expr in exprs {
        analyze_expr_scoped(expr, &mut vars, &ctx, &mut stats, &mut visited_views);
    }
    let has_z =
        stats.has_typed_z || (stats.has_int_lit && !stats.has_q && stats.fp_moduli.is_empty());
    if stats.has_nonpoly || stats.has_quant {
        return ExprClass::General;
    }
    let ring_count = usize::from(has_z) + usize::from(stats.has_q) + stats.fp_moduli.len();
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
    if stats.has_q {
        if stats.has_strict_ineq || stats.has_num_neq_or_in {
            return ExprClass::General;
        }
        return if stats.has_ineq {
            ExprClass::RationalHalfspace
        } else {
            ExprClass::AffineQ
        };
    }
    if let Some(p) = stats.fp_moduli.iter().next() {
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
    has_typed_z: bool,
    has_int_lit: bool,
    has_q: bool,
    fp_moduli: BTreeSet<BigUint>,
    has_ineq: bool,
    has_strict_ineq: bool,
    has_num_neq_or_in: bool,
    is_nonlinear: bool,
    has_quant: bool,
    has_nonpoly: bool,
}

impl ClassStats {
    fn record_ty(&mut self, ty: &ResolvedType) {
        match ty {
            ResolvedType::Z => self.has_typed_z = true,
            ResolvedType::Q => self.has_q = true,
            ResolvedType::Fp(p) => {
                self.fp_moduli.insert(p.clone());
            }
            _ => {}
        }
    }
}

fn contains_runtime_value(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Unit
        | ExprKind::Bool(_)
        | ExprKind::String(_)
        | ExprKind::Int(_)
        | ExprKind::Rat { .. }
        | ExprKind::Fp(_)
        | ExprKind::None
        | ExprKind::Ctor(_) => false,
        ExprKind::Some(inner)
        | ExprKind::Annotated { expr: inner, .. }
        | ExprKind::Pow { base: inner, .. }
        | ExprKind::Unary { expr: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. } => contains_runtime_value(inner),
        ExprKind::Binary { lhs, rhs, .. } => {
            contains_runtime_value(lhs) || contains_runtime_value(rhs)
        }
        ExprKind::Call { callee, args } => {
            contains_runtime_value(callee) || args.iter().any(contains_runtime_value)
        }
        ExprKind::Tuple(args) => args.iter().any(contains_runtime_value),
        _ => true,
    }
}

fn is_num_or_unknown(ty: &Option<ResolvedType>) -> bool {
    matches!(
        ty,
        None | Some(ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_))
    )
}

fn analyze_expr_scoped(
    expr: &Expr,
    vars: &mut HashMap<String, ResolvedType>,
    ctx: &WalkCtx<'_>,
    stats: &mut ClassStats,
    visited_views: &mut HashSet<String>,
) {
    let mut called_views = Vec::new();
    walk_scoped(expr, vars, ctx, &mut |e, cur_vars, c| {
        if matches!(
            e.kind,
            ExprKind::Var(_)
                | ExprKind::FieldAccess { .. }
                | ExprKind::Call { .. }
                | ExprKind::QualDecl(_)
                | ExprKind::Annotated { .. }
                | ExprKind::Index { .. }
                | ExprKind::TupleIndex { .. }
        ) && let Some(ty) = infer_type(e, cur_vars, c)
        {
            stats.record_ty(&ty);
        }
        match &e.kind {
            ExprKind::Int(_) => stats.has_int_lit = true,
            ExprKind::Rat { .. } => stats.has_q = true,
            ExprKind::Fp(fp) => {
                stats.fp_moduli.insert(fp.modulus.clone());
            }
            ExprKind::Var(name) if !cur_vars.contains_key(name) => {
                let dref = DeclRef {
                    module: None,
                    name: name.clone(),
                    span: e.span,
                };
                if let Some(q) = resolve_view_qname(&dref, c) {
                    called_views.push(q);
                }
            }
            ExprKind::QualDecl(dref) => {
                if let Some(q) = resolve_view_qname(dref, c) {
                    called_views.push(q);
                }
            }
            ExprKind::Count(_)
            | ExprKind::Sum(_)
            | ExprKind::Rem { .. }
            | ExprKind::ListComp { .. }
            | ExprKind::SetComp { .. } => stats.has_nonpoly = true,
            ExprKind::Pow { base, exp } if *exp > 1 && contains_runtime_value(base) => {
                stats.is_nonlinear = true;
            }
            ExprKind::Binary { op, lhs, rhs } => match op {
                BinaryOp::Lt | BinaryOp::Gt => {
                    stats.has_ineq = true;
                    stats.has_strict_ineq = true;
                }
                BinaryOp::LtEq | BinaryOp::GtEq => stats.has_ineq = true,
                BinaryOp::NotEq => {
                    let lty = infer_type(lhs, cur_vars, c);
                    let rty = infer_type(rhs, cur_vars, c);
                    if is_num_or_unknown(&lty) || is_num_or_unknown(&rty) {
                        stats.has_num_neq_or_in = true;
                    }
                }
                BinaryOp::In => {
                    let lty = infer_type(lhs, cur_vars, c);
                    if is_num_or_unknown(&lty) {
                        stats.has_num_neq_or_in = true;
                    }
                }
                BinaryOp::Mul if contains_runtime_value(lhs) && contains_runtime_value(rhs) => {
                    stats.is_nonlinear = true;
                }
                _ => {}
            },
            ExprKind::Quant { .. } => stats.has_quant = true,
            _ => {}
        }
    });
    for vq in called_views {
        if !visited_views.insert(vq.clone()) {
            continue;
        }
        if let Some(mod_name) = vq.split('.').next()
            && let Some(lm) = ctx.laws.modules.get(mod_name)
            && let Some(v) = lm.views.get(&vq)
        {
            let mut sub_vars: HashMap<String, ResolvedType> = v
                .params
                .iter()
                .map(|p| (p.name.clone(), p.ty.clone()))
                .collect();
            let sub_ctx = WalkCtx {
                module_name: mod_name,
                using_schemas: &lm.using_schemas,
                laws: ctx.laws,
                catalog: ctx.catalog,
            };
            analyze_expr_scoped(
                &v.raw_ast.body,
                &mut sub_vars,
                &sub_ctx,
                stats,
                visited_views,
            );
        }
    }
}

/// `Operation` の状態遷移クラス分類（`computations.md §1`）。
pub fn classify_operation_class(
    op: &OperationDecl,
    params: &[(String, ResolvedType)],
    module_name: &str,
    using_schemas: &[String],
    laws: &CheckedLawCatalog,
    catalog: &CheckedSchemaCatalog,
) -> OperationClass {
    if op.when_expr.is_some() {
        return OperationClass::GuardedTransition;
    }
    let mut mutated_targets = BTreeSet::new();
    let mut all_finite = true;
    let pmap: HashMap<&str, &ResolvedType> = params.iter().map(|(n, t)| (n.as_str(), t)).collect();
    for pa in &op.post_assigns {
        if let Some(&ty) = pmap.get(pa.target.as_str()) {
            if let Some(tq) = target_type_qname(ty) {
                mutated_targets.insert(tq);
            }
            if let Some(fty) = field_result_type(ty, &pa.field, catalog)
                && !is_finite_type(&fty, catalog)
            {
                all_finite = false;
            }
        }
    }
    let per_assign_classes: Vec<ExprClass> = op
        .post_assigns
        .iter()
        .map(|p| {
            classify_expr_class(
                &[&p.value],
                params,
                module_name,
                using_schemas,
                laws,
                catalog,
            )
        })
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

/// `DeclRef` を完全修飾宣言名へ解決する補助（`fix` / `preserve` / `via` 用）。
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

pub fn collect_change_fields(
    ch: &ChangeDecl,
    params: &[(String, ResolvedType)],
    module_name: &str,
    using_schemas: &[String],
    laws: &CheckedLawCatalog,
    catalog: &CheckedSchemaCatalog,
) -> BTreeSet<(String, String)> {
    let mut fields = BTreeSet::new();
    let pmap: HashMap<&str, &ResolvedType> = params.iter().map(|(n, t)| (n.as_str(), t)).collect();
    for cl in &ch.clauses {
        match cl {
            ChangeClause::Allow {
                target,
                field,
                value,
                ..
            } => {
                if let Some(&ty) = pmap.get(target.as_str())
                    && let Some(tq) = target_type_qname(ty)
                {
                    fields.insert((tq, field.clone()));
                }
                fields.extend(
                    collect_expr_refs(value, params, module_name, using_schemas, laws, catalog)
                        .type_fields,
                );
            }
            ChangeClause::Fix { target, .. } => {
                if let archsig_lang::ast::law::FixTarget::Field { target, field } = target
                    && let Some(&ty) = pmap.get(target.as_str())
                    && let Some(tq) = target_type_qname(ty)
                {
                    fields.insert((tq, field.clone()));
                }
            }
            ChangeClause::ObserveCost { expr, .. }
            | ChangeClause::Goal { expr, .. }
            | ChangeClause::Invertible { expr, .. } => {
                fields.extend(
                    collect_expr_refs(expr, params, module_name, using_schemas, laws, catalog)
                        .type_fields,
                );
            }
        }
    }
    if let Some(w) = &ch.when_expr {
        fields.extend(
            collect_expr_refs(w, params, module_name, using_schemas, laws, catalog).type_fields,
        );
    }
    fields
}

pub fn collect_view_refs(
    view: &ViewDecl,
    params: &[(String, ResolvedType)],
    module_name: &str,
    using_schemas: &[String],
    laws: &CheckedLawCatalog,
    catalog: &CheckedSchemaCatalog,
) -> ExprRefs {
    collect_expr_refs(
        &view.body,
        params,
        module_name,
        using_schemas,
        laws,
        catalog,
    )
}
