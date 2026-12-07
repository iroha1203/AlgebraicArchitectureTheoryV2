//! Typed cross-entity invariant support analysis and connected-component subject collection.

use crate::plan_obs_interp_lower::resolve_entity_type_name;
use archsig_eval::overlay::SnapshotOverlay;
use archsig_ir::model::{FieldState, IrSnapshot, IrSubject, IrValue, IrView};
use archsig_ir::{IrInvariant, UnifiedIr};
use archsig_lang::ast::expr::{BinaryOp, Expr, ExprKind, Pattern, PatternKind, QuantDomain};
use archsig_lang::ast::types::{PrimitiveType, TypeExpr, TypeExprKind, TypeRef};
use archsig_lang::check::schema::ResolvedType;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[derive(Clone, Debug, Default)]
pub(crate) struct InvSupportInfo {
    pub support_fields: BTreeSet<(String, String)>,
    pub has_quant: bool,
    pub quant_domain_entities: BTreeSet<String>,
}

pub(crate) fn entity_matches_qname(subj_tq: &str, target_ent: &str) -> bool {
    target_ent == subj_tq || subj_tq.ends_with(&format!(".{target_ent}"))
}

pub(crate) fn subject_matches_inv(subj: &IrSubject, inv: &IrInvariant) -> bool {
    if inv.entity_params.len() == 1 {
        return resolve_entity_type_name(&inv.entity_params[0].1)
            .is_some_and(|param_tq| entity_matches_qname(&subj.type_qname, param_tq));
    }
    inv.support_fields
        .iter()
        .any(|(ent, _)| entity_matches_qname(&subj.type_qname, ent))
}

pub(crate) fn field_matches_support_set(
    subj: &IrSubject,
    fname: &str,
    support_fields: &BTreeSet<(String, String)>,
) -> bool {
    support_fields
        .iter()
        .any(|(ent, fld)| fld == fname && entity_matches_qname(&subj.type_qname, ent))
}

pub(crate) fn analyze_invariant_support(
    ir: &UnifiedIr,
    using_schemas: &[String],
    inv: &IrInvariant,
) -> InvSupportInfo {
    let mut info = InvSupportInfo {
        support_fields: inv.support_fields.clone(),
        has_quant: false,
        quant_domain_entities: BTreeSet::new(),
    };
    let mut vars = BTreeMap::new();
    for (name, ty) in &inv.entity_params {
        vars.insert(name.clone(), ty.clone());
    }
    for (name, ty) in &inv.scalar_params {
        vars.insert(name.clone(), ty.clone());
    }
    let mut visited_views = BTreeSet::new();
    let mut vctx = SupportWalkCtx {
        ir,
        using_schemas,
        visited_views: &mut visited_views,
        info: &mut info,
    };
    visit_expr(&mut vctx, &inv.module, &inv.raw_ast.body, &mut vars);
    if let Some(w) = &inv.raw_ast.when_expr {
        visit_expr(&mut vctx, &inv.module, w, &mut vars);
    }
    info
}

struct SupportWalkCtx<'a> {
    ir: &'a UnifiedIr,
    using_schemas: &'a [String],
    visited_views: &'a mut BTreeSet<String>,
    info: &'a mut InvSupportInfo,
}

fn resolve_entity_or_data_qname(
    ir: &UnifiedIr,
    using_schemas: &[String],
    tr: &TypeRef,
    include_data: bool,
) -> Option<String> {
    let raw = tr.segments.join(".");
    let has_key = |cand: &str| -> bool {
        ir.object_model.entities.contains_key(cand)
            || ir.object_model.arrows.contains_key(cand)
            || (include_data && ir.object_model.data_types.contains_key(cand))
    };
    if has_key(&raw) {
        return Some(raw);
    }
    for sch in using_schemas {
        let cand = format!("{sch}.{raw}");
        if has_key(&cand) {
            return Some(cand);
        }
    }
    let suffix = format!(".{raw}");
    let mut matches: BTreeSet<&String> = BTreeSet::new();
    for k in ir
        .object_model
        .entities
        .keys()
        .chain(ir.object_model.arrows.keys())
    {
        if k.ends_with(&suffix) {
            matches.insert(k);
        }
    }
    if include_data {
        for k in ir.object_model.data_types.keys() {
            if k.ends_with(&suffix) {
                matches.insert(k);
            }
        }
    }
    if matches.len() == 1 {
        return matches.into_iter().next().cloned();
    }
    None
}

fn resolve_type_expr_ir(
    ir: &UnifiedIr,
    using_schemas: &[String],
    te: &TypeExpr,
) -> Option<ResolvedType> {
    match &te.kind {
        TypeExprKind::Primitive(p) => Some(match p {
            PrimitiveType::Unit => ResolvedType::Unit,
            PrimitiveType::Bool => ResolvedType::Bool,
            PrimitiveType::Text => ResolvedType::Text,
            PrimitiveType::Z => ResolvedType::Z,
            PrimitiveType::Q => ResolvedType::Q,
            PrimitiveType::Fp(m) => ResolvedType::Fp(m.clone()),
        }),
        TypeExprKind::Ref(tr) => {
            resolve_entity_or_data_qname(ir, using_schemas, tr, false).map(ResolvedType::Ref)
        }
        TypeExprKind::Owned { target, .. } => {
            let q = resolve_entity_or_data_qname(ir, using_schemas, target, false)?;
            Some(ResolvedType::Owned {
                target: q,
                owner: String::new(),
            })
        }
        TypeExprKind::Named(tr) => {
            let q = resolve_entity_or_data_qname(ir, using_schemas, tr, true)?;
            if ir.object_model.arrows.contains_key(&q) {
                Some(ResolvedType::Arrow(q))
            } else if ir.object_model.entities.contains_key(&q) {
                Some(ResolvedType::Entity(q))
            } else {
                Some(ResolvedType::Data(q))
            }
        }
        TypeExprKind::List(inner) => {
            resolve_type_expr_ir(ir, using_schemas, inner).map(|t| ResolvedType::List(Box::new(t)))
        }
        TypeExprKind::Set(inner) => {
            resolve_type_expr_ir(ir, using_schemas, inner).map(|t| ResolvedType::Set(Box::new(t)))
        }
        TypeExprKind::Option(inner) => resolve_type_expr_ir(ir, using_schemas, inner)
            .map(|t| ResolvedType::Option(Box::new(t))),
        TypeExprKind::Tuple(items) => items
            .iter()
            .map(|t| resolve_type_expr_ir(ir, using_schemas, t))
            .collect::<Option<Vec<_>>>()
            .map(ResolvedType::Tuple),
        TypeExprKind::Map(k, v) => Some(ResolvedType::Map(
            Box::new(resolve_type_expr_ir(ir, using_schemas, k)?),
            Box::new(resolve_type_expr_ir(ir, using_schemas, v)?),
        )),
        TypeExprKind::Fn { params, ret } => Some(ResolvedType::Fn {
            params: params
                .iter()
                .map(|t| resolve_type_expr_ir(ir, using_schemas, t))
                .collect::<Option<Vec<_>>>()?,
            ret: Box::new(resolve_type_expr_ir(ir, using_schemas, ret)?),
        }),
    }
}

fn resolve_view_ir<'a>(
    ir: &'a UnifiedIr,
    module_name: &str,
    qual: Option<&str>,
    name: &str,
) -> Option<&'a IrView> {
    if let Some(q) = qual {
        if let Some(v) = ir.visibility_cover.views.get(&format!("{q}.{name}")) {
            return Some(v);
        }
    } else if let Some(v) = ir
        .visibility_cover
        .views
        .get(&format!("{module_name}.{name}"))
    {
        return Some(v);
    }
    let mut matched: Vec<&IrView> = ir
        .visibility_cover
        .views
        .values()
        .filter(|v| v.name == name)
        .collect();
    if matched.len() == 1 {
        matched.pop()
    } else {
        None
    }
}

fn field_ty_in_ir(ir: &UnifiedIr, target_ty: &ResolvedType, field: &str) -> Option<ResolvedType> {
    let q = resolve_entity_type_name(target_ty)?;
    if let Some(ent) = ir.object_model.entities.get(q) {
        return ent
            .fields
            .iter()
            .find(|f| f.name == field)
            .map(|f| f.ty.clone());
    }
    if let Some(arr) = ir.object_model.arrows.get(q) {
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

fn infer_expr_ty(
    ir: &UnifiedIr,
    module_name: &str,
    using_schemas: &[String],
    expr: &Expr,
    vars: &BTreeMap<String, ResolvedType>,
) -> Option<ResolvedType> {
    match &expr.kind {
        ExprKind::Unit => Some(ResolvedType::Unit),
        ExprKind::Bool(_) | ExprKind::Quant { .. } => Some(ResolvedType::Bool),
        ExprKind::String(_) => Some(ResolvedType::Text),
        ExprKind::Int(_) | ExprKind::Count(_) | ExprKind::Sum(_) | ExprKind::Rem { .. } => {
            Some(ResolvedType::Z)
        }
        ExprKind::Rat { .. } => Some(ResolvedType::Q),
        ExprKind::Fp(fp) => Some(ResolvedType::Fp(fp.modulus.clone())),
        ExprKind::Var(v) => vars
            .get(v)
            .cloned()
            .or_else(|| resolve_view_ir(ir, module_name, None, v).map(|vw| vw.ret_ty.clone())),
        ExprKind::QualDecl(dr) => resolve_view_ir(ir, module_name, dr.module.as_deref(), &dr.name)
            .map(|vw| vw.ret_ty.clone()),
        ExprKind::Annotated { ty, .. } => resolve_type_expr_ir(ir, using_schemas, ty),
        ExprKind::Some(inner) => infer_expr_ty(ir, module_name, using_schemas, inner, vars)
            .map(|t| ResolvedType::Option(Box::new(t))),
        ExprKind::Tuple(items) => items
            .iter()
            .map(|it| infer_expr_ty(ir, module_name, using_schemas, it, vars))
            .collect::<Option<Vec<_>>>()
            .map(ResolvedType::Tuple),
        ExprKind::TupleIndex { target, index } => {
            match infer_expr_ty(ir, module_name, using_schemas, target, vars)? {
                ResolvedType::Tuple(ts) => ts.get(*index).cloned(),
                _ => None,
            }
        }
        ExprKind::FieldAccess { target, field, .. } => {
            let tt = infer_expr_ty(ir, module_name, using_schemas, target, vars)?;
            field_ty_in_ir(ir, &tt, field)
        }
        ExprKind::Call { callee, .. } => {
            if let Some(vw) = match &callee.kind {
                ExprKind::Var(v) if !vars.contains_key(v) => {
                    resolve_view_ir(ir, module_name, None, v)
                }
                ExprKind::QualDecl(dr) => {
                    resolve_view_ir(ir, module_name, dr.module.as_deref(), &dr.name)
                }
                _ => None,
            } {
                return Some(vw.ret_ty.clone());
            }
            match infer_expr_ty(ir, module_name, using_schemas, callee, vars)? {
                ResolvedType::Fn { ret, .. } => Some(*ret),
                _ => None,
            }
        }
        ExprKind::Index { target, .. } => {
            match infer_expr_ty(ir, module_name, using_schemas, target, vars)? {
                ResolvedType::List(t) | ResolvedType::Map(_, t) => Some(*t),
                _ => None,
            }
        }
        ExprKind::Let { name, value, body } => {
            let mut sub = vars.clone();
            if let Some(vt) = infer_expr_ty(ir, module_name, using_schemas, value, vars) {
                sub.insert(name.clone(), vt);
            }
            infer_expr_ty(ir, module_name, using_schemas, body, &sub)
        }
        ExprKind::If {
            then_branch,
            else_branch,
            ..
        } => infer_expr_ty(ir, module_name, using_schemas, then_branch, vars)
            .or_else(|| infer_expr_ty(ir, module_name, using_schemas, else_branch, vars)),
        ExprKind::ListLit(items) | ExprKind::SetLit(items) => {
            let elem = items
                .first()
                .and_then(|e| infer_expr_ty(ir, module_name, using_schemas, e, vars))?;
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
            if let Some(ResolvedType::List(t) | ResolvedType::Set(t)) =
                infer_expr_ty(ir, module_name, using_schemas, iter, vars)
            {
                sub.insert(var.clone(), *t);
            }
            let et = infer_expr_ty(ir, module_name, using_schemas, elem, &sub)?;
            if matches!(expr.kind, ExprKind::ListComp { .. }) {
                Some(ResolvedType::List(Box::new(et)))
            } else {
                Some(ResolvedType::Set(Box::new(et)))
            }
        }
        ExprKind::OwnedAll { target, .. } => {
            let q = resolve_entity_or_data_qname(ir, using_schemas, target, false)?;
            Some(ResolvedType::Set(Box::new(ResolvedType::Owned {
                target: q,
                owner: String::new(),
            })))
        }
        ExprKind::Pow { base, .. } | ExprKind::Unary { expr: base, .. } => {
            infer_expr_ty(ir, module_name, using_schemas, base, vars)
        }
        ExprKind::Binary { op, lhs, rhs } => match op {
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul => match (
                infer_expr_ty(ir, module_name, using_schemas, lhs, vars),
                infer_expr_ty(ir, module_name, using_schemas, rhs, vars),
            ) {
                (Some(ResolvedType::Q), _) | (_, Some(ResolvedType::Q)) => Some(ResolvedType::Q),
                (Some(t), _) | (_, Some(t)) => Some(t),
                _ => None,
            },
            _ => Some(ResolvedType::Bool),
        },
        ExprKind::Match { scrutinee, arms } => {
            let scr_ty = infer_expr_ty(ir, module_name, using_schemas, scrutinee, vars);
            for arm in arms {
                let mut bound = Vec::new();
                collect_pattern_vars(&arm.pattern, scr_ty.as_ref(), &mut bound);
                let mut sub = vars.clone();
                for (k, t) in bound {
                    if let Some(ty) = t {
                        sub.insert(k, ty);
                    }
                }
                if let Some(ty) = infer_expr_ty(ir, module_name, using_schemas, &arm.body, &sub) {
                    return Some(ty);
                }
            }
            None
        }
        ExprKind::Ctor(_) | ExprKind::None => None,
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

fn restore_var(vars: &mut BTreeMap<String, ResolvedType>, name: &str, prev: Option<ResolvedType>) {
    match prev {
        Some(t) => {
            vars.insert(name.to_owned(), t);
        }
        None => {
            vars.remove(name);
        }
    }
}

fn visit_view_if_new(vctx: &mut SupportWalkCtx<'_>, vw: &IrView) {
    if !vctx.visited_views.insert(vw.qname.clone()) {
        return;
    }
    let mut sub_vars = BTreeMap::new();
    for (p, pty) in &vw.params {
        sub_vars.insert(p.clone(), pty.clone());
    }
    visit_expr(vctx, &vw.module, &vw.raw_ast.body, &mut sub_vars);
}

fn visit_expr(
    vctx: &mut SupportWalkCtx<'_>,
    module_name: &str,
    expr: &Expr,
    vars: &mut BTreeMap<String, ResolvedType>,
) {
    match &expr.kind {
        ExprKind::Unit
        | ExprKind::Bool(_)
        | ExprKind::String(_)
        | ExprKind::Int(_)
        | ExprKind::Rat { .. }
        | ExprKind::Fp(_)
        | ExprKind::None
        | ExprKind::Ctor(_) => {}
        ExprKind::Var(name) => {
            if !vars.contains_key(name)
                && let Some(vw) = resolve_view_ir(vctx.ir, module_name, None, name)
            {
                visit_view_if_new(vctx, vw);
            }
        }
        ExprKind::QualDecl(dr) => {
            if let Some(vw) = resolve_view_ir(vctx.ir, module_name, dr.module.as_deref(), &dr.name)
            {
                visit_view_if_new(vctx, vw);
            }
        }
        ExprKind::FieldAccess { target, field, .. } => {
            visit_expr(vctx, module_name, target, vars);
            if let Some(tt) = infer_expr_ty(vctx.ir, module_name, vctx.using_schemas, target, vars)
                && let Some(tq) = resolve_entity_type_name(&tt)
            {
                vctx.info
                    .support_fields
                    .insert((tq.to_owned(), field.clone()));
            }
        }
        ExprKind::OwnedAll { owner, .. } => visit_expr(vctx, module_name, owner, vars),
        ExprKind::Some(x)
        | ExprKind::Annotated { expr: x, .. }
        | ExprKind::Count(x)
        | ExprKind::Sum(x)
        | ExprKind::Rem { expr: x, .. }
        | ExprKind::TupleIndex { target: x, .. }
        | ExprKind::Pow { base: x, .. }
        | ExprKind::Unary { expr: x, .. } => visit_expr(vctx, module_name, x, vars),
        ExprKind::Tuple(xs) | ExprKind::ListLit(xs) | ExprKind::SetLit(xs) => {
            for x in xs {
                visit_expr(vctx, module_name, x, vars);
            }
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
            visit_expr(vctx, module_name, iter, vars);
            let saved = vars.get(var).cloned();
            if let Some(ResolvedType::List(t) | ResolvedType::Set(t)) =
                infer_expr_ty(vctx.ir, module_name, vctx.using_schemas, iter, vars)
            {
                vars.insert(var.clone(), *t);
            }
            if let Some(f) = filter {
                visit_expr(vctx, module_name, f, vars);
            }
            visit_expr(vctx, module_name, elem, vars);
            restore_var(vars, var, saved);
        }
        ExprKind::Call { callee, args } => {
            for a in args {
                visit_expr(vctx, module_name, a, vars);
            }
            let view_opt = match &callee.kind {
                ExprKind::Var(name) if !vars.contains_key(name) => {
                    resolve_view_ir(vctx.ir, module_name, None, name)
                }
                ExprKind::QualDecl(dr) => {
                    resolve_view_ir(vctx.ir, module_name, dr.module.as_deref(), &dr.name)
                }
                _ => None,
            };
            if let Some(vw) = view_opt {
                visit_view_if_new(vctx, vw);
            } else {
                visit_expr(vctx, module_name, callee, vars);
            }
        }
        ExprKind::Index { target, index } => {
            visit_expr(vctx, module_name, target, vars);
            visit_expr(vctx, module_name, index, vars);
        }
        ExprKind::Binary { lhs, rhs, .. } => {
            visit_expr(vctx, module_name, lhs, vars);
            visit_expr(vctx, module_name, rhs, vars);
        }
        ExprKind::Let { name, value, body } => {
            visit_expr(vctx, module_name, value, vars);
            let saved = vars.get(name).cloned();
            if let Some(vt) = infer_expr_ty(vctx.ir, module_name, vctx.using_schemas, value, vars) {
                vars.insert(name.clone(), vt);
            }
            visit_expr(vctx, module_name, body, vars);
            restore_var(vars, name, saved);
        }
        ExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            visit_expr(vctx, module_name, cond, vars);
            visit_expr(vctx, module_name, then_branch, vars);
            visit_expr(vctx, module_name, else_branch, vars);
        }
        ExprKind::Match { scrutinee, arms } => {
            visit_expr(vctx, module_name, scrutinee, vars);
            let scr_ty = infer_expr_ty(vctx.ir, module_name, vctx.using_schemas, scrutinee, vars);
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
                visit_expr(vctx, module_name, &arm.body, vars);
                for (k, prev) in saved {
                    restore_var(vars, &k, prev);
                }
            }
        }
        ExprKind::Quant {
            var, domain, body, ..
        } => {
            vctx.info.has_quant = true;
            let elem_ty = match domain {
                QuantDomain::Type(te) => {
                    let resolved = resolve_type_expr_ir(vctx.ir, vctx.using_schemas, te);
                    if let Some(rt) = &resolved
                        && let Some(eq) = resolve_entity_type_name(rt)
                    {
                        vctx.info.quant_domain_entities.insert(eq.to_owned());
                    }
                    resolved
                }
                QuantDomain::Collection(col) => {
                    visit_expr(vctx, module_name, col, vars);
                    match infer_expr_ty(vctx.ir, module_name, vctx.using_schemas, col, vars) {
                        Some(ResolvedType::List(t) | ResolvedType::Set(t)) => Some(*t),
                        _ => None,
                    }
                }
            };
            let saved = vars.get(var).cloned();
            if let Some(t) = elem_ty {
                vars.insert(var.clone(), t);
            }
            visit_expr(vctx, module_name, body, vars);
            restore_var(vars, var, saved);
        }
    }
}

fn extract_subject_refs_from_value(val: &IrValue, snap_id: &str, out: &mut VecDeque<String>) {
    match val {
        IrValue::SubjectRef { snapshot, subject } if snapshot == snap_id => {
            out.push_back(subject.clone());
        }
        IrValue::Some(inner) => extract_subject_refs_from_value(inner, snap_id, out),
        IrValue::Tuple(items) | IrValue::List(items) | IrValue::Set(items) => {
            for item in items {
                extract_subject_refs_from_value(item, snap_id, out);
            }
        }
        IrValue::Map(entries) => {
            for (k, v) in entries {
                extract_subject_refs_from_value(k, snap_id, out);
                extract_subject_refs_from_value(v, snap_id, out);
            }
        }
        IrValue::Ctor { args, .. } => {
            for arg in args {
                extract_subject_refs_from_value(arg, snap_id, out);
            }
        }
        _ => {}
    }
}

fn subject_eff_refs(
    snap: &IrSnapshot,
    subj_id: &str,
    subj: &IrSubject,
    overlay: Option<&SnapshotOverlay>,
) -> Vec<String> {
    let mut refs = VecDeque::new();
    for (fname, fstate) in &subj.fields {
        let eff_val = overlay
            .and_then(|ov| ov.overrides.get(&(subj_id.to_owned(), fname.clone())))
            .or(match fstate {
                FieldState::Known { value, .. } => Some(value),
                FieldState::Missing { .. } => None,
            });
        if let Some(v) = eff_val {
            extract_subject_refs_from_value(v, &snap.id, &mut refs);
        }
    }
    refs.into_iter().collect()
}

fn reaches_other_root_only(
    snap: &IrSnapshot,
    start_id: &str,
    root_id: &str,
    root_tq: Option<&str>,
    overlay: Option<&SnapshotOverlay>,
) -> bool {
    let Some(rtq) = root_tq else {
        return false;
    };
    let mut seen = BTreeSet::new();
    let mut queue = VecDeque::new();
    queue.push_back(start_id.to_owned());
    let mut found_this_root = false;
    let mut found_other_root = false;

    while let Some(cur_id) = queue.pop_front() {
        if !seen.insert(cur_id.clone()) {
            continue;
        }
        let Some(subj) = snap.subjects.get(&cur_id) else {
            continue;
        };
        if let Some(owner) = &subj.owned_by
            && let Some(owner_subj) = snap.subjects.get(owner)
        {
            if entity_matches_qname(&owner_subj.type_qname, rtq) {
                if owner == root_id {
                    found_this_root = true;
                } else {
                    found_other_root = true;
                }
            } else if !seen.contains(owner) {
                queue.push_back(owner.clone());
            }
        }
        for target in subject_eff_refs(snap, &cur_id, subj, overlay) {
            let Some(target_subj) = snap.subjects.get(&target) else {
                continue;
            };
            if entity_matches_qname(&target_subj.type_qname, rtq) {
                if target == root_id {
                    found_this_root = true;
                } else {
                    found_other_root = true;
                }
            } else if !seen.contains(&target) {
                queue.push_back(target);
            }
        }
    }

    found_other_root && !found_this_root
}

pub(crate) fn collect_subjects_for_1param_inv(
    snap: &IrSnapshot,
    root_id: &str,
    info: &InvSupportInfo,
    overlay: Option<&SnapshotOverlay>,
) -> Vec<String> {
    let root_tq = snap.subjects.get(root_id).map(|s| s.type_qname.as_str());
    let mut rev_edges: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut owned_by_map: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (sid, s) in &snap.subjects {
        if let Some(owner) = &s.owned_by
            && snap.subjects.contains_key(owner)
        {
            owned_by_map
                .entry(owner.clone())
                .or_default()
                .push(sid.clone());
        }
        let is_sibling_root = root_tq.is_some_and(|rtq| entity_matches_qname(&s.type_qname, rtq));
        if is_sibling_root {
            continue;
        }
        if let Some(owner) = &s.owned_by
            && snap.subjects.contains_key(owner)
        {
            rev_edges
                .entry(owner.clone())
                .or_default()
                .push(sid.clone());
        }
        for target in subject_eff_refs(snap, sid, s, overlay) {
            if snap.subjects.contains_key(&target) {
                rev_edges.entry(target).or_default().push(sid.clone());
            }
        }
    }

    // Pass 1: Strict backward subtree BFS from root_id (children + reverse ownership/refs only)
    let mut visited = BTreeSet::new();
    let mut order = Vec::new();
    let mut back_queue = VecDeque::new();
    back_queue.push_back(root_id.to_owned());
    while let Some(cur_id) = back_queue.pop_front() {
        if !visited.insert(cur_id.clone()) {
            continue;
        }
        let Some(subj) = snap.subjects.get(&cur_id) else {
            continue;
        };
        order.push(cur_id.clone());
        for child_id in &subj.children {
            if snap.subjects.contains_key(child_id) && !visited.contains(child_id) {
                back_queue.push_back(child_id.clone());
            }
        }
        if let Some(inc) = rev_edges.get(&cur_id) {
            for src_id in inc {
                if !visited.contains(src_id) {
                    back_queue.push_back(src_id.clone());
                }
            }
        }
    }

    // Pass 2: Unscoped quantified domain entities (excluding subjects reaching only other roots)
    for qent in &info.quant_domain_entities {
        let self_quant = root_tq.is_some_and(|rtq| entity_matches_qname(rtq, qent));
        for (sid, s) in &snap.subjects {
            if visited.contains(sid) || !entity_matches_qname(&s.type_qname, qent) {
                continue;
            }
            if !self_quant && reaches_other_root_only(snap, sid, root_id, root_tq, overlay) {
                continue;
            }
            if visited.insert(sid.clone()) {
                order.push(sid.clone());
            }
        }
    }

    if !info.has_quant {
        let mut missing_ents = BTreeSet::new();
        for (ent, _) in &info.support_fields {
            if root_tq.is_some_and(|rtq| entity_matches_qname(rtq, ent)) {
                continue;
            }
            let reached = order.iter().any(|rid| {
                snap.subjects
                    .get(rid)
                    .is_some_and(|rs| entity_matches_qname(&rs.type_qname, ent))
            });
            if !reached {
                missing_ents.insert(ent.as_str());
            }
        }
        if !missing_ents.is_empty() {
            for (sid, s) in &snap.subjects {
                if !visited.contains(sid)
                    && missing_ents
                        .iter()
                        .any(|ent| entity_matches_qname(&s.type_qname, ent))
                    && !reaches_other_root_only(snap, sid, root_id, root_tq, overlay)
                    && visited.insert(sid.clone())
                {
                    order.push(sid.clone());
                }
            }
        }
    }

    // Pass 3: Forward-only dependency expansion from included nodes (no reverse bounce-back)
    let mut fwd_queue: VecDeque<String> = order.iter().cloned().collect();
    while let Some(cur_id) = fwd_queue.pop_front() {
        let Some(subj) = snap.subjects.get(&cur_id) else {
            continue;
        };
        for child_id in &subj.children {
            if snap.subjects.contains_key(child_id) && visited.insert(child_id.clone()) {
                order.push(child_id.clone());
                fwd_queue.push_back(child_id.clone());
            }
        }
        if let Some(children) = owned_by_map.get(&cur_id) {
            for child_id in children {
                if snap.subjects.contains_key(child_id) && visited.insert(child_id.clone()) {
                    order.push(child_id.clone());
                    fwd_queue.push_back(child_id.clone());
                }
            }
        }
        for target in subject_eff_refs(snap, &cur_id, subj, overlay) {
            let Some(target_subj) = snap.subjects.get(&target) else {
                continue;
            };
            let is_other_root = target != root_id
                && root_tq.is_some_and(|rtq| entity_matches_qname(&target_subj.type_qname, rtq));
            if is_other_root && cur_id != root_id {
                continue;
            }
            if visited.insert(target.clone()) {
                order.push(target.clone());
                fwd_queue.push_back(target);
            }
        }
    }

    order
}
