//! Typed cross-entity invariant support analysis and expose support collection.

use crate::inv_subject_collect::{expr_mentions_any_var, peel_option_ty};
use crate::plan_obs_interp_lower::resolve_entity_type_name;
use archsig_ir::model::{IrExpose, IrSubject, IrView};
use archsig_ir::{IrInvariant, UnifiedIr};
use archsig_lang::ast::expr::{BinaryOp, Expr, ExprKind, Pattern, PatternKind, QuantDomain};
use archsig_lang::ast::law::ExposeClause;
use archsig_lang::ast::types::{PrimitiveType, TypeExpr, TypeExprKind, TypeRef};
use archsig_lang::check::schema::{CheckedCtor, CheckedData, ResolvedType};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, Default)]
pub(crate) struct InvSupportInfo {
    pub support_fields: BTreeSet<(String, String)>,
    pub has_quant: bool,
    pub quant_domain_entities: BTreeSet<String>,
    pub has_nested_root_owned_all: bool,
    pub has_branch_in_quant: bool,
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
        has_nested_root_owned_all: false,
        has_branch_in_quant: false,
    };
    let mut vars = BTreeMap::new();
    for (name, ty) in &inv.entity_params {
        vars.insert(name.clone(), ty.clone());
    }
    for (name, ty) in &inv.scalar_params {
        vars.insert(name.clone(), ty.clone());
    }
    let root_param = if inv.entity_params.len() == 1 {
        resolve_entity_type_name(&inv.entity_params[0].1)
            .map(|tq| (inv.entity_params[0].0.as_str(), tq))
    } else {
        None
    };
    let mut visited_views = BTreeSet::new();
    let mut view_has_type_quant = BTreeMap::new();
    let mut vctx = SupportWalkCtx {
        ir,
        using_schemas,
        visited_views: &mut visited_views,
        view_has_type_quant: &mut view_has_type_quant,
        info: &mut info,
        root_param,
        in_view: false,
        in_type_quant: false,
        tq_vars: BTreeSet::new(),
        type_quant_vars: BTreeSet::new(),
    };
    visit_expr(&mut vctx, &inv.module, &inv.raw_ast.body, &mut vars);
    if let Some(w) = &inv.raw_ast.when_expr {
        visit_expr(&mut vctx, &inv.module, w, &mut vars);
        if !info.quant_domain_entities.is_empty() {
            info.has_branch_in_quant = true;
        }
    }
    info
}

pub(crate) fn analyze_expose_support(
    ir: &UnifiedIr,
    using_schemas: &[String],
    exp: &IrExpose,
) -> BTreeSet<(String, String)> {
    let mut info = InvSupportInfo {
        support_fields: exp.reads_fields.clone(),
        ..InvSupportInfo::default()
    };
    let mut vars = BTreeMap::new();
    for (name, ty) in &exp.params {
        vars.insert(name.clone(), ty.clone());
    }
    let mut visited_views = BTreeSet::new();
    let mut view_has_type_quant = BTreeMap::new();
    let mut vctx = SupportWalkCtx {
        ir,
        using_schemas,
        visited_views: &mut visited_views,
        view_has_type_quant: &mut view_has_type_quant,
        info: &mut info,
        root_param: None,
        in_view: false,
        in_type_quant: false,
        tq_vars: BTreeSet::new(),
        type_quant_vars: BTreeSet::new(),
    };
    for clause in &exp.raw_ast.clauses {
        match clause {
            ExposeClause::Reads { exprs, .. } => {
                for e in exprs {
                    visit_expr(&mut vctx, &exp.module, e, &mut vars);
                }
            }
            ExposeClause::OptionalReads { expr, .. } | ExposeClause::ObserveCost { expr, .. } => {
                visit_expr(&mut vctx, &exp.module, expr, &mut vars);
            }
        }
    }
    info.support_fields
}

type ViewVisitKey = (String, bool, Vec<bool>);

struct SupportWalkCtx<'a> {
    ir: &'a UnifiedIr,
    using_schemas: &'a [String],
    visited_views: &'a mut BTreeSet<ViewVisitKey>,
    view_has_type_quant: &'a mut BTreeMap<ViewVisitKey, bool>,
    info: &'a mut InvSupportInfo,
    root_param: Option<(&'a str, &'a str)>,
    in_view: bool,
    in_type_quant: bool,
    tq_vars: BTreeSet<String>,
    type_quant_vars: BTreeSet<String>,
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

fn resolve_data_qname_by_segments(
    ir: &UnifiedIr,
    using_schemas: &[String],
    segs: &[String],
) -> Option<String> {
    let raw = segs.join(".");
    if ir.object_model.data_types.contains_key(&raw) {
        return Some(raw);
    }
    for sch in using_schemas {
        let cand = format!("{sch}.{raw}");
        if ir.object_model.data_types.contains_key(&cand) {
            return Some(cand);
        }
    }
    let suffix = format!(".{raw}");
    let matches: Vec<&String> = ir
        .object_model
        .data_types
        .keys()
        .filter(|k| k.ends_with(&suffix))
        .collect();
    if matches.len() == 1 {
        return Some(matches[0].clone());
    }
    None
}

fn resolve_ctor_ir<'a>(
    ir: &'a UnifiedIr,
    using_schemas: &[String],
    segs: &[String],
) -> Option<(&'a str, &'a CheckedCtor)> {
    let ctor_short = segs.last()?;
    if segs.len() >= 2
        && let Some(data_q) =
            resolve_data_qname_by_segments(ir, using_schemas, &segs[..segs.len() - 1])
        && let Some((dq, data)) = ir.object_model.data_types.get_key_value(&data_q)
        && let Some(ctor) = data.ctors.iter().find(|c| c.name == *ctor_short)
    {
        return Some((dq.as_str(), ctor));
    }
    if segs.len() == 1 {
        let mut using_matches = Vec::new();
        for sch in using_schemas {
            let prefix = format!("{sch}.");
            for (dq, data) in &ir.object_model.data_types {
                if dq.starts_with(&prefix)
                    && let Some(ctor) = data.ctors.iter().find(|c| c.name == *ctor_short)
                {
                    using_matches.push((dq.as_str(), ctor));
                }
            }
        }
        if using_matches.len() == 1 {
            return using_matches.pop();
        }
        let mut all_matches = Vec::new();
        for (dq, data) in &ir.object_model.data_types {
            if let Some(ctor) = data.ctors.iter().find(|c| c.name == *ctor_short) {
                all_matches.push((dq.as_str(), ctor));
            }
        }
        if all_matches.len() == 1 {
            return all_matches.pop();
        }
    }
    None
}

fn ctor_resolved_type(data_q: &str, ctor: &CheckedCtor) -> ResolvedType {
    let ret = ResolvedType::Data(data_q.to_owned());
    if ctor.args.is_empty() {
        ret
    } else {
        ResolvedType::Fn {
            params: ctor.args.clone(),
            ret: Box::new(ret),
        }
    }
}

fn resolve_ctor_for_data<'a>(data: &'a CheckedData, path: &TypeRef) -> Option<&'a CheckedCtor> {
    let short = path.segments.last()?;
    data.ctors.iter().find(|c| c.name == *short)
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

fn bind_var_opt(vars: &mut BTreeMap<String, ResolvedType>, name: String, ty: Option<ResolvedType>) {
    match ty {
        Some(t) => {
            vars.insert(name, t);
        }
        None => {
            vars.remove(&name);
        }
    }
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
            .or_else(|| resolve_view_ir(ir, module_name, None, v).map(|vw| vw.ret_ty.clone()))
            .or_else(|| {
                let segs = [v.clone()];
                resolve_ctor_ir(ir, using_schemas, &segs)
                    .map(|(dq, ctor)| ctor_resolved_type(dq, ctor))
            }),
        ExprKind::QualDecl(dr) => {
            if let Some(vw) = resolve_view_ir(ir, module_name, dr.module.as_deref(), &dr.name) {
                return Some(vw.ret_ty.clone());
            }
            let segs: Vec<String> = match &dr.module {
                Some(m) => vec![m.clone(), dr.name.clone()],
                None => vec![dr.name.clone()],
            };
            resolve_ctor_ir(ir, using_schemas, &segs).map(|(dq, ctor)| ctor_resolved_type(dq, ctor))
        }
        ExprKind::Ctor(tr) => resolve_ctor_ir(ir, using_schemas, &tr.segments)
            .map(|(dq, ctor)| ctor_resolved_type(dq, ctor)),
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
            let vt = infer_expr_ty(ir, module_name, using_schemas, value, vars);
            bind_var_opt(&mut sub, name.clone(), vt);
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
            let item_ty = match infer_expr_ty(ir, module_name, using_schemas, iter, vars) {
                Some(ResolvedType::List(t) | ResolvedType::Set(t)) => Some(*t),
                _ => None,
            };
            bind_var_opt(&mut sub, var.clone(), item_ty);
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
                collect_pattern_vars(ir, &arm.pattern, scr_ty.as_ref(), &mut bound);
                let mut sub = vars.clone();
                for (k, t) in bound {
                    bind_var_opt(&mut sub, k, t);
                }
                if let Some(ty) = infer_expr_ty(ir, module_name, using_schemas, &arm.body, &sub) {
                    return Some(ty);
                }
            }
            None
        }
        ExprKind::None => None,
    }
}

fn collect_pattern_vars(
    ir: &UnifiedIr,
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
            collect_pattern_vars(ir, inner, sub, out);
        }
        PatternKind::Tuple(items) => {
            for (idx, item) in items.iter().enumerate() {
                let sub = match ty {
                    Some(ResolvedType::Tuple(ts)) => ts.get(idx),
                    _ => None,
                };
                collect_pattern_vars(ir, item, sub, out);
            }
        }
        PatternKind::Ctor { path, args } => {
            let ctor_opt = match ty {
                Some(ResolvedType::Data(data_q)) => ir
                    .object_model
                    .data_types
                    .get(data_q)
                    .and_then(|d| resolve_ctor_for_data(d, path)),
                _ => None,
            };
            for (idx, a) in args.iter().enumerate() {
                let sub = ctor_opt.and_then(|c| c.args.get(idx));
                collect_pattern_vars(ir, a, sub, out);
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

fn restore_tq_var(tq_vars: &mut BTreeSet<String>, name: &str, was_tq: bool) {
    if was_tq {
        tq_vars.insert(name.to_owned());
    } else {
        tq_vars.remove(name);
    }
}

fn set_tq_var(tq_vars: &mut BTreeSet<String>, name: &str, tainted: bool) -> bool {
    let was_tq = tq_vars.contains(name);
    restore_tq_var(tq_vars, name, tainted);
    was_tq
}

fn visit_view_if_new(vctx: &mut SupportWalkCtx<'_>, vw: &IrView, arg_tq_mask: Vec<bool>) -> bool {
    let key = (vw.qname.clone(), vctx.in_type_quant, arg_tq_mask);
    if !vctx.visited_views.insert(key.clone()) {
        return vctx.view_has_type_quant.get(&key).copied().unwrap_or(false);
    }
    vctx.view_has_type_quant.entry(key.clone()).or_insert(false);
    let saved_in_view = vctx.in_view;
    let saved_tq = std::mem::take(&mut vctx.tq_vars);
    let saved_tqv = std::mem::take(&mut vctx.type_quant_vars);
    vctx.in_view = true;
    let mut sub_vars = BTreeMap::new();
    for (idx, (p, pty)) in vw.params.iter().enumerate() {
        sub_vars.insert(p.clone(), pty.clone());
        if key.2.get(idx).copied().unwrap_or(false) {
            vctx.tq_vars.insert(p.clone());
        }
    }
    let has_tq = visit_expr(vctx, &vw.module, &vw.raw_ast.body, &mut sub_vars);
    let prev = vctx.view_has_type_quant.get(&key).copied().unwrap_or(false);
    vctx.view_has_type_quant.insert(key, prev || has_tq);
    vctx.in_view = saved_in_view;
    vctx.tq_vars = saved_tq;
    vctx.type_quant_vars = saved_tqv;
    prev || has_tq
}

fn visit_expr(
    vctx: &mut SupportWalkCtx<'_>,
    module_name: &str,
    expr: &Expr,
    vars: &mut BTreeMap<String, ResolvedType>,
) -> bool {
    match &expr.kind {
        ExprKind::Unit
        | ExprKind::Bool(_)
        | ExprKind::String(_)
        | ExprKind::Int(_)
        | ExprKind::Rat { .. }
        | ExprKind::Fp(_)
        | ExprKind::None
        | ExprKind::Ctor(_) => false,
        ExprKind::Var(name) => {
            if vctx.tq_vars.contains(name) {
                true
            } else if vars.contains_key(name) {
                false
            } else if let Some(vw) = resolve_view_ir(vctx.ir, module_name, None, name) {
                visit_view_if_new(vctx, vw, Vec::new())
            } else {
                false
            }
        }
        ExprKind::QualDecl(dr) => {
            if let Some(vw) = resolve_view_ir(vctx.ir, module_name, dr.module.as_deref(), &dr.name)
            {
                visit_view_if_new(vctx, vw, Vec::new())
            } else {
                false
            }
        }
        ExprKind::FieldAccess { target, field, .. } => {
            let has_tq = visit_expr(vctx, module_name, target, vars);
            if let Some(tt) = infer_expr_ty(vctx.ir, module_name, vctx.using_schemas, target, vars)
                && let Some(tq) = resolve_entity_type_name(&tt)
            {
                vctx.info
                    .support_fields
                    .insert((tq.to_owned(), field.clone()));
            }
            has_tq
        }
        ExprKind::OwnedAll { owner, .. } => {
            let has_tq = visit_expr(vctx, module_name, owner, vars);
            if let Some((root_name, root_tq)) = vctx.root_param {
                let is_direct_root =
                    !vctx.in_view && matches!(&owner.kind, ExprKind::Var(v) if v == root_name);
                if !is_direct_root {
                    let owner_matches_root =
                        infer_expr_ty(vctx.ir, module_name, vctx.using_schemas, owner, vars)
                            .and_then(|ty| resolve_entity_type_name(&ty).map(str::to_owned))
                            .is_none_or(|otq| entity_matches_qname(&otq, root_tq));
                    if owner_matches_root {
                        vctx.info.has_nested_root_owned_all = true;
                    }
                }
            }
            has_tq
        }
        ExprKind::Some(x)
        | ExprKind::Annotated { expr: x, .. }
        | ExprKind::Count(x)
        | ExprKind::Sum(x)
        | ExprKind::Rem { expr: x, .. }
        | ExprKind::TupleIndex { target: x, .. }
        | ExprKind::Pow { base: x, .. }
        | ExprKind::Unary { expr: x, .. } => visit_expr(vctx, module_name, x, vars),
        ExprKind::Tuple(xs) | ExprKind::ListLit(xs) | ExprKind::SetLit(xs) => {
            let mut has_tq = false;
            for x in xs {
                has_tq |= visit_expr(vctx, module_name, x, vars);
            }
            has_tq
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
            let i_has = visit_expr(vctx, module_name, iter, vars);
            let saved = vars.get(var).cloned();
            let item_ty = match infer_expr_ty(vctx.ir, module_name, vctx.using_schemas, iter, vars)
            {
                Some(ResolvedType::List(t) | ResolvedType::Set(t)) => Some(*t),
                _ => None,
            };
            bind_var_opt(vars, var.clone(), item_ty);
            let was_tq = set_tq_var(&mut vctx.tq_vars, var, i_has);
            let f_has = filter
                .as_ref()
                .is_some_and(|f| visit_expr(vctx, module_name, f, vars));
            let e_has = visit_expr(vctx, module_name, elem, vars);
            restore_tq_var(&mut vctx.tq_vars, var, was_tq);
            restore_var(vars, var, saved);
            if vctx.in_type_quant || f_has || e_has {
                vctx.info.has_branch_in_quant = true;
            }
            i_has || f_has || e_has
        }
        ExprKind::Call { callee, args } => {
            let mut arg_mask = Vec::with_capacity(args.len());
            for a in args {
                arg_mask.push(visit_expr(vctx, module_name, a, vars));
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
                visit_view_if_new(vctx, vw, arg_mask)
            } else {
                let any_arg = arg_mask.into_iter().any(|b| b);
                visit_expr(vctx, module_name, callee, vars) || any_arg
            }
        }
        ExprKind::Index { target, index } => {
            let t_has = visit_expr(vctx, module_name, target, vars);
            let i_has = visit_expr(vctx, module_name, index, vars);
            t_has || i_has
        }
        ExprKind::Binary { op, lhs, rhs } => {
            let l_has = visit_expr(vctx, module_name, lhs, vars);
            let r_has = visit_expr(vctx, module_name, rhs, vars);
            let combined = l_has || r_has;
            let outer_short_circuit = !vctx.in_type_quant
                && combined
                && matches!(
                    op,
                    BinaryOp::And
                        | BinaryOp::Or
                        | BinaryOp::Implies
                        | BinaryOp::Eq
                        | BinaryOp::NotEq
                );
            let inner_unguarded_branch = vctx.in_type_quant
                && matches!(op, BinaryOp::And | BinaryOp::Or | BinaryOp::Implies)
                && !vctx.type_quant_vars.is_empty()
                && (!expr_mentions_any_var(lhs, &vctx.type_quant_vars)
                    || !expr_mentions_any_var(rhs, &vctx.type_quant_vars));
            if outer_short_circuit || inner_unguarded_branch {
                vctx.info.has_branch_in_quant = true;
            }
            combined
        }
        ExprKind::Let { name, value, body } => {
            let v_has = visit_expr(vctx, module_name, value, vars);
            let saved = vars.get(name).cloned();
            let vt = infer_expr_ty(vctx.ir, module_name, vctx.using_schemas, value, vars);
            bind_var_opt(vars, name.clone(), vt);
            let was_tq = set_tq_var(&mut vctx.tq_vars, name, v_has);
            let b_has = visit_expr(vctx, module_name, body, vars);
            restore_tq_var(&mut vctx.tq_vars, name, was_tq);
            restore_var(vars, name, saved);
            v_has || b_has
        }
        ExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let c_has = visit_expr(vctx, module_name, cond, vars);
            let t_has = visit_expr(vctx, module_name, then_branch, vars);
            let e_has = visit_expr(vctx, module_name, else_branch, vars);
            if vctx.in_type_quant || t_has || e_has {
                vctx.info.has_branch_in_quant = true;
            }
            c_has || t_has || e_has
        }
        ExprKind::Match { scrutinee, arms } => {
            let s_has = visit_expr(vctx, module_name, scrutinee, vars);
            let scr_ty = infer_expr_ty(vctx.ir, module_name, vctx.using_schemas, scrutinee, vars);
            let mut arms_has = false;
            for arm in arms {
                let mut bound = Vec::new();
                collect_pattern_vars(vctx.ir, &arm.pattern, scr_ty.as_ref(), &mut bound);
                let mut saved = Vec::new();
                for (k, t) in bound {
                    let prev_tq = set_tq_var(&mut vctx.tq_vars, &k, s_has);
                    saved.push((k.clone(), vars.get(&k).cloned(), prev_tq));
                    bind_var_opt(vars, k, t);
                }
                arms_has |= visit_expr(vctx, module_name, &arm.body, vars);
                for (k, prev, prev_tq) in saved {
                    restore_tq_var(&mut vctx.tq_vars, &k, prev_tq);
                    restore_var(vars, &k, prev);
                }
            }
            if vctx.in_type_quant || arms_has {
                vctx.info.has_branch_in_quant = true;
            }
            s_has || arms_has
        }
        ExprKind::Quant {
            var, domain, body, ..
        } => {
            vctx.info.has_quant = true;
            let saved_in_quant = vctx.in_type_quant;
            let (is_type_q, col_has, elem_ty) = match domain {
                QuantDomain::Type(te) => {
                    vctx.in_type_quant = true;
                    let resolved = resolve_type_expr_ir(vctx.ir, vctx.using_schemas, te);
                    if let Some(rt) = &resolved
                        && let Some(eq) = resolve_entity_type_name(peel_option_ty(rt))
                    {
                        vctx.info.quant_domain_entities.insert(eq.to_owned());
                    }
                    (true, false, resolved)
                }
                QuantDomain::Collection(col) => {
                    let c_has = visit_expr(vctx, module_name, col, vars);
                    let resolved =
                        match infer_expr_ty(vctx.ir, module_name, vctx.using_schemas, col, vars) {
                            Some(ResolvedType::List(t) | ResolvedType::Set(t)) => Some(*t),
                            _ => None,
                        };
                    (false, c_has, resolved)
                }
            };
            let saved = vars.get(var).cloned();
            bind_var_opt(vars, var.clone(), elem_ty);
            let was_tq = set_tq_var(&mut vctx.tq_vars, var, !is_type_q && col_has);
            let was_tqv = set_tq_var(&mut vctx.type_quant_vars, var, is_type_q);
            let body_has = visit_expr(vctx, module_name, body, vars);
            restore_tq_var(&mut vctx.type_quant_vars, var, was_tqv);
            restore_tq_var(&mut vctx.tq_vars, var, was_tq);
            restore_var(vars, var, saved);
            vctx.in_type_quant = saved_in_quant;
            if !is_type_q && (saved_in_quant || body_has) {
                vctx.info.has_branch_in_quant = true;
            }
            is_type_q || col_has || body_has
        }
    }
}
