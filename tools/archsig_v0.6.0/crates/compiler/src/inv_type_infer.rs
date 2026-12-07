//! IR 内の型・ビュー・コンストラクタ・式型のローカル解決・推論ヘルパ。

use crate::plan_obs_interp_lower::resolve_entity_type_name;
use archsig_ir::model::IrView;
use archsig_ir::{IrInvariant, UnifiedIr};
use archsig_lang::ast::expr::{
    BinaryOp, Expr, ExprKind, Pattern, PatternKind, QuantDomain, QuantKind,
};
use archsig_lang::ast::types::{PrimitiveType, TypeExpr, TypeExprKind, TypeRef};
use archsig_lang::check::schema::{CheckedCtor, CheckedData, ResolvedType};
use std::collections::{BTreeMap, BTreeSet};

fn resolve_segs_in_keys<'a, I>(
    using_schemas: &[String],
    segs: &[String],
    has_key: impl Fn(&str) -> bool,
    all_keys: I,
) -> Option<String>
where
    I: Iterator<Item = &'a String>,
{
    let raw = segs.join(".");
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
    let matches: BTreeSet<&String> = all_keys.filter(|k| k.ends_with(&suffix)).collect();
    (matches.len() == 1)
        .then(|| matches.into_iter().next().cloned())
        .flatten()
}

fn resolve_entity_or_data_qname(
    ir: &UnifiedIr,
    using_schemas: &[String],
    tr: &TypeRef,
    include_data: bool,
) -> Option<String> {
    let data_keys = include_data
        .then(|| ir.object_model.data_types.keys())
        .into_iter()
        .flatten();
    resolve_segs_in_keys(
        using_schemas,
        &tr.segments,
        |cand| {
            ir.object_model.entities.contains_key(cand)
                || ir.object_model.arrows.contains_key(cand)
                || (include_data && ir.object_model.data_types.contains_key(cand))
        },
        ir.object_model
            .entities
            .keys()
            .chain(ir.object_model.arrows.keys())
            .chain(data_keys),
    )
}

fn resolve_data_qname_by_segments(
    ir: &UnifiedIr,
    using_schemas: &[String],
    segs: &[String],
) -> Option<String> {
    resolve_segs_in_keys(
        using_schemas,
        segs,
        |cand| ir.object_model.data_types.contains_key(cand),
        ir.object_model.data_types.keys(),
    )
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
    if segs.len() != 1 {
        return None;
    }
    let find_single = |prefixes: &[String]| -> Option<(&'a str, &'a CheckedCtor)> {
        let mut hits: Vec<(&'a str, &'a CheckedCtor)> = ir
            .object_model
            .data_types
            .iter()
            .filter(|(dq, _)| prefixes.is_empty() || prefixes.iter().any(|p| dq.starts_with(p)))
            .filter_map(|(dq, d)| {
                d.ctors
                    .iter()
                    .find(|c| c.name == *ctor_short)
                    .map(|c| (dq.as_str(), c))
            })
            .collect();
        (hits.len() == 1).then(|| hits.pop()).flatten()
    };
    let prefixes: Vec<String> = using_schemas.iter().map(|s| format!("{s}.")).collect();
    if !prefixes.is_empty()
        && let Some(found) = find_single(&prefixes)
    {
        return Some(found);
    }
    find_single(&[])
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

pub(crate) fn resolve_type_expr_ir(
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

pub(crate) fn resolve_view_ir<'a>(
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

pub(crate) fn bind_var_opt(
    vars: &mut BTreeMap<String, ResolvedType>,
    name: String,
    ty: Option<ResolvedType>,
) {
    match ty {
        Some(t) => {
            vars.insert(name, t);
        }
        None => {
            vars.remove(&name);
        }
    }
}

pub(crate) fn infer_expr_ty(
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
                .iter()
                .find_map(|e| infer_expr_ty(ir, module_name, using_schemas, e, vars))?;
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

#[derive(Default)]
struct PolarityRes {
    count: usize,
    non_pos: bool,
    cycle_roots: BTreeSet<String>,
}

fn merge_polarity(dst: &mut PolarityRes, src: PolarityRes, call_non_pos: bool) {
    dst.count = dst.count.saturating_add(src.count).min(2);
    dst.non_pos |= src.non_pos || (call_non_pos && src.count > 0);
    dst.cycle_roots.extend(src.cycle_roots);
}

fn eval_view_polarity(
    ir: &UnifiedIr,
    vw: &IrView,
    memo: &mut BTreeMap<String, (usize, bool)>,
    stack: &mut BTreeSet<String>,
) -> PolarityRes {
    if let Some(&(count, non_pos)) = memo.get(&vw.qname) {
        return PolarityRes {
            count,
            non_pos,
            cycle_roots: BTreeSet::new(),
        };
    }
    if stack.contains(&vw.qname) {
        return PolarityRes {
            count: 0,
            non_pos: false,
            cycle_roots: BTreeSet::from([vw.qname.clone()]),
        };
    }
    stack.insert(vw.qname.clone());
    let mut bound: BTreeSet<String> = vw.params.iter().map(|(p, _)| p.clone()).collect();
    let mut res = walk_expr_polarity(
        ir,
        &vw.module,
        &vw.raw_ast.body,
        &mut bound,
        false,
        memo,
        stack,
    );
    stack.remove(&vw.qname);
    if res.cycle_roots.remove(&vw.qname) && res.count > 0 {
        res.count = 2;
        res.non_pos = true;
    }
    if res.cycle_roots.is_empty() {
        memo.insert(vw.qname.clone(), (res.count, res.non_pos));
    }
    res
}

fn resolve_called_view<'a>(
    ir: &'a UnifiedIr,
    module_name: &str,
    callee: &Expr,
    bound_vars: &BTreeSet<String>,
) -> Option<&'a IrView> {
    match &callee.kind {
        ExprKind::Var(n) if !bound_vars.contains(n) => resolve_view_ir(ir, module_name, None, n),
        ExprKind::QualDecl(dr) => resolve_view_ir(ir, module_name, dr.module.as_deref(), &dr.name),
        _ => None,
    }
}

fn walk_expr_polarity(
    ir: &UnifiedIr,
    module_name: &str,
    expr: &Expr,
    bound_vars: &mut BTreeSet<String>,
    cur_non_pos: bool,
    memo: &mut BTreeMap<String, (usize, bool)>,
    stack: &mut BTreeSet<String>,
) -> PolarityRes {
    let mut out = PolarityRes::default();
    match &expr.kind {
        ExprKind::Unit
        | ExprKind::Bool(_)
        | ExprKind::String(_)
        | ExprKind::Int(_)
        | ExprKind::Rat { .. }
        | ExprKind::Fp(_)
        | ExprKind::None
        | ExprKind::Ctor(_) => {}
        ExprKind::Var(n) => {
            if !bound_vars.contains(n)
                && let Some(vw) = resolve_view_ir(ir, module_name, None, n)
            {
                merge_polarity(
                    &mut out,
                    eval_view_polarity(ir, vw, memo, stack),
                    cur_non_pos,
                );
            }
        }
        ExprKind::QualDecl(dr) => {
            if let Some(vw) = resolve_view_ir(ir, module_name, dr.module.as_deref(), &dr.name) {
                merge_polarity(
                    &mut out,
                    eval_view_polarity(ir, vw, memo, stack),
                    cur_non_pos,
                );
            }
        }
        ExprKind::Binary { op, lhs, rhs } => {
            let (l_np, r_np) = match op {
                BinaryOp::And | BinaryOp::Or => (cur_non_pos, cur_non_pos),
                BinaryOp::Implies => (true, cur_non_pos),
                _ => (true, true),
            };
            let l = walk_expr_polarity(ir, module_name, lhs, bound_vars, l_np, memo, stack);
            let r = walk_expr_polarity(ir, module_name, rhs, bound_vars, r_np, memo, stack);
            merge_polarity(&mut out, l, false);
            merge_polarity(&mut out, r, false);
        }
        ExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let c = walk_expr_polarity(ir, module_name, cond, bound_vars, true, memo, stack);
            let t = walk_expr_polarity(
                ir,
                module_name,
                then_branch,
                bound_vars,
                cur_non_pos,
                memo,
                stack,
            );
            let e = walk_expr_polarity(
                ir,
                module_name,
                else_branch,
                bound_vars,
                cur_non_pos,
                memo,
                stack,
            );
            merge_polarity(&mut out, c, false);
            merge_polarity(&mut out, t, false);
            merge_polarity(&mut out, e, false);
        }
        ExprKind::Match { scrutinee, arms } => {
            let s = walk_expr_polarity(ir, module_name, scrutinee, bound_vars, true, memo, stack);
            merge_polarity(&mut out, s, false);
            for arm in arms {
                let mut pv = Vec::new();
                collect_pattern_vars(ir, &arm.pattern, None, &mut pv);
                let mut added = Vec::new();
                for (name, _) in pv {
                    if bound_vars.insert(name.clone()) {
                        added.push(name);
                    }
                }
                let a = walk_expr_polarity(
                    ir,
                    module_name,
                    &arm.body,
                    bound_vars,
                    cur_non_pos,
                    memo,
                    stack,
                );
                merge_polarity(&mut out, a, false);
                for name in added {
                    bound_vars.remove(&name);
                }
            }
        }
        ExprKind::Let { name, value, body } => {
            let v = walk_expr_polarity(ir, module_name, value, bound_vars, true, memo, stack);
            merge_polarity(&mut out, v, false);
            let inserted = bound_vars.insert(name.clone());
            let b = walk_expr_polarity(ir, module_name, body, bound_vars, cur_non_pos, memo, stack);
            if inserted {
                bound_vars.remove(name);
            }
            merge_polarity(&mut out, b, false);
        }
        ExprKind::Quant {
            kind,
            var,
            domain,
            body,
        } => {
            let body_np = cur_non_pos || matches!(kind, QuantKind::Exists);
            match domain {
                QuantDomain::Type(_) => {
                    out.count = out.count.saturating_add(1).min(2);
                    if body_np {
                        out.non_pos = true;
                    }
                }
                QuantDomain::Collection(col) => {
                    let c = walk_expr_polarity(ir, module_name, col, bound_vars, true, memo, stack);
                    merge_polarity(&mut out, c, false);
                }
            }
            let inserted = bound_vars.insert(var.clone());
            let b = walk_expr_polarity(ir, module_name, body, bound_vars, body_np, memo, stack);
            if inserted {
                bound_vars.remove(var);
            }
            merge_polarity(&mut out, b, false);
        }
        ExprKind::Annotated { expr: inner, .. } => {
            return walk_expr_polarity(
                ir,
                module_name,
                inner,
                bound_vars,
                cur_non_pos,
                memo,
                stack,
            );
        }
        ExprKind::Call { callee, args } => {
            for a in args {
                let ar = walk_expr_polarity(ir, module_name, a, bound_vars, true, memo, stack);
                merge_polarity(&mut out, ar, false);
            }
            if let Some(vw) = resolve_called_view(ir, module_name, callee, bound_vars) {
                merge_polarity(
                    &mut out,
                    eval_view_polarity(ir, vw, memo, stack),
                    cur_non_pos,
                );
            } else {
                let cr = walk_expr_polarity(ir, module_name, callee, bound_vars, true, memo, stack);
                merge_polarity(&mut out, cr, false);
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
            let ir_res = walk_expr_polarity(ir, module_name, iter, bound_vars, true, memo, stack);
            merge_polarity(&mut out, ir_res, false);
            let inserted = bound_vars.insert(var.clone());
            if let Some(f) = filter {
                let fr = walk_expr_polarity(ir, module_name, f, bound_vars, true, memo, stack);
                merge_polarity(&mut out, fr, false);
            }
            let er = walk_expr_polarity(ir, module_name, elem, bound_vars, true, memo, stack);
            merge_polarity(&mut out, er, false);
            if inserted {
                bound_vars.remove(var);
            }
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::FieldAccess { target: inner, .. }
        | ExprKind::OwnedAll { owner: inner, .. }
        | ExprKind::Some(inner)
        | ExprKind::Count(inner)
        | ExprKind::Sum(inner)
        | ExprKind::Rem { expr: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. }
        | ExprKind::Pow { base: inner, .. } => {
            return walk_expr_polarity(ir, module_name, inner, bound_vars, true, memo, stack);
        }
        ExprKind::Tuple(xs) | ExprKind::ListLit(xs) | ExprKind::SetLit(xs) => {
            for x in xs {
                let r = walk_expr_polarity(ir, module_name, x, bound_vars, true, memo, stack);
                merge_polarity(&mut out, r, false);
            }
        }
        ExprKind::Index { target, index } => {
            let tr = walk_expr_polarity(ir, module_name, target, bound_vars, true, memo, stack);
            let ir_res = walk_expr_polarity(ir, module_name, index, bound_vars, true, memo, stack);
            merge_polarity(&mut out, tr, false);
            merge_polarity(&mut out, ir_res, false);
        }
    }
    out
}

pub(crate) fn analyze_type_quant_polarity(ir: &UnifiedIr, inv: &IrInvariant) -> (usize, bool) {
    let mut memo = BTreeMap::new();
    let mut stack = BTreeSet::new();
    let mut bound: BTreeSet<String> = inv
        .entity_params
        .iter()
        .chain(inv.scalar_params.iter())
        .map(|(name, _)| name.clone())
        .collect();
    let mut res = walk_expr_polarity(
        ir,
        &inv.module,
        &inv.raw_ast.body,
        &mut bound,
        false,
        &mut memo,
        &mut stack,
    );
    if let Some(w) = &inv.raw_ast.when_expr {
        let wr = walk_expr_polarity(ir, &inv.module, w, &mut bound, true, &mut memo, &mut stack);
        merge_polarity(&mut res, wr, false);
    }
    (res.count, res.non_pos)
}

pub(crate) fn collect_pattern_vars(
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

#[cfg(test)]
mod tests {
    use super::*;
    use archsig_lang::check::check_bundle;
    use archsig_lang::parser::{
        archmap::parse_archmap_file, law::parse_law_file, schema::parse_schema_file,
        workspace::parse_workspace_file,
    };
    use archsig_lang::span::{SourceFile, Span};

    #[test]
    fn infer_list_and_set_lit_skips_leading_untyped_none() -> Result<(), String> {
        let ws = "workspace U {\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n}\n"
            .to_owned();
        let sch = "schema S version 1 {\n  entity Child \"ch\" { k: Z \"k\"; }\n}\n".to_owned();
        let law = "law L using S {\n  invariant required ok(c: Child) { c.k >= 0 }\n}\n".to_owned();
        let map = "archmap M using S {\n  origin o1 observed via runtime_observation @ \"u.rs:1\";\n  snapshot s1 by o1 { subject c1: Child { k = 1; } }\n}\n"
            .to_owned();
        let f0 = SourceFile::new(0, "archsig.workspace".to_owned(), ws);
        let f1 = SourceFile::new(1, "a.atoms".to_owned(), sch);
        let f2 = SourceFile::new(2, "a.law".to_owned(), law);
        let f3 = SourceFile::new(3, "a.archmap".to_owned(), map);
        let pw = parse_workspace_file(&f0).map_err(|e| format!("{e:?}"))?;
        let ps = parse_schema_file(&f1).map_err(|e| format!("{e:?}"))?;
        let pl = parse_law_file(&f2).map_err(|e| format!("{e:?}"))?;
        let pm = parse_archmap_file(&f3).map_err(|e| format!("{e:?}"))?;
        let checked = check_bundle(vec![f0, f1, f2, f3], &pw, &[ps], &[pl], &[pm], None)
            .map_err(|e| format!("{e:?}"))?;
        let ir = archsig_ir::lower_bundle(&checked, None).map_err(|e| format!("{e:?}"))?;
        let sp = Span::new(0, 0, 0);
        let none_expr = Expr {
            kind: ExprKind::None,
            span: sp,
        };
        let some_c = Expr {
            kind: ExprKind::Some(Box::new(Expr {
                kind: ExprKind::Var("c".to_owned()),
                span: sp,
            })),
            span: sp,
        };
        let list_expr = Expr {
            kind: ExprKind::ListLit(vec![none_expr.clone(), some_c.clone()]),
            span: sp,
        };
        let set_expr = Expr {
            kind: ExprKind::SetLit(vec![none_expr, some_c]),
            span: sp,
        };
        let vars = BTreeMap::from([("c".to_owned(), ResolvedType::Entity("S.Child".to_owned()))]);
        let expected_elem =
            ResolvedType::Option(Box::new(ResolvedType::Entity("S.Child".to_owned())));
        assert_eq!(
            infer_expr_ty(&ir, "L", &[], &list_expr, &vars),
            Some(ResolvedType::List(Box::new(expected_elem.clone())))
        );
        assert_eq!(
            infer_expr_ty(&ir, "L", &[], &set_expr, &vars),
            Some(ResolvedType::Set(Box::new(expected_elem)))
        );
        Ok(())
    }

    #[test]
    fn analyze_type_quant_polarity_handles_view_reuse_bin_in_recursion_and_col_quant()
    -> Result<(), String> {
        let ws = "workspace U {\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n}\n"
            .to_owned();
        let sch = "schema S version 1 {\n  data Depth \"depth\" {\n    Zero \"z\";\n    Succ(Depth) \"s\";\n  }\n  entity Parent \"pa\" {\n    mode: Z \"mode\";\n    cap: Z \"cap\";\n    flag: Bool \"flag\";\n  }\n  entity Child \"ch\" {\n    k: Z \"k\";\n    flag: Bool \"flag\";\n  }\n}\n"
            .to_owned();
        let law = r#"
law L using S {
  view v_b(x: Parent): Bool = forall c: Child . c.k <= x.cap;
  view v_a(p: Parent): Bool = if p.mode == 1 then v_b(p) else (not v_b(p));
  view rec_v(d: Depth, x: Parent): Bool =
    match d {
      Zero => forall c: Child . c.k <= x.cap;
      Succ(sub) => rec_v(sub, x);
    };
  view col_ok(xs: List<Z>): Bool = exists z in xs . z > 0;
  invariant required pos_ok(p: Parent) {
    forall c: Child . c.k <= p.cap
  }
  invariant required bad_view_reuse(p: Parent) {
    v_a(p)
  }
  invariant required bin_in_neg(p: Parent) {
    (forall c: Child . c.k <= p.cap) in [false]
  }
  invariant required rec_quant(p: Parent) {
    rec_v(Succ(Zero), p)
  }
  invariant required col_neg_plus_pos(p: Parent) {
    (not col_ok([1, 2])) and (forall c: Child . c.k <= p.cap)
  }
}
"#
        .to_owned();
        let map = "archmap M using S {\n  origin o1 observed via runtime_observation @ \"u.rs:1\";\n  snapshot s1 by o1 { subject p1: Parent { mode = 1; cap = 5; flag = true; } }\n}\n"
            .to_owned();
        let f0 = SourceFile::new(0, "archsig.workspace".to_owned(), ws);
        let f1 = SourceFile::new(1, "a.atoms".to_owned(), sch);
        let f2 = SourceFile::new(2, "a.law".to_owned(), law);
        let f3 = SourceFile::new(3, "a.archmap".to_owned(), map);
        let pw = parse_workspace_file(&f0).map_err(|e| format!("{e:?}"))?;
        let ps = parse_schema_file(&f1).map_err(|e| format!("{e:?}"))?;
        let pl = parse_law_file(&f2).map_err(|e| format!("{e:?}"))?;
        let pm = parse_archmap_file(&f3).map_err(|e| format!("{e:?}"))?;
        let checked = check_bundle(vec![f0, f1, f2, f3], &pw, &[ps], &[pl], &[pm], None)
            .map_err(|e| format!("{e:?}"))?;
        let ir = archsig_ir::lower_bundle(&checked, None).map_err(|e| format!("{e:?}"))?;
        let check = |name: &str| -> Result<(usize, bool), String> {
            let q = format!("L.{name}");
            let inv = ir
                .constraint_system
                .invariants
                .get(&q)
                .ok_or_else(|| format!("missing inv {q}"))?;
            Ok(analyze_type_quant_polarity(&ir, inv))
        };
        assert_eq!(check("pos_ok")?, (1, false));
        assert_eq!(check("bad_view_reuse")?, (2, true));
        assert_eq!(check("bin_in_neg")?, (1, true));
        assert_eq!(check("rec_quant")?, (2, true));
        assert_eq!(check("col_neg_plus_pos")?, (1, false));
        Ok(())
    }
}
