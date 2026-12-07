//! Typed cross-entity invariant support analysis and expose support collection.

use crate::inv_subject_collect::{expr_mentions_any_var, peel_option_ty};
use crate::inv_type_infer::{
    bind_var_opt, collect_pattern_vars, infer_expr_ty, resolve_type_expr_ir, resolve_view_ir,
};
use crate::plan_obs_interp_lower::resolve_entity_type_name;
use archsig_ir::model::{IrExpose, IrSubject, IrView};
use archsig_ir::{IrInvariant, UnifiedIr};
use archsig_lang::ast::expr::{BinaryOp, Expr, ExprKind, QuantDomain};
use archsig_lang::ast::law::ExposeClause;
use archsig_lang::check::schema::ResolvedType;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, Default)]
pub(crate) struct InvSupportInfo {
    pub support_fields: BTreeSet<(String, String)>,
    pub has_quant: bool,
    pub quant_domain_entities: BTreeSet<String>,
    pub has_nested_root_owned_all: bool,
    pub has_unscoped_branch_in_quant: bool,
    pub branch_guard_fields: BTreeSet<(String, String)>,
    pub outer_branch_guard_fields: BTreeSet<(String, String)>,
    pub quant_guard_fields: BTreeSet<(String, String)>,
    pub quant_non_guard_fields: BTreeSet<(String, String)>,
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
        ..InvSupportInfo::default()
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
    let mut vctx = SupportWalkCtx::new(
        ir,
        using_schemas,
        &mut visited_views,
        &mut view_has_type_quant,
        &mut info,
        root_param,
    );
    visit_expr(&mut vctx, &inv.module, &inv.raw_ast.body, &mut vars);
    if let Some(w) = &inv.raw_ast.when_expr {
        let bg = !vctx.info.quant_domain_entities.is_empty();
        visit_with_guards(&mut vctx, &inv.module, w, &mut vars, bg, false);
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
    let mut vctx = SupportWalkCtx::new(
        ir,
        using_schemas,
        &mut visited_views,
        &mut view_has_type_quant,
        &mut info,
        None,
    );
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

type ViewVisitKey = (String, bool, bool, bool, Vec<bool>, Vec<bool>);
type ViewOutcome = (bool, Vec<bool>);

struct SupportWalkCtx<'a> {
    ir: &'a UnifiedIr,
    using_schemas: &'a [String],
    visited_views: &'a mut BTreeSet<ViewVisitKey>,
    view_stack: Vec<ViewVisitKey>,
    scc_touched: BTreeSet<ViewVisitKey>,
    scc_pass_done: BTreeSet<ViewVisitKey>,
    scc_hit_cycle: bool,
    scc_changed: bool,
    mixed_view_guards: BTreeMap<(String, Vec<bool>), Vec<bool>>,
    view_has_type_quant: &'a mut BTreeMap<ViewVisitKey, ViewOutcome>,
    info: &'a mut InvSupportInfo,
    root_param: Option<(&'a str, &'a str)>,
    in_view: bool,
    in_type_quant: bool,
    in_branch_guard: bool,
    in_quant_guard: bool,
    tq_vars: BTreeSet<String>,
    type_quant_vars: BTreeSet<String>,
    let_bound_vars: BTreeSet<String>,
    view_param_indices: BTreeMap<String, usize>,
    view_guard_params: Vec<bool>,
}

impl<'a> SupportWalkCtx<'a> {
    fn new(
        ir: &'a UnifiedIr,
        using_schemas: &'a [String],
        visited_views: &'a mut BTreeSet<ViewVisitKey>,
        view_has_type_quant: &'a mut BTreeMap<ViewVisitKey, ViewOutcome>,
        info: &'a mut InvSupportInfo,
        root_param: Option<(&'a str, &'a str)>,
    ) -> Self {
        Self {
            ir,
            using_schemas,
            visited_views,
            view_stack: Vec::new(),
            scc_touched: BTreeSet::new(),
            scc_pass_done: BTreeSet::new(),
            scc_hit_cycle: false,
            scc_changed: false,
            mixed_view_guards: BTreeMap::new(),
            view_has_type_quant,
            info,
            root_param,
            in_view: false,
            in_type_quant: false,
            in_branch_guard: false,
            in_quant_guard: false,
            tq_vars: BTreeSet::new(),
            type_quant_vars: BTreeSet::new(),
            let_bound_vars: BTreeSet::new(),
            view_param_indices: BTreeMap::new(),
            view_guard_params: Vec::new(),
        }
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

fn visit_with_guards(
    vctx: &mut SupportWalkCtx<'_>,
    module_name: &str,
    expr: &Expr,
    vars: &mut BTreeMap<String, ResolvedType>,
    bg: bool,
    qg: bool,
) -> bool {
    let (saved_bg, saved_qg) = (vctx.in_branch_guard, vctx.in_quant_guard);
    vctx.in_branch_guard |= bg;
    vctx.in_quant_guard |= qg;
    let res = visit_expr(vctx, module_name, expr, vars);
    vctx.in_branch_guard = saved_bg;
    vctx.in_quant_guard = saved_qg;
    res
}

fn visit_mixed_branch_guard(
    vctx: &mut SupportWalkCtx<'_>,
    module_name: &str,
    expr: &Expr,
    vars: &mut BTreeMap<String, ResolvedType>,
) {
    if !expr_mentions_any_var(expr, &vctx.type_quant_vars) {
        visit_with_guards(vctx, module_name, expr, vars, true, vctx.in_type_quant);
        return;
    }
    match &expr.kind {
        ExprKind::Unit
        | ExprKind::Bool(_)
        | ExprKind::String(_)
        | ExprKind::Int(_)
        | ExprKind::Rat { .. }
        | ExprKind::Fp(_)
        | ExprKind::None
        | ExprKind::Var(_)
        | ExprKind::Ctor(_)
        | ExprKind::QualDecl(_) => {}
        ExprKind::FieldAccess { target, .. }
        | ExprKind::OwnedAll { owner: target, .. }
        | ExprKind::Some(target)
        | ExprKind::Annotated { expr: target, .. }
        | ExprKind::Count(target)
        | ExprKind::Sum(target)
        | ExprKind::Rem { expr: target, .. }
        | ExprKind::TupleIndex { target, .. }
        | ExprKind::Pow { base: target, .. }
        | ExprKind::Unary { expr: target, .. } => {
            visit_mixed_branch_guard(vctx, module_name, target, vars);
        }
        ExprKind::Tuple(xs) | ExprKind::ListLit(xs) | ExprKind::SetLit(xs) => {
            for x in xs {
                visit_mixed_branch_guard(vctx, module_name, x, vars);
            }
        }
        ExprKind::Call { callee, args } => {
            if let Some(vw) = resolve_view_callee(vctx.ir, module_name, callee, vars) {
                for a in args {
                    visit_mixed_branch_guard(vctx, module_name, a, vars);
                }
                let arg_tqv_mask: Vec<bool> = args
                    .iter()
                    .map(|a| expr_mentions_any_var(a, &vctx.type_quant_vars))
                    .collect();
                let mkey = (vw.qname.clone(), arg_tqv_mask.clone());
                let guard_params = if let Some(cached) = vctx.mixed_view_guards.get(&mkey) {
                    cached.clone()
                } else {
                    vctx.mixed_view_guards
                        .insert(mkey.clone(), vec![false; vw.params.len()]);
                    let saved_in_view = vctx.in_view;
                    let saved_tqv = std::mem::take(&mut vctx.type_quant_vars);
                    let saved_let = std::mem::take(&mut vctx.let_bound_vars);
                    let saved_vparams = std::mem::take(&mut vctx.view_param_indices);
                    let saved_vguards = std::mem::replace(
                        &mut vctx.view_guard_params,
                        vec![false; vw.params.len()],
                    );
                    vctx.in_view = true;
                    let mut sub_vars = BTreeMap::new();
                    for (idx, (p, pty)) in vw.params.iter().enumerate() {
                        sub_vars.insert(p.clone(), pty.clone());
                        vctx.view_param_indices.insert(p.clone(), idx);
                        if arg_tqv_mask.get(idx).copied().unwrap_or(false) {
                            vctx.type_quant_vars.insert(p.clone());
                        }
                    }
                    visit_mixed_branch_guard(vctx, &vw.module, &vw.raw_ast.body, &mut sub_vars);
                    let gp = std::mem::replace(&mut vctx.view_guard_params, saved_vguards);
                    vctx.view_param_indices = saved_vparams;
                    vctx.in_view = saved_in_view;
                    vctx.type_quant_vars = saved_tqv;
                    vctx.let_bound_vars = saved_let;
                    vctx.mixed_view_guards.insert(mkey, gp.clone());
                    gp
                };
                for (idx, a) in args.iter().enumerate() {
                    if guard_params.get(idx).copied().unwrap_or(false) {
                        visit_with_guards(vctx, module_name, a, vars, true, vctx.in_type_quant);
                    }
                }
            } else {
                visit_mixed_branch_guard(vctx, module_name, callee, vars);
                for a in args {
                    visit_mixed_branch_guard(vctx, module_name, a, vars);
                }
            }
        }
        ExprKind::Index {
            target: a,
            index: b,
        }
        | ExprKind::Binary { lhs: a, rhs: b, .. } => {
            visit_mixed_branch_guard(vctx, module_name, a, vars);
            visit_mixed_branch_guard(vctx, module_name, b, vars);
        }
        ExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            visit_mixed_branch_guard(vctx, module_name, cond, vars);
            visit_mixed_branch_guard(vctx, module_name, then_branch, vars);
            visit_mixed_branch_guard(vctx, module_name, else_branch, vars);
        }
        ExprKind::Let { name, value, body } => {
            visit_mixed_branch_guard(vctx, module_name, value, vars);
            let val_tqv = expr_mentions_any_var(value, &vctx.type_quant_vars);
            let saved = vars.get(name).cloned();
            let vt = infer_expr_ty(vctx.ir, module_name, vctx.using_schemas, value, vars);
            bind_var_opt(vars, name.clone(), vt);
            let was_tqv = set_tq_var(&mut vctx.type_quant_vars, name, val_tqv);
            let was_let = set_tq_var(&mut vctx.let_bound_vars, name, !val_tqv);
            visit_mixed_branch_guard(vctx, module_name, body, vars);
            restore_tq_var(&mut vctx.let_bound_vars, name, was_let);
            restore_tq_var(&mut vctx.type_quant_vars, name, was_tqv);
            restore_var(vars, name, saved);
        }
        ExprKind::Match { scrutinee, arms } => {
            visit_mixed_branch_guard(vctx, module_name, scrutinee, vars);
            let scr_tqv = expr_mentions_any_var(scrutinee, &vctx.type_quant_vars);
            let scr_ty = infer_expr_ty(vctx.ir, module_name, vctx.using_schemas, scrutinee, vars);
            for arm in arms {
                let mut bound = Vec::new();
                collect_pattern_vars(vctx.ir, &arm.pattern, scr_ty.as_ref(), &mut bound);
                let mut saved = Vec::new();
                for (k, t) in bound {
                    let ptqv = set_tq_var(&mut vctx.type_quant_vars, &k, scr_tqv);
                    let plet = set_tq_var(&mut vctx.let_bound_vars, &k, !scr_tqv);
                    saved.push((k.clone(), vars.get(&k).cloned(), ptqv, plet));
                    bind_var_opt(vars, k, t);
                }
                visit_mixed_branch_guard(vctx, module_name, &arm.body, vars);
                for (k, prev, ptqv, plet) in saved {
                    restore_tq_var(&mut vctx.let_bound_vars, &k, plet);
                    restore_tq_var(&mut vctx.type_quant_vars, &k, ptqv);
                    restore_var(vars, &k, prev);
                }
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
            visit_mixed_branch_guard(vctx, module_name, iter, vars);
            let iter_tqv = expr_mentions_any_var(iter, &vctx.type_quant_vars);
            let saved = vars.get(var).cloned();
            let item_ty = match infer_expr_ty(vctx.ir, module_name, vctx.using_schemas, iter, vars)
            {
                Some(ResolvedType::List(t) | ResolvedType::Set(t)) => Some(*t),
                _ => None,
            };
            bind_var_opt(vars, var.clone(), item_ty);
            let was_tqv = set_tq_var(&mut vctx.type_quant_vars, var, iter_tqv);
            let was_let = set_tq_var(&mut vctx.let_bound_vars, var, !iter_tqv);
            if let Some(f) = filter {
                visit_mixed_branch_guard(vctx, module_name, f, vars);
            }
            visit_mixed_branch_guard(vctx, module_name, elem, vars);
            restore_tq_var(&mut vctx.let_bound_vars, var, was_let);
            restore_tq_var(&mut vctx.type_quant_vars, var, was_tqv);
            restore_var(vars, var, saved);
        }
        ExprKind::Quant {
            var, domain, body, ..
        } => {
            let (is_tq, col_tqv, elem_ty) = match domain {
                QuantDomain::Type(te) => (
                    true,
                    false,
                    resolve_type_expr_ir(vctx.ir, vctx.using_schemas, te),
                ),
                QuantDomain::Collection(col) => {
                    visit_mixed_branch_guard(vctx, module_name, col, vars);
                    let ctqv = expr_mentions_any_var(col, &vctx.type_quant_vars);
                    let rt =
                        match infer_expr_ty(vctx.ir, module_name, vctx.using_schemas, col, vars) {
                            Some(ResolvedType::List(t) | ResolvedType::Set(t)) => Some(*t),
                            _ => None,
                        };
                    (false, ctqv, rt)
                }
            };
            let saved = vars.get(var).cloned();
            bind_var_opt(vars, var.clone(), elem_ty);
            let was_tqv = set_tq_var(&mut vctx.type_quant_vars, var, is_tq || col_tqv);
            let was_let = set_tq_var(&mut vctx.let_bound_vars, var, !is_tq && !col_tqv);
            visit_mixed_branch_guard(vctx, module_name, body, vars);
            restore_tq_var(&mut vctx.let_bound_vars, var, was_let);
            restore_tq_var(&mut vctx.type_quant_vars, var, was_tqv);
            restore_var(vars, var, saved);
        }
    }
}

fn resolve_view_callee<'a>(
    ir: &'a UnifiedIr,
    module_name: &str,
    callee: &Expr,
    vars: &BTreeMap<String, ResolvedType>,
) -> Option<&'a IrView> {
    match &callee.kind {
        ExprKind::Var(name) if !vars.contains_key(name) => {
            resolve_view_ir(ir, module_name, None, name)
        }
        ExprKind::QualDecl(dr) => resolve_view_ir(ir, module_name, dr.module.as_deref(), &dr.name),
        _ => None,
    }
}

fn eval_view_one_pass(
    vctx: &mut SupportWalkCtx<'_>,
    vw: &IrView,
    key: &ViewVisitKey,
) -> ViewOutcome {
    let saved_in_view = vctx.in_view;
    let saved_tq = std::mem::take(&mut vctx.tq_vars);
    let saved_tqv = std::mem::take(&mut vctx.type_quant_vars);
    let saved_let = std::mem::take(&mut vctx.let_bound_vars);
    let saved_vparams = std::mem::take(&mut vctx.view_param_indices);
    let saved_vguards =
        std::mem::replace(&mut vctx.view_guard_params, vec![false; vw.params.len()]);
    vctx.in_view = true;
    let mut sub_vars = BTreeMap::new();
    for (idx, (p, pty)) in vw.params.iter().enumerate() {
        sub_vars.insert(p.clone(), pty.clone());
        vctx.view_param_indices.insert(p.clone(), idx);
        if key.4.get(idx).copied().unwrap_or(false) {
            vctx.tq_vars.insert(p.clone());
        }
        if key.5.get(idx).copied().unwrap_or(false) {
            vctx.type_quant_vars.insert(p.clone());
        }
    }
    let has_tq = visit_expr(vctx, &vw.module, &vw.raw_ast.body, &mut sub_vars);
    let guard_params = std::mem::replace(&mut vctx.view_guard_params, saved_vguards);
    vctx.view_param_indices = saved_vparams;
    vctx.in_view = saved_in_view;
    vctx.tq_vars = saved_tq;
    vctx.type_quant_vars = saved_tqv;
    vctx.let_bound_vars = saved_let;
    let prev = vctx
        .view_has_type_quant
        .get(key)
        .cloned()
        .unwrap_or_else(|| (false, vec![false; vw.params.len()]));
    let merged_gp: Vec<bool> = (0..guard_params.len().max(prev.1.len()))
        .map(|i| {
            prev.1.get(i).copied().unwrap_or(false) || guard_params.get(i).copied().unwrap_or(false)
        })
        .collect();
    let next = (prev.0 || has_tq, merged_gp);
    if next != prev {
        vctx.scc_changed = true;
    }
    vctx.view_has_type_quant.insert(key.clone(), next.clone());
    next
}

fn visit_view_if_new(
    vctx: &mut SupportWalkCtx<'_>,
    vw: &IrView,
    arg_tq_mask: Vec<bool>,
    arg_tqv_mask: Vec<bool>,
) -> ViewOutcome {
    let key = (
        vw.qname.clone(),
        vctx.in_type_quant,
        vctx.in_branch_guard,
        vctx.in_quant_guard,
        arg_tq_mask,
        arg_tqv_mask,
    );
    if vctx.visited_views.contains(&key) {
        return vctx
            .view_has_type_quant
            .get(&key)
            .cloned()
            .unwrap_or((false, Vec::new()));
    }
    if vctx.view_stack.contains(&key) {
        vctx.scc_hit_cycle = true;
        return vctx
            .view_has_type_quant
            .get(&key)
            .cloned()
            .unwrap_or_else(|| (false, vec![false; vw.params.len()]));
    }
    if !vctx.view_stack.is_empty() {
        if vctx.scc_pass_done.contains(&key) {
            return vctx
                .view_has_type_quant
                .get(&key)
                .cloned()
                .unwrap_or_else(|| (false, vec![false; vw.params.len()]));
        }
        vctx.view_has_type_quant
            .entry(key.clone())
            .or_insert_with(|| (false, vec![false; vw.params.len()]));
        vctx.view_stack.push(key.clone());
        vctx.scc_touched.insert(key.clone());
        let out = eval_view_one_pass(vctx, vw, &key);
        vctx.view_stack.pop();
        vctx.scc_pass_done.insert(key);
        return out;
    }
    vctx.scc_touched.clear();
    vctx.scc_hit_cycle = false;
    vctx.view_has_type_quant
        .entry(key.clone())
        .or_insert_with(|| (false, vec![false; vw.params.len()]));
    for _ in 0..64 {
        vctx.scc_pass_done.clear();
        vctx.scc_changed = false;
        vctx.view_stack.push(key.clone());
        vctx.scc_touched.insert(key.clone());
        let _ = eval_view_one_pass(vctx, vw, &key);
        vctx.view_stack.pop();
        if !vctx.scc_hit_cycle || !vctx.scc_changed {
            break;
        }
    }
    for k in std::mem::take(&mut vctx.scc_touched) {
        vctx.visited_views.insert(k);
    }
    vctx.view_has_type_quant
        .get(&key)
        .cloned()
        .unwrap_or((false, Vec::new()))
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
            if vctx.in_branch_guard {
                if vctx.let_bound_vars.contains(name) {
                    vctx.info.has_unscoped_branch_in_quant = true;
                } else if let Some(&idx) = vctx.view_param_indices.get(name)
                    && let Some(slot) = vctx.view_guard_params.get_mut(idx)
                {
                    *slot = true;
                }
            }
            if vctx.tq_vars.contains(name) {
                true
            } else if vars.contains_key(name) {
                false
            } else if let Some(vw) = resolve_view_ir(vctx.ir, module_name, None, name) {
                visit_view_if_new(vctx, vw, Vec::new(), Vec::new()).0
            } else {
                false
            }
        }
        ExprKind::QualDecl(dr) => {
            if let Some(vw) = resolve_view_ir(vctx.ir, module_name, dr.module.as_deref(), &dr.name)
            {
                visit_view_if_new(vctx, vw, Vec::new(), Vec::new()).0
            } else {
                false
            }
        }
        ExprKind::FieldAccess { target, field, .. } => {
            let has_tq = visit_expr(vctx, module_name, target, vars);
            if let Some(tt) = infer_expr_ty(vctx.ir, module_name, vctx.using_schemas, target, vars)
                && let Some(tq) = resolve_entity_type_name(&tt)
            {
                let pair = (tq.to_owned(), field.clone());
                vctx.info.support_fields.insert(pair.clone());
                if vctx.in_branch_guard {
                    vctx.info.branch_guard_fields.insert(pair.clone());
                    if !vctx.in_type_quant {
                        vctx.info.outer_branch_guard_fields.insert(pair.clone());
                    }
                }
                if vctx.in_type_quant {
                    if vctx.in_quant_guard {
                        vctx.info.quant_guard_fields.insert(pair);
                    } else {
                        vctx.info.quant_non_guard_fields.insert(pair);
                    }
                }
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
            let iter_tqv = expr_mentions_any_var(iter, &vctx.type_quant_vars);
            let saved = vars.get(var).cloned();
            let item_ty = match infer_expr_ty(vctx.ir, module_name, vctx.using_schemas, iter, vars)
            {
                Some(ResolvedType::List(t) | ResolvedType::Set(t)) => Some(*t),
                _ => None,
            };
            bind_var_opt(vars, var.clone(), item_ty);
            let was_tq = set_tq_var(&mut vctx.tq_vars, var, i_has);
            let was_tqv = set_tq_var(&mut vctx.type_quant_vars, var, iter_tqv);
            let was_let = set_tq_var(&mut vctx.let_bound_vars, var, !iter_tqv);
            let f_has = filter.as_ref().is_some_and(|f| {
                visit_with_guards(vctx, module_name, f, vars, false, vctx.in_type_quant)
            });
            let e_has = visit_expr(vctx, module_name, elem, vars);
            let guard_comp = vctx.in_type_quant || f_has || e_has;
            if guard_comp {
                if vctx.in_type_quant {
                    if let Some(f) = filter {
                        visit_mixed_branch_guard(vctx, module_name, f, vars);
                    }
                } else {
                    visit_with_guards(vctx, module_name, iter, vars, true, false);
                    if let Some(f) = filter {
                        visit_with_guards(vctx, module_name, f, vars, true, false);
                    }
                }
            }
            restore_tq_var(&mut vctx.let_bound_vars, var, was_let);
            restore_tq_var(&mut vctx.type_quant_vars, var, was_tqv);
            restore_tq_var(&mut vctx.tq_vars, var, was_tq);
            restore_var(vars, var, saved);
            if guard_comp && vctx.in_type_quant {
                visit_mixed_branch_guard(vctx, module_name, iter, vars);
            }
            i_has || f_has || e_has
        }
        ExprKind::Call { callee, args } => {
            let mut arg_mask = Vec::with_capacity(args.len());
            let mut arg_tqv_mask = Vec::with_capacity(args.len());
            for a in args {
                arg_mask.push(visit_expr(vctx, module_name, a, vars));
                arg_tqv_mask.push(expr_mentions_any_var(a, &vctx.type_quant_vars));
            }
            let view_opt = resolve_view_callee(vctx.ir, module_name, callee, vars);
            if let Some(vw) = view_opt {
                let (has_tq, guard_params) = visit_view_if_new(vctx, vw, arg_mask, arg_tqv_mask);
                for (idx, a) in args.iter().enumerate() {
                    if guard_params.get(idx).copied().unwrap_or(false) {
                        visit_with_guards(vctx, module_name, a, vars, true, false);
                    }
                }
                has_tq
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
            let inner_guard = vctx.in_type_quant
                && matches!(op, BinaryOp::And | BinaryOp::Or | BinaryOp::Implies)
                && !vctx.type_quant_vars.is_empty();
            let lhs_bg = inner_guard && !expr_mentions_any_var(lhs, &vctx.type_quant_vars);
            let rhs_bg = inner_guard && !expr_mentions_any_var(rhs, &vctx.type_quant_vars);
            let lhs_qg = vctx.in_type_quant && *op == BinaryOp::Implies;
            let l_has = visit_with_guards(vctx, module_name, lhs, vars, lhs_bg, lhs_qg);
            let r_has = visit_with_guards(vctx, module_name, rhs, vars, rhs_bg, false);
            if inner_guard {
                if !lhs_bg {
                    visit_mixed_branch_guard(vctx, module_name, lhs, vars);
                }
                if !rhs_bg && matches!(op, BinaryOp::And | BinaryOp::Or) {
                    visit_mixed_branch_guard(vctx, module_name, rhs, vars);
                }
            }
            let combined = l_has || r_has;
            if !vctx.in_type_quant
                && combined
                && matches!(
                    op,
                    BinaryOp::And
                        | BinaryOp::Or
                        | BinaryOp::Implies
                        | BinaryOp::Eq
                        | BinaryOp::NotEq
                )
            {
                if l_has && r_has {
                    vctx.info.has_unscoped_branch_in_quant = true;
                } else if l_has {
                    visit_with_guards(vctx, module_name, rhs, vars, true, false);
                } else if r_has {
                    visit_with_guards(vctx, module_name, lhs, vars, true, false);
                }
            }
            combined
        }
        ExprKind::Let { name, value, body } => {
            let v_has = visit_expr(vctx, module_name, value, vars);
            let val_tqv = expr_mentions_any_var(value, &vctx.type_quant_vars);
            let saved = vars.get(name).cloned();
            let vt = infer_expr_ty(vctx.ir, module_name, vctx.using_schemas, value, vars);
            bind_var_opt(vars, name.clone(), vt);
            let was_tq = set_tq_var(&mut vctx.tq_vars, name, v_has);
            let was_tqv = set_tq_var(&mut vctx.type_quant_vars, name, val_tqv);
            let was_let = set_tq_var(&mut vctx.let_bound_vars, name, !val_tqv);
            let b_has = visit_expr(vctx, module_name, body, vars);
            restore_tq_var(&mut vctx.let_bound_vars, name, was_let);
            restore_tq_var(&mut vctx.type_quant_vars, name, was_tqv);
            restore_tq_var(&mut vctx.tq_vars, name, was_tq);
            restore_var(vars, name, saved);
            v_has || b_has
        }
        ExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let t_has = visit_expr(vctx, module_name, then_branch, vars);
            let e_has = visit_expr(vctx, module_name, else_branch, vars);
            let cond_is_bg = !vctx.in_type_quant && (t_has || e_has);
            let c_has = visit_with_guards(
                vctx,
                module_name,
                cond,
                vars,
                cond_is_bg,
                vctx.in_type_quant,
            );
            if vctx.in_type_quant {
                visit_mixed_branch_guard(vctx, module_name, cond, vars);
            }
            c_has || t_has || e_has
        }
        ExprKind::Match { scrutinee, arms } => {
            let scr_tqv = expr_mentions_any_var(scrutinee, &vctx.type_quant_vars);
            let s_has = visit_with_guards(
                vctx,
                module_name,
                scrutinee,
                vars,
                false,
                vctx.in_type_quant,
            );
            if vctx.in_type_quant {
                visit_mixed_branch_guard(vctx, module_name, scrutinee, vars);
            }
            let scr_ty = infer_expr_ty(vctx.ir, module_name, vctx.using_schemas, scrutinee, vars);
            let mut arms_has = false;
            for arm in arms {
                let mut bound = Vec::new();
                collect_pattern_vars(vctx.ir, &arm.pattern, scr_ty.as_ref(), &mut bound);
                let mut saved = Vec::new();
                for (k, t) in bound {
                    let prev_tq = set_tq_var(&mut vctx.tq_vars, &k, s_has);
                    let prev_tqv = set_tq_var(&mut vctx.type_quant_vars, &k, scr_tqv);
                    let prev_let = set_tq_var(&mut vctx.let_bound_vars, &k, !scr_tqv);
                    saved.push((
                        k.clone(),
                        vars.get(&k).cloned(),
                        prev_tq,
                        prev_tqv,
                        prev_let,
                    ));
                    bind_var_opt(vars, k, t);
                }
                arms_has |= visit_expr(vctx, module_name, &arm.body, vars);
                for (k, prev, prev_tq, prev_tqv, prev_let) in saved {
                    restore_tq_var(&mut vctx.let_bound_vars, &k, prev_let);
                    restore_tq_var(&mut vctx.type_quant_vars, &k, prev_tqv);
                    restore_tq_var(&mut vctx.tq_vars, &k, prev_tq);
                    restore_var(vars, &k, prev);
                }
            }
            if !vctx.in_type_quant && arms_has {
                visit_with_guards(vctx, module_name, scrutinee, vars, true, false);
            }
            s_has || arms_has
        }
        ExprKind::Quant {
            var, domain, body, ..
        } => {
            vctx.info.has_quant = true;
            let saved_in_quant = vctx.in_type_quant;
            let (is_type_q, col_has, col_tqv, elem_ty) = match domain {
                QuantDomain::Type(te) => {
                    vctx.in_type_quant = true;
                    let resolved = resolve_type_expr_ir(vctx.ir, vctx.using_schemas, te);
                    if let Some(rt) = &resolved
                        && let Some(eq) = resolve_entity_type_name(peel_option_ty(rt))
                    {
                        vctx.info.quant_domain_entities.insert(eq.to_owned());
                    }
                    (true, false, false, resolved)
                }
                QuantDomain::Collection(col) => {
                    let c_has = visit_expr(vctx, module_name, col, vars);
                    let c_tqv = expr_mentions_any_var(col, &vctx.type_quant_vars);
                    let resolved =
                        match infer_expr_ty(vctx.ir, module_name, vctx.using_schemas, col, vars) {
                            Some(ResolvedType::List(t) | ResolvedType::Set(t)) => Some(*t),
                            _ => None,
                        };
                    (false, c_has, c_tqv, resolved)
                }
            };
            let saved = vars.get(var).cloned();
            bind_var_opt(vars, var.clone(), elem_ty);
            let was_tq = set_tq_var(&mut vctx.tq_vars, var, !is_type_q && col_has);
            let was_tqv = set_tq_var(&mut vctx.type_quant_vars, var, is_type_q || col_tqv);
            let was_let = set_tq_var(&mut vctx.let_bound_vars, var, !is_type_q && !col_tqv);
            let body_has = visit_expr(vctx, module_name, body, vars);
            restore_tq_var(&mut vctx.let_bound_vars, var, was_let);
            restore_tq_var(&mut vctx.type_quant_vars, var, was_tqv);
            restore_tq_var(&mut vctx.tq_vars, var, was_tq);
            restore_var(vars, var, saved);
            vctx.in_type_quant = saved_in_quant;
            if let QuantDomain::Collection(col) = domain
                && (saved_in_quant || body_has)
            {
                if saved_in_quant {
                    visit_mixed_branch_guard(vctx, module_name, col, vars);
                } else {
                    visit_with_guards(vctx, module_name, col, vars, true, false);
                }
            }
            is_type_q || col_has || body_has
        }
    }
}
