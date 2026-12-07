//! Mixed type-quantifier and outer branch-guard analysis for invariant support.

use crate::inv_subject_collect::expr_mentions_any_var;
use crate::inv_support::{
    SupportWalkCtx, resolve_view_callee, restore_tq_var, restore_var, set_tq_var, visit_with_guards,
};
use crate::inv_type_infer::{
    bind_var_opt, collect_pattern_vars, infer_expr_ty, resolve_type_expr_ir, resolve_view_ir,
};
use crate::plan_obs_interp_lower::resolve_entity_type_name;
use archsig_ir::model::IrView;
use archsig_lang::ast::expr::{Expr, ExprKind, QuantDomain};
use archsig_lang::check::schema::ResolvedType;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct MixedGuardSummary {
    pub fields: BTreeSet<(String, String)>,
    pub unscoped: bool,
    pub view_params: BTreeSet<usize>,
    pub tqv_view_params: BTreeSet<usize>,
    pub may_be_non_tqv_val: bool,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct MixedViewOutcome {
    pub body_summary: MixedGuardSummary,
    pub guard_params: Vec<bool>,
    pub used_tqv_params: Vec<bool>,
    pub returns_non_tqv: bool,
}

pub(crate) fn emit_branch_guard_field(vctx: &mut SupportWalkCtx<'_>, pair: (String, String)) {
    if let Some(sink) = vctx.capture_sink.as_mut() {
        sink.fields.insert(pair);
        return;
    }
    vctx.info.branch_guard_fields.insert(pair.clone());
    if !vctx.in_type_quant {
        vctx.info.outer_branch_guard_fields.insert(pair);
    }
}

pub(crate) fn emit_branch_guard_unscoped(vctx: &mut SupportWalkCtx<'_>) {
    if let Some(sink) = vctx.capture_sink.as_mut() {
        sink.unscoped = true;
    } else {
        vctx.info.has_unscoped_branch_in_quant = true;
    }
}

pub(crate) fn emit_branch_guard_view_param(vctx: &mut SupportWalkCtx<'_>, idx: usize) {
    if let Some(sink) = vctx.capture_sink.as_mut() {
        sink.view_params.insert(idx);
        return;
    }
    if let Some(slot) = vctx.view_guard_params.get_mut(idx) {
        *slot = true;
    }
}

fn emit_branch_guard_tqv_view_param(vctx: &mut SupportWalkCtx<'_>, idx: usize) {
    if let Some(sink) = vctx.capture_sink.as_mut() {
        sink.tqv_view_params.insert(idx);
        return;
    }
    if let Some(slot) = vctx.view_used_tqv_params.get_mut(idx) {
        *slot = true;
    }
}

pub(crate) fn emit_mixed_guard_summary(vctx: &mut SupportWalkCtx<'_>, sum: &MixedGuardSummary) {
    for pair in &sum.fields {
        emit_branch_guard_field(vctx, pair.clone());
    }
    if sum.unscoped {
        emit_branch_guard_unscoped(vctx);
    }
    for &idx in &sum.view_params {
        emit_branch_guard_view_param(vctx, idx);
    }
    for &idx in &sum.tqv_view_params {
        emit_branch_guard_tqv_view_param(vctx, idx);
    }
}

pub(crate) fn restore_mixed_var_guard(
    mvars: &mut BTreeMap<String, MixedGuardSummary>,
    name: &str,
    prev: Option<MixedGuardSummary>,
) {
    match prev {
        Some(sum) => {
            mvars.insert(name.to_owned(), sum);
        }
        None => {
            mvars.remove(name);
        }
    }
}

pub(crate) fn set_mixed_var_guard(
    mvars: &mut BTreeMap<String, MixedGuardSummary>,
    name: &str,
    summary: Option<MixedGuardSummary>,
) -> Option<MixedGuardSummary> {
    let prev = mvars.get(name).cloned();
    restore_mixed_var_guard(mvars, name, summary);
    prev
}

pub(crate) fn capture_mixed_guard_summary(
    vctx: &mut SupportWalkCtx<'_>,
    module_name: &str,
    expr: &Expr,
    vars: &mut BTreeMap<String, ResolvedType>,
) -> MixedGuardSummary {
    let saved_sink = vctx.capture_sink.replace(MixedGuardSummary::default());
    let saved_visited = std::mem::take(vctx.visited_views);
    let saved_vhtq = std::mem::take(vctx.view_has_type_quant);
    let saved_view_stack = std::mem::take(&mut vctx.view_stack);
    let saved_scc_touched = std::mem::take(&mut vctx.scc_touched);
    let saved_scc_done = std::mem::take(&mut vctx.scc_pass_done);
    let saved_scc_cycle = vctx.scc_hit_cycle;
    let saved_scc_changed = vctx.scc_changed;
    let saved_in_bg = vctx.in_branch_guard;
    let saved_in_qg = vctx.in_quant_guard;
    visit_mixed_branch_guard(vctx, module_name, expr, vars);
    vctx.in_branch_guard = saved_in_bg;
    vctx.in_quant_guard = saved_in_qg;
    vctx.scc_changed = saved_scc_changed;
    vctx.scc_hit_cycle = saved_scc_cycle;
    vctx.scc_pass_done = saved_scc_done;
    vctx.scc_touched = saved_scc_touched;
    vctx.view_stack = saved_view_stack;
    *vctx.view_has_type_quant = saved_vhtq;
    *vctx.visited_views = saved_visited;
    let mut captured = vctx.capture_sink.take().unwrap_or_default();
    vctx.capture_sink = saved_sink;
    captured.may_be_non_tqv_val = expr_may_eval_to_non_tqv(vctx, module_name, expr, vars);
    captured
}

fn eval_mixed_view_one_pass(
    vctx: &mut SupportWalkCtx<'_>,
    vw: &IrView,
    key: &(String, Vec<bool>),
) -> MixedViewOutcome {
    let saved_in_view = vctx.in_view;
    let saved_in_tq = vctx.in_type_quant;
    let saved_in_bg = vctx.in_branch_guard;
    let saved_in_qg = vctx.in_quant_guard;
    let saved_tq = std::mem::take(&mut vctx.tq_vars);
    let saved_tqv = std::mem::take(&mut vctx.type_quant_vars);
    let saved_let = std::mem::take(&mut vctx.let_bound_vars);
    let saved_mvars = std::mem::take(&mut vctx.mixed_var_guards);
    let saved_vparams = std::mem::take(&mut vctx.view_param_indices);
    let saved_vguards =
        std::mem::replace(&mut vctx.view_guard_params, vec![false; vw.params.len()]);
    let saved_vtqv_used =
        std::mem::replace(&mut vctx.view_used_tqv_params, vec![false; vw.params.len()]);
    let saved_sink = vctx.capture_sink.replace(MixedGuardSummary::default());
    let saved_visited = std::mem::take(vctx.visited_views);
    let saved_vhtq = std::mem::take(vctx.view_has_type_quant);
    let saved_view_stack = std::mem::take(&mut vctx.view_stack);
    let saved_scc_touched = std::mem::take(&mut vctx.scc_touched);
    let saved_scc_done = std::mem::take(&mut vctx.scc_pass_done);
    let saved_scc_cycle = vctx.scc_hit_cycle;
    let saved_scc_changed = vctx.scc_changed;

    vctx.in_view = true;
    vctx.in_type_quant = true;
    vctx.in_branch_guard = false;
    vctx.in_quant_guard = false;
    let mut sub_vars = BTreeMap::new();
    for (idx, (p, pty)) in vw.params.iter().enumerate() {
        sub_vars.insert(p.clone(), pty.clone());
        vctx.view_param_indices.insert(p.clone(), idx);
        if key.1.get(idx).copied().unwrap_or(false) {
            vctx.type_quant_vars.insert(p.clone());
        }
    }
    visit_mixed_branch_guard(vctx, &vw.module, &vw.raw_ast.body, &mut sub_vars);

    let mut raw_summary = vctx.capture_sink.take().unwrap_or_default();
    vctx.capture_sink = saved_sink;
    let vp_set = std::mem::take(&mut raw_summary.view_params);
    let tqv_vp_set = std::mem::take(&mut raw_summary.tqv_view_params);
    let local_guard_params = std::mem::replace(&mut vctx.view_guard_params, saved_vguards);
    let local_used_tqv = std::mem::replace(&mut vctx.view_used_tqv_params, saved_vtqv_used);
    let cur_returns_non_tqv =
        expr_may_eval_to_non_tqv(vctx, &vw.module, &vw.raw_ast.body, &mut sub_vars);

    vctx.scc_changed = saved_scc_changed;
    vctx.scc_hit_cycle = saved_scc_cycle;
    vctx.scc_pass_done = saved_scc_done;
    vctx.scc_touched = saved_scc_touched;
    vctx.view_stack = saved_view_stack;
    *vctx.view_has_type_quant = saved_vhtq;
    *vctx.visited_views = saved_visited;
    vctx.view_param_indices = saved_vparams;
    vctx.mixed_var_guards = saved_mvars;
    vctx.let_bound_vars = saved_let;
    vctx.type_quant_vars = saved_tqv;
    vctx.tq_vars = saved_tq;
    vctx.in_quant_guard = saved_in_qg;
    vctx.in_branch_guard = saved_in_bg;
    vctx.in_type_quant = saved_in_tq;
    vctx.in_view = saved_in_view;

    let prev = vctx
        .mixed_view_guards
        .get(key)
        .cloned()
        .unwrap_or_else(|| empty_mixed_outcome(vw.params.len()));
    let mut merged_fields = prev.body_summary.fields.clone();
    merged_fields.extend(raw_summary.fields);
    let merged_body = MixedGuardSummary {
        fields: merged_fields,
        unscoped: prev.body_summary.unscoped || raw_summary.unscoped,
        view_params: BTreeSet::new(),
        tqv_view_params: BTreeSet::new(),
        may_be_non_tqv_val: false,
    };
    let gp_len = vw.params.len().max(prev.guard_params.len());
    let merged_gp: Vec<bool> = (0..gp_len)
        .map(|i| {
            prev.guard_params.get(i).copied().unwrap_or(false)
                || local_guard_params.get(i).copied().unwrap_or(false)
                || vp_set.contains(&i)
        })
        .collect();
    let merged_tqv_used: Vec<bool> = (0..gp_len)
        .map(|i| {
            prev.used_tqv_params.get(i).copied().unwrap_or(false)
                || local_used_tqv.get(i).copied().unwrap_or(false)
                || tqv_vp_set.contains(&i)
        })
        .collect();
    let next = MixedViewOutcome {
        body_summary: merged_body,
        guard_params: merged_gp,
        used_tqv_params: merged_tqv_used,
        returns_non_tqv: prev.returns_non_tqv || cur_returns_non_tqv,
    };
    if next != prev {
        vctx.mixed_scc_changed = true;
    }
    vctx.mixed_view_guards.insert(key.clone(), next.clone());
    next
}

fn empty_mixed_outcome(n: usize) -> MixedViewOutcome {
    MixedViewOutcome {
        body_summary: MixedGuardSummary::default(),
        guard_params: vec![false; n],
        used_tqv_params: vec![false; n],
        returns_non_tqv: false,
    }
}

pub(crate) fn expr_may_eval_to_non_tqv(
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
            if vctx.type_quant_vars.contains(name) {
                vctx.mixed_var_guards
                    .get(name)
                    .is_some_and(|s| s.may_be_non_tqv_val)
            } else if vars.contains_key(name) {
                true
            } else if let Some(vw) = resolve_view_ir(vctx.ir, module_name, None, name) {
                visit_mixed_view_scc(vctx, vw, Vec::new()).returns_non_tqv
            } else {
                false
            }
        }
        ExprKind::QualDecl(dr) => {
            resolve_view_ir(vctx.ir, module_name, dr.module.as_deref(), &dr.name)
                .is_some_and(|vw| visit_mixed_view_scc(vctx, vw, Vec::new()).returns_non_tqv)
        }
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
            expr_may_eval_to_non_tqv(vctx, module_name, target, vars)
        }
        ExprKind::Tuple(xs) | ExprKind::ListLit(xs) | ExprKind::SetLit(xs) => xs
            .iter()
            .any(|x| expr_may_eval_to_non_tqv(vctx, module_name, x, vars)),
        ExprKind::Index {
            target: a,
            index: b,
        }
        | ExprKind::Binary { lhs: a, rhs: b, .. } => {
            expr_may_eval_to_non_tqv(vctx, module_name, a, vars)
                || expr_may_eval_to_non_tqv(vctx, module_name, b, vars)
        }
        ExprKind::If {
            then_branch,
            else_branch,
            ..
        } => {
            expr_may_eval_to_non_tqv(vctx, module_name, then_branch, vars)
                || expr_may_eval_to_non_tqv(vctx, module_name, else_branch, vars)
        }
        ExprKind::Call { callee, args } => {
            if let Some(vw) = resolve_view_callee(vctx.ir, module_name, callee, vars) {
                let arg_pure_tqv: Vec<bool> = args
                    .iter()
                    .map(|a| {
                        expr_mentions_any_var(a, &vctx.type_quant_vars)
                            && !expr_may_eval_to_non_tqv(vctx, module_name, a, vars)
                    })
                    .collect();
                visit_mixed_view_scc(vctx, vw, arg_pure_tqv).returns_non_tqv
            } else {
                args.iter()
                    .any(|a| expr_may_eval_to_non_tqv(vctx, module_name, a, vars))
            }
        }
        ExprKind::Let { name, value, body } => {
            let val_tqv = expr_mentions_any_var(value, &vctx.type_quant_vars);
            let val_non_tqv = val_tqv && expr_may_eval_to_non_tqv(vctx, module_name, value, vars);
            let mvar_summary = val_tqv.then(|| MixedGuardSummary {
                may_be_non_tqv_val: val_non_tqv,
                ..MixedGuardSummary::default()
            });
            let saved = vars.get(name).cloned();
            let vt = infer_expr_ty(vctx.ir, module_name, vctx.using_schemas, value, vars);
            bind_var_opt(vars, name.clone(), vt);
            let was_tqv = set_tq_var(&mut vctx.type_quant_vars, name, val_tqv);
            let prev_mvar = set_mixed_var_guard(&mut vctx.mixed_var_guards, name, mvar_summary);
            let res = expr_may_eval_to_non_tqv(vctx, module_name, body, vars);
            restore_mixed_var_guard(&mut vctx.mixed_var_guards, name, prev_mvar);
            restore_tq_var(&mut vctx.type_quant_vars, name, was_tqv);
            restore_var(vars, name, saved);
            res
        }
        ExprKind::Match { scrutinee, arms } => {
            let scr_tqv = expr_mentions_any_var(scrutinee, &vctx.type_quant_vars);
            let scr_non_tqv =
                scr_tqv && expr_may_eval_to_non_tqv(vctx, module_name, scrutinee, vars);
            let scr_sum = scr_tqv.then(|| MixedGuardSummary {
                may_be_non_tqv_val: scr_non_tqv,
                ..MixedGuardSummary::default()
            });
            let scr_ty = infer_expr_ty(vctx.ir, module_name, vctx.using_schemas, scrutinee, vars);
            let mut any_non_tqv = false;
            for arm in arms {
                let mut bound = Vec::new();
                collect_pattern_vars(vctx.ir, &arm.pattern, scr_ty.as_ref(), &mut bound);
                let mut saved = Vec::new();
                for (k, t) in bound {
                    let ptqv = set_tq_var(&mut vctx.type_quant_vars, &k, scr_tqv);
                    let pmvar =
                        set_mixed_var_guard(&mut vctx.mixed_var_guards, &k, scr_sum.clone());
                    saved.push((k.clone(), vars.get(&k).cloned(), ptqv, pmvar));
                    bind_var_opt(vars, k, t);
                }
                any_non_tqv |= expr_may_eval_to_non_tqv(vctx, module_name, &arm.body, vars);
                for (k, prev, ptqv, pmvar) in saved {
                    restore_mixed_var_guard(&mut vctx.mixed_var_guards, &k, pmvar);
                    restore_tq_var(&mut vctx.type_quant_vars, &k, ptqv);
                    restore_var(vars, &k, prev);
                }
            }
            any_non_tqv
        }
        ExprKind::ListComp {
            elem, var, iter, ..
        }
        | ExprKind::SetComp {
            elem, var, iter, ..
        } => {
            let iter_tqv = expr_mentions_any_var(iter, &vctx.type_quant_vars);
            let iter_non_tqv = iter_tqv && expr_may_eval_to_non_tqv(vctx, module_name, iter, vars);
            let iter_sum = iter_tqv.then(|| MixedGuardSummary {
                may_be_non_tqv_val: iter_non_tqv,
                ..MixedGuardSummary::default()
            });
            let saved = vars.get(var).cloned();
            let item_ty = match infer_expr_ty(vctx.ir, module_name, vctx.using_schemas, iter, vars)
            {
                Some(ResolvedType::List(t) | ResolvedType::Set(t)) => Some(*t),
                _ => None,
            };
            bind_var_opt(vars, var.clone(), item_ty);
            let was_tqv = set_tq_var(&mut vctx.type_quant_vars, var, iter_tqv);
            let prev_mvar = set_mixed_var_guard(&mut vctx.mixed_var_guards, var, iter_sum);
            let res = expr_may_eval_to_non_tqv(vctx, module_name, elem, vars);
            restore_mixed_var_guard(&mut vctx.mixed_var_guards, var, prev_mvar);
            restore_tq_var(&mut vctx.type_quant_vars, var, was_tqv);
            restore_var(vars, var, saved);
            res
        }
        ExprKind::Quant {
            var, domain, body, ..
        } => {
            let (is_tq, col_tqv, elem_ty, col_sum) = match domain {
                QuantDomain::Type(te) => (
                    true,
                    false,
                    resolve_type_expr_ir(vctx.ir, vctx.using_schemas, te),
                    None,
                ),
                QuantDomain::Collection(col) => {
                    let ctqv = expr_mentions_any_var(col, &vctx.type_quant_vars);
                    let c_non_tqv = ctqv && expr_may_eval_to_non_tqv(vctx, module_name, col, vars);
                    let csum = ctqv.then(|| MixedGuardSummary {
                        may_be_non_tqv_val: c_non_tqv,
                        ..MixedGuardSummary::default()
                    });
                    let rt =
                        match infer_expr_ty(vctx.ir, module_name, vctx.using_schemas, col, vars) {
                            Some(ResolvedType::List(t) | ResolvedType::Set(t)) => Some(*t),
                            _ => None,
                        };
                    (false, ctqv, rt, csum)
                }
            };
            let saved = vars.get(var).cloned();
            bind_var_opt(vars, var.clone(), elem_ty);
            let was_tqv = set_tq_var(&mut vctx.type_quant_vars, var, is_tq || col_tqv);
            let prev_mvar = set_mixed_var_guard(&mut vctx.mixed_var_guards, var, col_sum);
            let res = expr_may_eval_to_non_tqv(vctx, module_name, body, vars);
            restore_mixed_var_guard(&mut vctx.mixed_var_guards, var, prev_mvar);
            restore_tq_var(&mut vctx.type_quant_vars, var, was_tqv);
            restore_var(vars, var, saved);
            res
        }
    }
}

fn visit_mixed_view_scc(
    vctx: &mut SupportWalkCtx<'_>,
    vw: &IrView,
    arg_tqv_mask: Vec<bool>,
) -> MixedViewOutcome {
    let key = (vw.qname.clone(), arg_tqv_mask);
    if vctx.mixed_view_visited.contains(&key) {
        return vctx
            .mixed_view_guards
            .get(&key)
            .cloned()
            .unwrap_or_else(|| empty_mixed_outcome(vw.params.len()));
    }
    if vctx.mixed_view_stack.contains(&key) {
        vctx.mixed_scc_hit_cycle = true;
        return vctx
            .mixed_view_guards
            .get(&key)
            .cloned()
            .unwrap_or_else(|| empty_mixed_outcome(vw.params.len()));
    }
    if !vctx.mixed_view_stack.is_empty() {
        if vctx.mixed_scc_pass_done.contains(&key) {
            return vctx
                .mixed_view_guards
                .get(&key)
                .cloned()
                .unwrap_or_else(|| empty_mixed_outcome(vw.params.len()));
        }
        vctx.mixed_view_guards
            .entry(key.clone())
            .or_insert_with(|| empty_mixed_outcome(vw.params.len()));
        vctx.mixed_view_stack.push(key.clone());
        vctx.mixed_scc_touched.insert(key.clone());
        let out = eval_mixed_view_one_pass(vctx, vw, &key);
        vctx.mixed_view_stack.pop();
        vctx.mixed_scc_pass_done.insert(key);
        return out;
    }
    vctx.mixed_scc_touched.clear();
    vctx.mixed_scc_hit_cycle = false;
    vctx.mixed_view_guards
        .entry(key.clone())
        .or_insert_with(|| empty_mixed_outcome(vw.params.len()));
    for _ in 0..64 {
        vctx.mixed_scc_pass_done.clear();
        vctx.mixed_scc_changed = false;
        vctx.mixed_view_stack.push(key.clone());
        vctx.mixed_scc_touched.insert(key.clone());
        let _ = eval_mixed_view_one_pass(vctx, vw, &key);
        vctx.mixed_view_stack.pop();
        if !vctx.mixed_scc_hit_cycle || !vctx.mixed_scc_changed {
            break;
        }
    }
    for k in std::mem::take(&mut vctx.mixed_scc_touched) {
        vctx.mixed_view_visited.insert(k);
    }
    vctx.mixed_view_guards
        .get(&key)
        .cloned()
        .unwrap_or_else(|| empty_mixed_outcome(vw.params.len()))
}

pub(crate) fn visit_mixed_branch_guard(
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
        | ExprKind::Ctor(_)
        | ExprKind::QualDecl(_) => {}
        ExprKind::Var(name) => {
            if let Some(sum) = vctx.mixed_var_guards.get(name).cloned() {
                emit_mixed_guard_summary(vctx, &sum);
            }
            if vctx.type_quant_vars.contains(name)
                && let Some(&idx) = vctx.view_param_indices.get(name)
            {
                emit_branch_guard_tqv_view_param(vctx, idx);
            }
        }
        ExprKind::FieldAccess { target, field, .. } => {
            if expr_may_eval_to_non_tqv(vctx, module_name, target, vars)
                && let Some(tt) =
                    infer_expr_ty(vctx.ir, module_name, vctx.using_schemas, target, vars)
                && let Some(tq) = resolve_entity_type_name(&tt)
            {
                emit_branch_guard_field(vctx, (tq.to_owned(), field.clone()));
            }
            visit_mixed_branch_guard(vctx, module_name, target, vars);
        }
        ExprKind::OwnedAll { owner: target, .. }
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
                let arg_mentions_tqv: Vec<bool> = args
                    .iter()
                    .map(|a| expr_mentions_any_var(a, &vctx.type_quant_vars))
                    .collect();
                let arg_pure_tqv: Vec<bool> = args
                    .iter()
                    .enumerate()
                    .map(|(i, a)| {
                        arg_mentions_tqv[i] && !expr_may_eval_to_non_tqv(vctx, module_name, a, vars)
                    })
                    .collect();
                let outcome = visit_mixed_view_scc(vctx, vw, arg_pure_tqv);
                emit_mixed_guard_summary(vctx, &outcome.body_summary);
                for (idx, a) in args.iter().enumerate() {
                    let mentions = arg_mentions_tqv.get(idx).copied().unwrap_or(false);
                    let gp = outcome.guard_params.get(idx).copied().unwrap_or(false);
                    let tqv_used = outcome.used_tqv_params.get(idx).copied().unwrap_or(false);
                    if !mentions && gp {
                        visit_with_guards(vctx, module_name, a, vars, true, vctx.in_type_quant);
                    } else if mentions && (gp || tqv_used) {
                        visit_mixed_branch_guard(vctx, module_name, a, vars);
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
            let val_tqv = expr_mentions_any_var(value, &vctx.type_quant_vars);
            let mvar_summary = if val_tqv {
                let sum = capture_mixed_guard_summary(vctx, module_name, value, vars);
                emit_mixed_guard_summary(vctx, &sum);
                Some(sum)
            } else {
                visit_mixed_branch_guard(vctx, module_name, value, vars);
                None
            };
            let saved = vars.get(name).cloned();
            let vt = infer_expr_ty(vctx.ir, module_name, vctx.using_schemas, value, vars);
            bind_var_opt(vars, name.clone(), vt);
            let was_tqv = set_tq_var(&mut vctx.type_quant_vars, name, val_tqv);
            let was_let = set_tq_var(&mut vctx.let_bound_vars, name, !val_tqv);
            let prev_mvar = set_mixed_var_guard(&mut vctx.mixed_var_guards, name, mvar_summary);
            visit_mixed_branch_guard(vctx, module_name, body, vars);
            restore_mixed_var_guard(&mut vctx.mixed_var_guards, name, prev_mvar);
            restore_tq_var(&mut vctx.let_bound_vars, name, was_let);
            restore_tq_var(&mut vctx.type_quant_vars, name, was_tqv);
            restore_var(vars, name, saved);
        }
        ExprKind::Match { scrutinee, arms } => {
            let scr_tqv = expr_mentions_any_var(scrutinee, &vctx.type_quant_vars);
            let scr_summary = if scr_tqv {
                let sum = capture_mixed_guard_summary(vctx, module_name, scrutinee, vars);
                emit_mixed_guard_summary(vctx, &sum);
                Some(sum)
            } else {
                visit_mixed_branch_guard(vctx, module_name, scrutinee, vars);
                None
            };
            let scr_ty = infer_expr_ty(vctx.ir, module_name, vctx.using_schemas, scrutinee, vars);
            for arm in arms {
                let mut bound = Vec::new();
                collect_pattern_vars(vctx.ir, &arm.pattern, scr_ty.as_ref(), &mut bound);
                let mut saved = Vec::new();
                for (k, t) in bound {
                    let ptqv = set_tq_var(&mut vctx.type_quant_vars, &k, scr_tqv);
                    let plet = set_tq_var(&mut vctx.let_bound_vars, &k, !scr_tqv);
                    let pmvar =
                        set_mixed_var_guard(&mut vctx.mixed_var_guards, &k, scr_summary.clone());
                    saved.push((k.clone(), vars.get(&k).cloned(), ptqv, plet, pmvar));
                    bind_var_opt(vars, k, t);
                }
                visit_mixed_branch_guard(vctx, module_name, &arm.body, vars);
                for (k, prev, ptqv, plet, pmvar) in saved {
                    restore_mixed_var_guard(&mut vctx.mixed_var_guards, &k, pmvar);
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
            let iter_tqv = expr_mentions_any_var(iter, &vctx.type_quant_vars);
            let iter_summary = if iter_tqv {
                let sum = capture_mixed_guard_summary(vctx, module_name, iter, vars);
                emit_mixed_guard_summary(vctx, &sum);
                Some(sum)
            } else {
                visit_mixed_branch_guard(vctx, module_name, iter, vars);
                None
            };
            let saved = vars.get(var).cloned();
            let item_ty = match infer_expr_ty(vctx.ir, module_name, vctx.using_schemas, iter, vars)
            {
                Some(ResolvedType::List(t) | ResolvedType::Set(t)) => Some(*t),
                _ => None,
            };
            bind_var_opt(vars, var.clone(), item_ty);
            let was_tqv = set_tq_var(&mut vctx.type_quant_vars, var, iter_tqv);
            let was_let = set_tq_var(&mut vctx.let_bound_vars, var, !iter_tqv);
            let prev_mvar = set_mixed_var_guard(&mut vctx.mixed_var_guards, var, iter_summary);
            if let Some(f) = filter {
                visit_mixed_branch_guard(vctx, module_name, f, vars);
            }
            visit_mixed_branch_guard(vctx, module_name, elem, vars);
            restore_mixed_var_guard(&mut vctx.mixed_var_guards, var, prev_mvar);
            restore_tq_var(&mut vctx.let_bound_vars, var, was_let);
            restore_tq_var(&mut vctx.type_quant_vars, var, was_tqv);
            restore_var(vars, var, saved);
        }
        ExprKind::Quant {
            var, domain, body, ..
        } => {
            let (is_tq, col_tqv, elem_ty, col_summary) = match domain {
                QuantDomain::Type(te) => (
                    true,
                    false,
                    resolve_type_expr_ir(vctx.ir, vctx.using_schemas, te),
                    None,
                ),
                QuantDomain::Collection(col) => {
                    let ctqv = expr_mentions_any_var(col, &vctx.type_quant_vars);
                    let csum = if ctqv {
                        let sum = capture_mixed_guard_summary(vctx, module_name, col, vars);
                        emit_mixed_guard_summary(vctx, &sum);
                        Some(sum)
                    } else {
                        visit_mixed_branch_guard(vctx, module_name, col, vars);
                        None
                    };
                    let rt =
                        match infer_expr_ty(vctx.ir, module_name, vctx.using_schemas, col, vars) {
                            Some(ResolvedType::List(t) | ResolvedType::Set(t)) => Some(*t),
                            _ => None,
                        };
                    (false, ctqv, rt, csum)
                }
            };
            let saved = vars.get(var).cloned();
            bind_var_opt(vars, var.clone(), elem_ty);
            let was_tqv = set_tq_var(&mut vctx.type_quant_vars, var, is_tq || col_tqv);
            let was_let = set_tq_var(&mut vctx.let_bound_vars, var, !is_tq && !col_tqv);
            let prev_mvar = set_mixed_var_guard(&mut vctx.mixed_var_guards, var, col_summary);
            visit_mixed_branch_guard(vctx, module_name, body, vars);
            restore_mixed_var_guard(&mut vctx.mixed_var_guards, var, prev_mvar);
            restore_tq_var(&mut vctx.let_bound_vars, var, was_let);
            restore_tq_var(&mut vctx.type_quant_vars, var, was_tqv);
            restore_var(vars, var, saved);
        }
    }
}
