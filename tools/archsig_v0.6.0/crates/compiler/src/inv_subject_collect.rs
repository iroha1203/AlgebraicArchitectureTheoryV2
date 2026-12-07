//! Connected-component subject collection and 1-shot dependency probing for 1-param invariants.

use crate::inv_support::{InvSupportInfo, entity_matches_qname, field_matches_support_set};
use crate::triage::scalar_to_ir_value;
use archsig_common::control::Control;
use archsig_eval::overlay::SnapshotOverlay;
use archsig_eval::{InvariantStatus, VerifyEvalOptions, evaluate_invariants};
use archsig_ir::model::{FieldState, IrSnapshot, IrSubject, IrValue};
use archsig_ir::{IrInvariant, UndeterminedCode, UnifiedIr};
use archsig_lang::ast::expr::{Expr, ExprKind, Pattern, PatternKind, QuantDomain};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::term::ScalarLit;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

pub(crate) fn peel_option_ty(mut ty: &ResolvedType) -> &ResolvedType {
    while let ResolvedType::Option(inner) = ty {
        ty = inner;
    }
    ty
}

fn collect_pat_bound_names(pat: &Pattern, out: &mut Vec<String>) {
    match &pat.kind {
        PatternKind::Var(v) => out.push(v.clone()),
        PatternKind::Some(inner) => collect_pat_bound_names(inner, out),
        PatternKind::Tuple(items) | PatternKind::Ctor { args: items, .. } => {
            for item in items {
                collect_pat_bound_names(item, out);
            }
        }
        _ => {}
    }
}

pub(crate) fn expr_mentions_any_var(expr: &Expr, names: &BTreeSet<String>) -> bool {
    if names.is_empty() {
        return false;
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
        | ExprKind::QualDecl(_) => false,
        ExprKind::Var(v) => names.contains(v),
        ExprKind::FieldAccess { target, .. }
        | ExprKind::OwnedAll { owner: target, .. }
        | ExprKind::Some(target)
        | ExprKind::Annotated { expr: target, .. }
        | ExprKind::Count(target)
        | ExprKind::Sum(target)
        | ExprKind::Rem { expr: target, .. }
        | ExprKind::TupleIndex { target, .. }
        | ExprKind::Pow { base: target, .. }
        | ExprKind::Unary { expr: target, .. } => expr_mentions_any_var(target, names),
        ExprKind::Tuple(xs) | ExprKind::ListLit(xs) | ExprKind::SetLit(xs) => {
            xs.iter().any(|x| expr_mentions_any_var(x, names))
        }
        ExprKind::Index { target, index }
        | ExprKind::Binary {
            lhs: target,
            rhs: index,
            ..
        } => expr_mentions_any_var(target, names) || expr_mentions_any_var(index, names),
        ExprKind::Call { callee, args } => {
            expr_mentions_any_var(callee, names)
                || args.iter().any(|a| expr_mentions_any_var(a, names))
        }
        ExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_mentions_any_var(cond, names)
                || expr_mentions_any_var(then_branch, names)
                || expr_mentions_any_var(else_branch, names)
        }
        ExprKind::Let { name, value, body } => {
            if expr_mentions_any_var(value, names) {
                return true;
            }
            let mut sub = names.clone();
            sub.remove(name);
            expr_mentions_any_var(body, &sub)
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
            if expr_mentions_any_var(iter, names) {
                return true;
            }
            let mut sub = names.clone();
            sub.remove(var);
            filter
                .as_ref()
                .is_some_and(|f| expr_mentions_any_var(f, &sub))
                || expr_mentions_any_var(elem, &sub)
        }
        ExprKind::Match { scrutinee, arms } => {
            if expr_mentions_any_var(scrutinee, names) {
                return true;
            }
            arms.iter().any(|arm| {
                let mut bound = Vec::new();
                collect_pat_bound_names(&arm.pattern, &mut bound);
                let mut sub = names.clone();
                for b in bound {
                    sub.remove(&b);
                }
                expr_mentions_any_var(&arm.body, &sub)
            })
        }
        ExprKind::Quant {
            var, domain, body, ..
        } => {
            if let QuantDomain::Collection(col) = domain
                && expr_mentions_any_var(col, names)
            {
                return true;
            }
            let mut sub = names.clone();
            sub.remove(var);
            expr_mentions_any_var(body, &sub)
        }
    }
}

pub(crate) struct SubjectCollectCtx<'a> {
    pub ir: &'a UnifiedIr,
    pub control: &'a Control,
    pub snap: &'a IrSnapshot,
    pub snap_id: &'a str,
    pub inv: &'a IrInvariant,
    pub root_id: &'a str,
    pub info: &'a InvSupportInfo,
    pub overlay: Option<&'a SnapshotOverlay>,
    pub varying_coords: &'a BTreeSet<String>,
    pub coord_domains: &'a BTreeMap<String, BTreeSet<ScalarLit>>,
    pub field_types: &'a BTreeMap<String, ResolvedType>,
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

struct ExpandEnv<'a> {
    snap: &'a IrSnapshot,
    root_id: &'a str,
    root_tq: Option<&'a str>,
    info: &'a InvSupportInfo,
    overlay: Option<&'a SnapshotOverlay>,
    owned_by_map: &'a BTreeMap<String, Vec<String>>,
}

fn expand_forward(
    env: &ExpandEnv<'_>,
    seeds: &[String],
    visited: &mut BTreeSet<String>,
    order: &mut Vec<String>,
) {
    let mut fwd_queue: VecDeque<String> = seeds.iter().cloned().collect();
    while let Some(cur_id) = fwd_queue.pop_front() {
        let Some(subj) = env.snap.subjects.get(&cur_id) else {
            continue;
        };
        let cur_is_other_root = cur_id != env.root_id
            && env
                .root_tq
                .is_some_and(|rtq| entity_matches_qname(&subj.type_qname, rtq));
        if !cur_is_other_root || env.info.has_nested_root_owned_all {
            for child_id in &subj.children {
                if env.snap.subjects.contains_key(child_id) && visited.insert(child_id.clone()) {
                    order.push(child_id.clone());
                    fwd_queue.push_back(child_id.clone());
                }
            }
            if let Some(children) = env.owned_by_map.get(&cur_id) {
                for child_id in children {
                    if env.snap.subjects.contains_key(child_id) && visited.insert(child_id.clone())
                    {
                        order.push(child_id.clone());
                        fwd_queue.push_back(child_id.clone());
                    }
                }
            }
        }
        for target in subject_eff_refs(env.snap, &cur_id, subj, env.overlay) {
            if env.snap.subjects.contains_key(&target) && visited.insert(target.clone()) {
                order.push(target.clone());
                fwd_queue.push_back(target);
            }
        }
    }
}

fn enqueue_probe_neighbors(
    snap: &IrSnapshot,
    cur_id: &str,
    subj: &IrSubject,
    penv: &ProbeEnv<'_>,
    overlay: Option<&SnapshotOverlay>,
    seen: &BTreeSet<String>,
    queue: &mut VecDeque<String>,
) {
    if cur_id == penv.root_id {
        return;
    }
    let is_sibling_root = penv
        .root_tq
        .is_some_and(|rtq| entity_matches_qname(&subj.type_qname, rtq));
    if !is_sibling_root
        && let Some(owner) = &subj.owned_by
        && snap.subjects.contains_key(owner)
        && !seen.contains(owner)
    {
        queue.push_back(owner.clone());
    }
    if !is_sibling_root || penv.has_nested_root_owned_all {
        for child_id in &subj.children {
            if snap.subjects.contains_key(child_id) && !seen.contains(child_id) {
                queue.push_back(child_id.clone());
            }
        }
        if let Some(children) = penv.owned_by_map.get(cur_id) {
            for child_id in children {
                if snap.subjects.contains_key(child_id) && !seen.contains(child_id) {
                    queue.push_back(child_id.clone());
                }
            }
        }
    }
    for target in subject_eff_refs(snap, cur_id, subj, overlay) {
        if snap.subjects.contains_key(&target) && !seen.contains(&target) {
            queue.push_back(target);
        }
    }
}

fn reaches_any_touched(
    snap: &IrSnapshot,
    start_id: &str,
    penv: &ProbeEnv<'_>,
    overlay: Option<&SnapshotOverlay>,
    touched_subjs: &BTreeSet<&str>,
) -> bool {
    let mut seen = BTreeSet::new();
    let mut queue = VecDeque::new();
    queue.push_back(start_id.to_owned());
    while let Some(cur_id) = queue.pop_front() {
        if touched_subjs.contains(cur_id.as_str()) {
            return true;
        }
        if !seen.insert(cur_id.clone()) {
            continue;
        }
        let Some(subj) = snap.subjects.get(&cur_id) else {
            continue;
        };
        enqueue_probe_neighbors(snap, &cur_id, subj, penv, overlay, &seen, &mut queue);
    }
    false
}

fn is_ref_like_ty(ty: &ResolvedType) -> bool {
    matches!(
        peel_option_ty(ty),
        ResolvedType::Ref(_)
            | ResolvedType::Entity(_)
            | ResolvedType::Arrow(_)
            | ResolvedType::Owned { .. }
    )
}

fn collect_deferred_probe_closure(
    snap: &IrSnapshot,
    seeds: &[String],
    penv: &ProbeEnv<'_>,
    overlay: Option<&SnapshotOverlay>,
) -> BTreeSet<String> {
    let mut closure = BTreeSet::new();
    let mut queue: VecDeque<String> = seeds.iter().cloned().collect();
    while let Some(cur_id) = queue.pop_front() {
        if !closure.insert(cur_id.clone()) {
            continue;
        }
        let Some(subj) = snap.subjects.get(&cur_id) else {
            continue;
        };
        enqueue_probe_neighbors(snap, &cur_id, subj, penv, overlay, &closure, &mut queue);
    }
    closure
}

struct ProbeEnv<'a> {
    root_id: &'a str,
    root_tq: Option<&'a str>,
    has_nested_root_owned_all: bool,
    visited: &'a BTreeSet<String>,
    owned_by_map: &'a BTreeMap<String, Vec<String>>,
}

fn coord_in_field_set(
    snap: &IrSnapshot,
    sid: &str,
    fname: &str,
    fset: &BTreeSet<(String, String)>,
) -> bool {
    snap.subjects
        .get(sid)
        .is_some_and(|subj| field_matches_support_set(subj, fname, fset))
}

fn probe_deferred_quant_subjects(
    sctx: &SubjectCollectCtx<'_>,
    deferred: &[String],
    penv: &ProbeEnv<'_>,
) -> archsig_eval::EvalResult<Vec<String>> {
    let mut probe_ov = sctx.overlay.cloned().unwrap_or_default();
    probe_ov.snapshot_id = Some(sctx.snap_id.to_owned());
    for coord in sctx.varying_coords {
        if let Some((sid, fname)) = coord.split_once('.') {
            probe_ov
                .overrides
                .insert((sid.to_owned(), fname.to_owned()), IrValue::Missing);
        }
    }
    let closure = collect_deferred_probe_closure(sctx.snap, deferred, penv, sctx.overlay);
    let mut skipped_guard_coords = Vec::new();
    for sid in &closure {
        if penv.visited.contains(sid) {
            continue;
        }
        let Some(subj) = sctx.snap.subjects.get(sid) else {
            continue;
        };
        for (fname, fstate) in &subj.fields {
            if !field_matches_support_set(subj, fname, &sctx.info.support_fields) {
                continue;
            }
            let fty = match fstate {
                FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty,
            };
            if is_ref_like_ty(fty) {
                continue;
            }
            if field_matches_support_set(subj, fname, &sctx.info.quant_guard_fields)
                && !field_matches_support_set(subj, fname, &sctx.info.quant_non_guard_fields)
            {
                skipped_guard_coords.push((sid.clone(), fname.clone()));
                continue;
            }
            probe_ov
                .overrides
                .insert((sid.clone(), fname.clone()), IrValue::Missing);
        }
    }
    let root_branch_guard_varying = sctx.varying_coords.iter().any(|c| {
        c.split_once('.').is_some_and(|(sid, fname)| {
            penv.visited.contains(sid)
                && coord_in_field_set(sctx.snap, sid, fname, &sctx.info.outer_branch_guard_fields)
        })
    });
    let param_name = &sctx.inv.entity_params[0].0;
    let bindings = BTreeMap::from([(
        param_name.clone(),
        (sctx.snap_id.to_owned(), sctx.root_id.to_owned()),
    )]);
    let opts = VerifyEvalOptions {
        snapshot: Some(sctx.snap_id.to_owned()),
        targets: vec![sctx.inv.qname.clone()],
        bindings,
        overlay: Some(probe_ov.clone()),
    };
    let outcomes = evaluate_invariants(sctx.ir, &opts, Some(sctx.control))?;
    let Some(first) = outcomes.first() else {
        return Ok(deferred.to_vec());
    };
    match &first.status {
        InvariantStatus::Established { .. } => {
            if sctx.info.has_unscoped_branch_in_quant || root_branch_guard_varying {
                Ok(deferred.to_vec())
            } else {
                Ok(Vec::new())
            }
        }
        InvariantStatus::Refuted { .. } => {
            if sctx.info.has_unscoped_branch_in_quant || root_branch_guard_varying {
                return Ok(deferred.to_vec());
            }
            if skipped_guard_coords.is_empty() {
                return Ok(Vec::new());
            }
            for (sid, fname) in skipped_guard_coords {
                probe_ov.overrides.insert((sid, fname), IrValue::Missing);
            }
            let opts2 = VerifyEvalOptions {
                overlay: Some(probe_ov.clone()),
                ..opts.clone()
            };
            let outcomes2 = evaluate_invariants(sctx.ir, &opts2, Some(sctx.control))?;
            let Some(second) = outcomes2.first() else {
                return Ok(Vec::new());
            };
            let InvariantStatus::Undetermined {
                code,
                missing_slots,
                ..
            } = &second.status
            else {
                return Ok(Vec::new());
            };
            handle_probe_undetermined(
                sctx,
                deferred,
                penv,
                *code,
                missing_slots,
                &probe_ov,
                &opts2,
            )
        }
        InvariantStatus::Undetermined {
            code,
            missing_slots,
            ..
        } => {
            handle_probe_undetermined(sctx, deferred, penv, *code, missing_slots, &probe_ov, &opts)
        }
    }
}

fn collect_root_forward_closure(
    snap: &IrSnapshot,
    root_id: &str,
    penv: &ProbeEnv<'_>,
    overlay: Option<&SnapshotOverlay>,
) -> BTreeSet<String> {
    let mut closure = BTreeSet::new();
    let mut queue = VecDeque::new();
    queue.push_back(root_id.to_owned());
    while let Some(cur_id) = queue.pop_front() {
        if !closure.insert(cur_id.clone()) {
            continue;
        }
        let Some(subj) = snap.subjects.get(&cur_id) else {
            continue;
        };
        let cur_is_other_root = cur_id != root_id
            && penv
                .root_tq
                .is_some_and(|rtq| entity_matches_qname(&subj.type_qname, rtq));
        if !cur_is_other_root || penv.has_nested_root_owned_all {
            for child_id in &subj.children {
                if snap.subjects.contains_key(child_id) && !closure.contains(child_id) {
                    queue.push_back(child_id.clone());
                }
            }
            if let Some(children) = penv.owned_by_map.get(&cur_id) {
                for child_id in children {
                    if snap.subjects.contains_key(child_id) && !closure.contains(child_id) {
                        queue.push_back(child_id.clone());
                    }
                }
            }
        }
        for target in subject_eff_refs(snap, &cur_id, subj, overlay) {
            if snap.subjects.contains_key(&target) && !closure.contains(&target) {
                queue.push_back(target);
            }
        }
    }
    closure
}

fn certify_pruned_deferred_sound(
    sctx: &SubjectCollectCtx<'_>,
    pruned: &[String],
    penv: &ProbeEnv<'_>,
    probe_ov: &SnapshotOverlay,
    opts: &VerifyEvalOptions,
) -> archsig_eval::EvalResult<bool> {
    if sctx.info.type_quant_count != 1 || sctx.info.has_non_positive_type_quant {
        return Ok(false);
    }
    let pruned_keep = collect_deferred_probe_closure(sctx.snap, pruned, penv, sctx.overlay);
    let root_fwd = collect_root_forward_closure(sctx.snap, sctx.root_id, penv, sctx.overlay);
    let mut ir_pruned = sctx.ir.clone();
    if let Some(snap_mut) = ir_pruned.object_model.snapshots.get_mut(sctx.snap_id) {
        snap_mut.subjects.retain(|sid, subj| {
            let drop_subject = sid != sctx.root_id
                && sctx
                    .info
                    .quant_domain_entities
                    .iter()
                    .any(|qe| entity_matches_qname(&subj.type_qname, qe))
                && !pruned_keep.contains(sid)
                && !root_fwd.contains(sid);
            !drop_subject
        });
    }
    let opts_p = VerifyEvalOptions {
        overlay: Some(probe_ov.clone()),
        ..opts.clone()
    };
    let outcomes_p = evaluate_invariants(&ir_pruned, &opts_p, Some(sctx.control))?;
    let Some(first_p) = outcomes_p.first() else {
        return Ok(false);
    };
    let ms2 = match &first_p.status {
        InvariantStatus::Established { .. } => return Ok(true),
        InvariantStatus::Undetermined {
            code: UndeterminedCode::UnobservedDependency,
            missing_slots,
            ..
        } if !missing_slots.is_empty() => missing_slots,
        _ => return Ok(false),
    };
    let mut unique_coords = BTreeSet::new();
    for (_, sid, fname) in ms2 {
        unique_coords.insert((sid.clone(), fname.clone()));
    }
    let mut coord_axes: Vec<(String, String, Vec<IrValue>)> = Vec::new();
    let mut total: usize = 1;
    for (sid, fname) in unique_coords {
        if !penv.visited.contains(&sid) {
            return Ok(false);
        }
        let coord = format!("{sid}.{fname}");
        let Some(dom) = sctx.coord_domains.get(&coord).filter(|d| !d.is_empty()) else {
            return Ok(false);
        };
        let Some(ty) = sctx.field_types.get(&coord) else {
            return Ok(false);
        };
        total = total.saturating_mul(dom.len());
        if total > 16 {
            return Ok(false);
        }
        let vals: Vec<IrValue> = dom.iter().map(|lit| scalar_to_ir_value(lit, ty)).collect();
        coord_axes.push((sid, fname, vals));
    }
    for combo_idx in 0..total {
        let mut ov_c = probe_ov.clone();
        let mut rem = combo_idx;
        for (sid, fname, vals) in &coord_axes {
            let v = &vals[rem % vals.len()];
            rem /= vals.len();
            ov_c.overrides
                .insert((sid.clone(), fname.clone()), v.clone());
        }
        let opts_c = VerifyEvalOptions {
            overlay: Some(ov_c),
            ..opts.clone()
        };
        let outcomes_c = evaluate_invariants(&ir_pruned, &opts_c, Some(sctx.control))?;
        if !matches!(
            outcomes_c.first().map(|o| &o.status),
            Some(InvariantStatus::Established { .. })
        ) {
            return Ok(false);
        }
    }
    Ok(true)
}

fn handle_probe_undetermined(
    sctx: &SubjectCollectCtx<'_>,
    deferred: &[String],
    penv: &ProbeEnv<'_>,
    code: UndeterminedCode,
    missing_slots: &BTreeSet<(String, String, String)>,
    probe_ov: &SnapshotOverlay,
    opts: &VerifyEvalOptions,
) -> archsig_eval::EvalResult<Vec<String>> {
    let missing_hits_branch_guard = missing_slots.iter().any(|(_, sid, fname)| {
        penv.visited.contains(sid)
            && coord_in_field_set(sctx.snap, sid, fname, &sctx.info.branch_guard_fields)
    });
    if (code != UndeterminedCode::UnobservedDependency && missing_slots.is_empty())
        || (sctx.info.has_unscoped_branch_in_quant && !missing_slots.is_empty())
        || missing_hits_branch_guard
    {
        return Ok(deferred.to_vec());
    }
    let kept = filter_deferred_reaching_missing(sctx, deferred, penv, missing_slots);
    let kept_set: BTreeSet<&str> = kept.iter().map(String::as_str).collect();
    let pruned: Vec<String> = deferred
        .iter()
        .filter(|sid| !kept_set.contains(sid.as_str()))
        .cloned()
        .collect();
    let has_visited_missing = missing_slots
        .iter()
        .any(|(_, sid, _)| penv.visited.contains(sid));
    if !pruned.is_empty()
        && has_visited_missing
        && !certify_pruned_deferred_sound(sctx, &pruned, penv, probe_ov, opts)?
    {
        return Ok(deferred.to_vec());
    }
    Ok(kept)
}

fn filter_deferred_reaching_missing(
    sctx: &SubjectCollectCtx<'_>,
    deferred: &[String],
    penv: &ProbeEnv<'_>,
    missing_slots: &BTreeSet<(String, String, String)>,
) -> Vec<String> {
    let touched_subjs: BTreeSet<&str> = missing_slots.iter().map(|(_, s, _)| s.as_str()).collect();
    let mut needed = Vec::new();
    for sid in deferred {
        if reaches_any_touched(sctx.snap, sid, penv, sctx.overlay, &touched_subjs) {
            needed.push(sid.clone());
        }
    }
    needed
}

pub(crate) fn collect_subjects_for_1param_inv(
    sctx: &SubjectCollectCtx<'_>,
) -> archsig_eval::EvalResult<Vec<String>> {
    let snap = sctx.snap;
    let root_id = sctx.root_id;
    let info = sctx.info;
    let overlay = sctx.overlay;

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

    // Pass 1: Strict backward subtree BFS from root_id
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

    let expand_env = ExpandEnv {
        snap,
        root_id,
        root_tq,
        info,
        overlay,
        owned_by_map: &owned_by_map,
    };

    // Pass 2: Forward-only dependency expansion from Pass 1 (before !has_quant fallback)
    let pass1_seeds = order.clone();
    expand_forward(&expand_env, &pass1_seeds, &mut visited, &mut order);

    // Pass 3: Unscoped QuantDomain::Type subjects + 1-shot Missing-Mask Dependency Probe
    if !info.quant_domain_entities.is_empty() {
        let mut newly_added = Vec::new();
        let mut deferred = Vec::new();
        for qent in &info.quant_domain_entities {
            let self_quant = root_tq.is_some_and(|rtq| entity_matches_qname(rtq, qent));
            for (sid, s) in &snap.subjects {
                if visited.contains(sid) || !entity_matches_qname(&s.type_qname, qent) {
                    continue;
                }
                if self_quant || !reaches_other_root_only(snap, sid, root_id, root_tq, overlay) {
                    if visited.insert(sid.clone()) {
                        order.push(sid.clone());
                        newly_added.push(sid.clone());
                    }
                } else {
                    deferred.push(sid.clone());
                }
            }
        }
        if !deferred.is_empty() {
            let penv = ProbeEnv {
                root_id,
                root_tq,
                has_nested_root_owned_all: info.has_nested_root_owned_all,
                visited: &visited,
                owned_by_map: &owned_by_map,
            };
            for sid in probe_deferred_quant_subjects(sctx, &deferred, &penv)? {
                if visited.insert(sid.clone()) {
                    order.push(sid.clone());
                    newly_added.push(sid);
                }
            }
        }
        if !newly_added.is_empty() {
            expand_forward(&expand_env, &newly_added, &mut visited, &mut order);
        }
    }

    // Pass 4: Fallback for unquantified invariants reaching helper entities only via unlinked support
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
            let mut newly_added = Vec::new();
            for (sid, s) in &snap.subjects {
                if !visited.contains(sid)
                    && missing_ents
                        .iter()
                        .any(|ent| entity_matches_qname(&s.type_qname, ent))
                    && !reaches_other_root_only(snap, sid, root_id, root_tq, overlay)
                    && visited.insert(sid.clone())
                {
                    order.push(sid.clone());
                    newly_added.push(sid.clone());
                }
            }
            if !newly_added.is_empty() {
                expand_forward(&expand_env, &newly_added, &mut visited, &mut order);
            }
        }
    }

    Ok(order)
}
