//! Connected-component subject collection and 1-shot dependency probing for 1-param invariants.

use crate::inv_support::{
    DepAnalysisMode, InvSupportInfo, QuantPruningSafety, entity_matches_qname,
    field_matches_support_set,
};
use crate::snapshot_ref_graph::SnapshotRefGraph;
use crate::triage::scalar_to_ir_value;
use archsig_common::control::Control;
use archsig_eval::overlay::SnapshotOverlay;
use archsig_eval::{InvariantStatus, VerifyEvalOptions, evaluate_invariants};
use archsig_ir::model::{FieldState, IrSnapshot, IrSubject, IrValue};
use archsig_ir::{IrInvariant, TypedPattern, TypedPatternKind, UndeterminedCode, UnifiedIr};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::term::ScalarLit;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

fn peel_option_ty(mut ty: &ResolvedType) -> &ResolvedType {
    while let ResolvedType::Option(inner) = ty {
        ty = inner;
    }
    ty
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

pub(crate) fn collect_pat_bound_names(pat: &TypedPattern, out: &mut Vec<String>) {
    match &pat.kind {
        TypedPatternKind::Var(v) => out.push(v.clone()),
        TypedPatternKind::Some(inner) => collect_pat_bound_names(inner, out),
        TypedPatternKind::Tuple(items) | TypedPatternKind::Ctor { args: items, .. } => {
            for item in items {
                collect_pat_bound_names(item, out);
            }
        }
        TypedPatternKind::Wildcard
        | TypedPatternKind::Unit
        | TypedPatternKind::Bool(_)
        | TypedPatternKind::String(_)
        | TypedPatternKind::Int(_)
        | TypedPatternKind::Rat { .. }
        | TypedPatternKind::Fp { .. }
        | TypedPatternKind::None => {}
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
    pub ref_graph: Option<&'a SnapshotRefGraph>,
    pub varying_coords: &'a BTreeSet<String>,
    pub varying_rev_reachable: Option<&'a BTreeSet<String>>,
    pub coord_domains: &'a BTreeMap<String, BTreeSet<ScalarLit>>,
    pub field_types: &'a BTreeMap<String, ResolvedType>,
    pub dep_mode: DepAnalysisMode,
}

struct ExpandEnv<'a> {
    snap: &'a IrSnapshot,
    root_id: &'a str,
    root_tq: Option<&'a str>,
    info: &'a InvSupportInfo,
    graph: &'a SnapshotRefGraph,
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
            if let Some(children) = env.graph.owned_by.get(&cur_id) {
                for child_id in children {
                    if env.snap.subjects.contains_key(child_id) && visited.insert(child_id.clone())
                    {
                        order.push(child_id.clone());
                        fwd_queue.push_back(child_id.clone());
                    }
                }
            }
        }
        if let Some(targets) = env.graph.fwd_refs.get(&cur_id) {
            for target in targets {
                if env.snap.subjects.contains_key(target) && visited.insert(target.clone()) {
                    order.push(target.clone());
                    fwd_queue.push_back(target.clone());
                }
            }
        }
    }
}

struct ProbeEnv<'a> {
    root_id: &'a str,
    root_tq: Option<&'a str>,
    has_nested_root_owned_all: bool,
    visited: &'a BTreeSet<String>,
    graph: &'a SnapshotRefGraph,
}

fn collect_deferred_probe_closure(
    snap: &IrSnapshot,
    seeds: &[String],
    penv: &ProbeEnv<'_>,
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
        enqueue_probe_neighbors(snap, &cur_id, subj, penv, &closure, &mut queue);
    }
    closure
}

fn collect_root_forward_closure(
    snap: &IrSnapshot,
    root_id: &str,
    penv: &ProbeEnv<'_>,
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
            if let Some(children) = penv.graph.owned_by.get(&cur_id) {
                for child_id in children {
                    if snap.subjects.contains_key(child_id) && !closure.contains(child_id) {
                        queue.push_back(child_id.clone());
                    }
                }
            }
        }
        if let Some(targets) = penv.graph.fwd_refs.get(&cur_id) {
            for target in targets {
                if !closure.contains(target) {
                    queue.push_back(target.clone());
                }
            }
        }
    }
    closure
}

fn enqueue_probe_neighbors(
    snap: &IrSnapshot,
    cur_id: &str,
    subj: &IrSubject,
    penv: &ProbeEnv<'_>,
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
        if let Some(children) = penv.graph.owned_by.get(cur_id) {
            for child_id in children {
                if snap.subjects.contains_key(child_id) && !seen.contains(child_id) {
                    queue.push_back(child_id.clone());
                }
            }
        }
    }
    if let Some(targets) = penv.graph.fwd_refs.get(cur_id) {
        for target in targets {
            if !seen.contains(target) {
                queue.push_back(target.clone());
            }
        }
    }
}

fn reaches_any_touched(
    snap: &IrSnapshot,
    start_id: &str,
    penv: &ProbeEnv<'_>,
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
        enqueue_probe_neighbors(snap, &cur_id, subj, penv, &seen, &mut queue);
    }
    false
}

fn probe_deferred_quant_subjects(
    sctx: &SubjectCollectCtx<'_>,
    deferred: &[String],
    penv: &ProbeEnv<'_>,
) -> archsig_eval::EvalResult<Vec<String>> {
    if sctx.info.quant_pruning_safety != QuantPruningSafety::SafeSinglePositive {
        return Ok(deferred.to_vec());
    }
    let mut probe_ov = sctx.overlay.cloned().unwrap_or_default();
    probe_ov.snapshot_id = Some(sctx.snap_id.to_owned());
    for coord in sctx.varying_coords {
        if let Some((sid, fname)) = coord.split_once('.') {
            probe_ov.insert_missing((sid.to_owned(), fname.to_owned()));
        }
    }
    let closure = collect_deferred_probe_closure(sctx.snap, deferred, penv);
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
            if field_matches_support_set(subj, fname, &sctx.info.guard_cond_fields)
                && !field_matches_support_set(subj, fname, &sctx.info.non_guard_fields)
                && !sctx.varying_coords.contains(&format!("{sid}.{fname}"))
            {
                skipped_guard_coords.push((sid.clone(), fname.clone()));
                continue;
            }
            probe_ov.insert_missing((sid.clone(), fname.clone()));
        }
    }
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
        excluded_subjects: None,
    };
    let outcomes = evaluate_invariants(sctx.ir, &opts, Some(sctx.control))?;
    let Some(first) = outcomes.first() else {
        return Ok(deferred.to_vec());
    };
    match &first.status {
        InvariantStatus::Established { .. } => Ok(Vec::new()),
        InvariantStatus::Refuted { .. } => {
            if skipped_guard_coords.is_empty() {
                return Ok(Vec::new());
            }
            for (sid, fname) in skipped_guard_coords {
                probe_ov.insert_missing((sid, fname));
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
                code: UndeterminedCode::UnobservedDependency,
                missing_slots,
                ..
            } = &second.status
            else {
                return Ok(Vec::new());
            };
            if missing_slots.is_empty() {
                return Ok(Vec::new());
            }
            handle_probe_undetermined(sctx, deferred, penv, missing_slots, &probe_ov, &opts2)
        }
        InvariantStatus::Undetermined {
            code: UndeterminedCode::UnobservedDependency,
            missing_slots,
            ..
        } if !missing_slots.is_empty() => {
            handle_probe_undetermined(sctx, deferred, penv, missing_slots, &probe_ov, &opts)
        }
        InvariantStatus::Undetermined { .. } => Ok(deferred.to_vec()),
    }
}

fn certify_pruned_deferred_sound(
    sctx: &SubjectCollectCtx<'_>,
    pruned: &[String],
    penv: &ProbeEnv<'_>,
    probe_ov: &SnapshotOverlay,
    opts: &VerifyEvalOptions,
) -> archsig_eval::EvalResult<bool> {
    if sctx.info.quant_pruning_safety != QuantPruningSafety::SafeSinglePositive {
        return Ok(false);
    }
    let pruned_keep = collect_deferred_probe_closure(sctx.snap, pruned, penv);
    let root_fwd = collect_root_forward_closure(sctx.snap, sctx.root_id, penv);
    let mut excluded = BTreeSet::new();
    for qe in &sctx.info.quant_domain_entities {
        for (tq, sids) in &sctx.snap.subjects_by_type {
            if !entity_matches_qname(tq, qe) {
                continue;
            }
            for sid in sids {
                if sid != sctx.root_id && !pruned_keep.contains(sid) && !root_fwd.contains(sid) {
                    excluded.insert(sid.clone());
                }
            }
        }
    }
    let opts_p = VerifyEvalOptions {
        overlay: Some(probe_ov.clone()),
        excluded_subjects: Some(excluded.clone()),
        ..opts.clone()
    };
    let outcomes_p = evaluate_invariants(sctx.ir, &opts_p, Some(sctx.control))?;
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
            ov_c.insert_known((sid.clone(), fname.clone()), v.clone());
        }
        let opts_c = VerifyEvalOptions {
            overlay: Some(ov_c),
            excluded_subjects: Some(excluded.clone()),
            ..opts.clone()
        };
        let outcomes_c = evaluate_invariants(sctx.ir, &opts_c, Some(sctx.control))?;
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
    missing_slots: &BTreeSet<(String, String, String)>,
    probe_ov: &SnapshotOverlay,
    opts: &VerifyEvalOptions,
) -> archsig_eval::EvalResult<Vec<String>> {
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
        if reaches_any_touched(sctx.snap, sid, penv, &touched_subjs) {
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
    if sctx.dep_mode == DepAnalysisMode::NaiveOracle {
        let mut all = Vec::with_capacity(snap.subjects.len());
        if snap.subjects.contains_key(root_id) {
            all.push(root_id.to_owned());
        }
        for sid in snap.subjects.keys() {
            if sid != root_id {
                all.push(sid.clone());
            }
        }
        return Ok(all);
    }
    let owned_graph;
    let graph = match sctx.ref_graph {
        Some(g) => g,
        None => {
            owned_graph = SnapshotRefGraph::build(snap, sctx.overlay);
            &owned_graph
        }
    };

    let root_tq = snap.subjects.get(root_id).map(|s| s.type_qname.as_str());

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
        if let Some(children) = graph.owned_by.get(&cur_id) {
            for src_id in children {
                let is_sibling_root = snap
                    .subjects
                    .get(src_id)
                    .is_some_and(|s| root_tq.is_some_and(|rtq| entity_matches_qname(&s.type_qname, rtq)));
                if !is_sibling_root && !visited.contains(src_id) {
                    back_queue.push_back(src_id.clone());
                }
            }
        }
        if let Some(inc) = graph.rev_refs.get(&cur_id) {
            for src_id in inc {
                let is_sibling_root = snap
                    .subjects
                    .get(src_id)
                    .is_some_and(|s| root_tq.is_some_and(|rtq| entity_matches_qname(&s.type_qname, rtq)));
                if !is_sibling_root && !visited.contains(src_id) {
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
        graph,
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
            for (tq, sids) in &snap.subjects_by_type {
                if !entity_matches_qname(tq, qent) {
                    continue;
                }
                for sid in sids {
                    if visited.contains(sid) {
                        continue;
                    }
                    if self_quant || !graph.reaches_other_root_only(snap, sid, root_id, root_tq) {
                        if visited.insert(sid.clone()) {
                            order.push(sid.clone());
                            newly_added.push(sid.clone());
                        }
                    } else {
                        deferred.push(sid.clone());
                    }
                }
            }
        }
        if !deferred.is_empty() {
            let probed = if info.quant_pruning_safety != QuantPruningSafety::SafeSinglePositive {
                deferred
            } else {
                let penv = ProbeEnv {
                    root_id,
                    root_tq,
                    has_nested_root_owned_all: info.has_nested_root_owned_all,
                    visited: &visited,
                    graph,
                };
                let _ = sctx.varying_rev_reachable;
                probe_deferred_quant_subjects(sctx, &deferred, &penv)?
            };
            for sid in probed {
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
            for (tq, sids) in &snap.subjects_by_type {
                if !missing_ents
                    .iter()
                    .any(|ent| entity_matches_qname(tq, ent))
                {
                    continue;
                }
                for sid in sids {
                    if !visited.contains(sid)
                        && !graph.reaches_other_root_only(snap, sid, root_id, root_tq)
                        && visited.insert(sid.clone())
                    {
                        order.push(sid.clone());
                        newly_added.push(sid.clone());
                    }
                }
            }
            if !newly_added.is_empty() {
                expand_forward(&expand_env, &newly_added, &mut visited, &mut order);
            }
        }
    }

    Ok(order)
}
