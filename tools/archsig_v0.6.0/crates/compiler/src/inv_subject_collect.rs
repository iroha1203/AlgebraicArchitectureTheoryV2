//! Connected-component subject collection and 1-shot dependency probing for 1-param invariants.

use crate::inv_support::{InvSupportInfo, entity_matches_qname};
use archsig_common::control::Control;
use archsig_eval::overlay::SnapshotOverlay;
use archsig_eval::{InvariantStatus, VerifyEvalOptions, evaluate_invariants};
use archsig_ir::model::{FieldState, IrSnapshot, IrSubject, IrValue};
use archsig_ir::{IrInvariant, UndeterminedCode, UnifiedIr};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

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

fn reaches_any_touched(
    snap: &IrSnapshot,
    start_id: &str,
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
        if let Some(owner) = &subj.owned_by
            && snap.subjects.contains_key(owner)
            && !seen.contains(owner)
        {
            queue.push_back(owner.clone());
        }
        for child_id in &subj.children {
            if snap.subjects.contains_key(child_id) && !seen.contains(child_id) {
                queue.push_back(child_id.clone());
            }
        }
        for target in subject_eff_refs(snap, &cur_id, subj, overlay) {
            if snap.subjects.contains_key(&target) && !seen.contains(&target) {
                queue.push_back(target);
            }
        }
    }
    false
}

fn probe_deferred_quant_subjects(
    sctx: &SubjectCollectCtx<'_>,
    deferred: &[String],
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
    let param_name = &sctx.inv.entity_params[0].0;
    let bindings = BTreeMap::from([(
        param_name.clone(),
        (sctx.snap_id.to_owned(), sctx.root_id.to_owned()),
    )]);
    let opts = VerifyEvalOptions {
        snapshot: Some(sctx.snap_id.to_owned()),
        targets: vec![sctx.inv.qname.clone()],
        bindings,
        overlay: Some(probe_ov),
    };
    let outcomes = evaluate_invariants(sctx.ir, &opts, Some(sctx.control))?;
    let Some(first) = outcomes.first() else {
        return Ok(deferred.to_vec());
    };
    match &first.status {
        InvariantStatus::Established { .. } | InvariantStatus::Refuted { .. } => Ok(Vec::new()),
        InvariantStatus::Undetermined {
            code,
            missing_slots,
            ..
        } => {
            if (*code != UndeterminedCode::UnobservedDependency && missing_slots.is_empty())
                || (sctx.info.has_branch_in_quant && !missing_slots.is_empty())
            {
                return Ok(deferred.to_vec());
            }
            let touched_subjs: BTreeSet<&str> =
                missing_slots.iter().map(|(_, s, _)| s.as_str()).collect();
            let mut needed = Vec::new();
            for sid in deferred {
                if reaches_any_touched(sctx.snap, sid, sctx.overlay, &touched_subjs) {
                    needed.push(sid.clone());
                }
            }
            Ok(needed)
        }
    }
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
            for sid in probe_deferred_quant_subjects(sctx, &deferred)? {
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
