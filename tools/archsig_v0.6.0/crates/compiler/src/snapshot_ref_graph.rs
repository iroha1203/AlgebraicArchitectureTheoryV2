//! スナップショット単位の事前計算参照グラフ（`SubjectRef` / `owned_by` / ルート到達可能性）。

use crate::inv_support::entity_matches_qname;
use archsig_eval::overlay::SnapshotOverlay;
use archsig_ir::model::{FieldState, IrSnapshot, IrSubject, IrValue};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

/// `(snap, overlay)` につき 1 回だけ構築し、subject 収集や枝刈り証明で使い回す不変参照グラフ。
#[derive(Clone, Debug, Default)]
pub(crate) struct SnapshotRefGraph {
    pub owned_by: BTreeMap<String, Vec<String>>,
    pub fwd_refs: BTreeMap<String, Vec<String>>,
    pub rev_refs: BTreeMap<String, Vec<String>>,
    root_reach_by_type: BTreeMap<String, BTreeMap<String, BTreeSet<String>>>,
}

pub(crate) fn extract_subject_refs_from_value(val: &IrValue, snap_id: &str, out: &mut Vec<String>) {
    match val {
        IrValue::SubjectRef { snapshot, subject } if snapshot == snap_id => {
            out.push(subject.clone());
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

pub(crate) fn subject_eff_refs(
    snap: &IrSnapshot,
    subj_id: &str,
    subj: &IrSubject,
    overlay: Option<&SnapshotOverlay>,
) -> Vec<String> {
    let mut refs = Vec::new();
    for (fname, fstate) in &subj.fields {
        let eff_val =
            match overlay.and_then(|ov| ov.overrides.get(&(subj_id.to_owned(), fname.clone()))) {
                Some(opt) => opt.as_ref(),
                None => match fstate {
                    FieldState::Known { value, .. } => Some(value),
                    FieldState::Missing { .. } => None,
                },
            };
        if let Some(v) = eff_val {
            extract_subject_refs_from_value(v, &snap.id, &mut refs);
        }
    }
    refs
}

impl SnapshotRefGraph {
    /// `(snap, overlay)` 上の全 `owned_by`・`fwd_refs`・`rev_refs` 隣接リストを構築する。
    pub(crate) fn build(snap: &IrSnapshot, overlay: Option<&SnapshotOverlay>) -> Self {
        let mut owned_by: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let mut fwd_refs: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let mut rev_refs: BTreeMap<String, Vec<String>> = BTreeMap::new();

        for (sid, subj) in &snap.subjects {
            if let Some(owner) = &subj.owned_by
                && snap.subjects.contains_key(owner)
            {
                owned_by.entry(owner.clone()).or_default().push(sid.clone());
            }
            let raw_refs = subject_eff_refs(snap, sid, subj, overlay);
            let mut valid_refs = Vec::new();
            for target in raw_refs {
                if snap.subjects.contains_key(&target) {
                    rev_refs
                        .entry(target.clone())
                        .or_default()
                        .push(sid.clone());
                    valid_refs.push(target);
                }
            }
            if !valid_refs.is_empty() {
                fwd_refs.insert(sid.clone(), valid_refs);
            }
        }

        Self {
            owned_by,
            fwd_refs,
            rev_refs,
            root_reach_by_type: BTreeMap::new(),
        }
    }

    /// 指定ルート型 `root_tq` について、各 subject から非ルート中間ノード経由で到達可能なルート集合を事前計算する。
    pub(crate) fn precompute_root_reach(&mut self, snap: &IrSnapshot, root_tq: &str) {
        if self.root_reach_by_type.contains_key(root_tq) {
            return;
        }
        let mut reach: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        let mut root_ids = Vec::new();
        for (tq, sids) in &snap.subjects_by_type {
            if entity_matches_qname(tq, root_tq) {
                root_ids.extend(sids.iter().cloned());
            }
        }

        for r_id in root_ids {
            let mut seen_for_root = BTreeSet::new();
            let mut queue = VecDeque::new();
            queue.push_back((r_id.clone(), true));
            while let Some((cur_id, is_seed)) = queue.pop_front() {
                let Some(subj) = snap.subjects.get(&cur_id) else {
                    continue;
                };
                if !is_seed && entity_matches_qname(&subj.type_qname, root_tq) {
                    continue;
                }
                if let Some(children) = self.owned_by.get(&cur_id) {
                    for pred_id in children {
                        reach
                            .entry(pred_id.clone())
                            .or_default()
                            .insert(r_id.clone());
                        if seen_for_root.insert(pred_id.clone()) {
                            queue.push_back((pred_id.clone(), false));
                        }
                    }
                }
                if let Some(srcs) = self.rev_refs.get(&cur_id) {
                    for pred_id in srcs {
                        reach
                            .entry(pred_id.clone())
                            .or_default()
                            .insert(r_id.clone());
                        if seen_for_root.insert(pred_id.clone()) {
                            queue.push_back((pred_id.clone(), false));
                        }
                    }
                }
            }
        }

        self.root_reach_by_type.insert(root_tq.to_owned(), reach);
    }

    /// 対象 subject 集合のユニークな `type_qname` ごとにルート到達集合を事前計算する。
    pub(crate) fn precompute_for_root_types(
        &mut self,
        snap: &IrSnapshot,
        types: impl IntoIterator<Item = String>,
    ) {
        for rtq in types {
            self.precompute_root_reach(snap, &rtq);
        }
    }

    /// `start_id` が他ルートへ到達し、かつ自身 `root_id` には到達しない場合に `true` を返す（`O(1)` 判定優先）。
    pub(crate) fn reaches_other_root_only(
        &self,
        snap: &IrSnapshot,
        start_id: &str,
        root_id: &str,
        root_tq: Option<&str>,
    ) -> bool {
        let Some(rtq) = root_tq else {
            return false;
        };
        if let Some(by_subj) = self.root_reach_by_type.get(rtq) {
            return by_subj
                .get(start_id)
                .is_some_and(|reached| !reached.is_empty() && !reached.contains(root_id));
        }

        // フォールバック BFS（事前計算されなかった任意ルート型向け）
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
            if let Some(targets) = self.fwd_refs.get(&cur_id) {
                for target in targets {
                    let Some(target_subj) = snap.subjects.get(target) else {
                        continue;
                    };
                    if entity_matches_qname(&target_subj.type_qname, rtq) {
                        if target == root_id {
                            found_this_root = true;
                        } else {
                            found_other_root = true;
                        }
                    } else if !seen.contains(target) {
                        queue.push_back(target.clone());
                    }
                }
            }
        }
        found_other_root && !found_this_root
    }

    /// `seeds` の値・属性へ到達しうる全 subject（`fwd_refs` 逆辺・`owned_by` 親・`children` 親）を BFS で収集する。
    pub(crate) fn backward_reachable(
        &self,
        snap: &IrSnapshot,
        seeds: &BTreeSet<String>,
    ) -> BTreeSet<String> {
        if seeds.is_empty() {
            return BTreeSet::new();
        }
        let mut child_parents: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
        for (pid, psubj) in &snap.subjects {
            for cid in &psubj.children {
                child_parents
                    .entry(cid.as_str())
                    .or_default()
                    .push(pid.as_str());
            }
        }
        let mut visited: BTreeSet<String> = seeds.clone();
        let mut queue: VecDeque<String> = seeds.iter().cloned().collect();
        while let Some(cur) = queue.pop_front() {
            if let Some(refs) = self.rev_refs.get(&cur) {
                for src in refs {
                    if visited.insert(src.clone()) {
                        queue.push_back(src.clone());
                    }
                }
            }
            if let Some(owner) = snap.subjects.get(&cur).and_then(|s| s.owned_by.as_deref())
                && snap.subjects.contains_key(owner)
                && visited.insert(owner.to_owned())
            {
                queue.push_back(owner.to_owned());
            }
            if let Some(parents) = child_parents.get(cur.as_str()) {
                for parent in parents {
                    let p = (*parent).to_owned();
                    if visited.insert(p.clone()) {
                        queue.push_back(p);
                    }
                }
            }
        }
        visited
    }
}
