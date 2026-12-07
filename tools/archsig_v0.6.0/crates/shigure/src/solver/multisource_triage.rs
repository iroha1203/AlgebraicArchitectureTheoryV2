//! `shigure_multisource` 結果の多源トリアージ項目生成（AC4）。

use crate::ir::multisource::CheckedMultisourceTask;
use crate::ir::provenance::OriginKind;
use crate::ir::result::revision_multisource::{MultisourceTriageItem, SupportGoalDetail};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn build_triage_items(
    task: &CheckedMultisourceTask,
    minimal_conflict_sets: &[Vec<String>],
    support_goal: Option<&SupportGoalDetail>,
) -> Vec<MultisourceTriageItem> {
    let source_kind: BTreeMap<&str, OriginKind> = task
        .sources()
        .iter()
        .map(|s| (s.source_id.as_str(), s.origin.kind))
        .collect();
    let mut cand_by_id: BTreeMap<&str, (&str, OriginKind)> = BTreeMap::new();
    let mut cands_by_origin: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    if let Some(sg_spec) = task.support_goal() {
        for c in &sg_spec.candidates {
            cand_by_id.insert(c.id.as_str(), (c.origin.origin_id.as_str(), c.origin.kind));
            cands_by_origin
                .entry(c.origin.origin_id.as_str())
                .or_default()
                .push(c.id.as_str());
        }
    }

    let mut items = Vec::new();
    for cset in minimal_conflict_sets {
        let mut kinds = BTreeSet::new();
        let mut cand_ids = BTreeSet::new();
        for sid in cset {
            if let Some(&k) = source_kind.get(sid.as_str()) {
                kinds.insert(k);
            }
            if let Some(list) = cands_by_origin.get(sid.as_str()) {
                for &cid in list {
                    cand_ids.insert(cid.to_owned());
                }
            } else if cand_by_id.contains_key(sid.as_str()) {
                cand_ids.insert(sid.clone());
            }
        }
        let has_llm = kinds.contains(&OriginKind::LlmCandidate);
        let priority = if has_llm {
            "high_llm_candidate"
        } else {
            "medium_conflict"
        };
        let reason = if has_llm {
            format!(
                "minimal conflict set involves unverified LLM candidate origin(s): {}",
                cset.join(", ")
            )
        } else {
            format!("minimal conflict set across sources: {}", cset.join(", "))
        };
        items.push(MultisourceTriageItem {
            priority: priority.to_owned(),
            kind: "conflict_set".to_owned(),
            source_ids: cset.clone(),
            candidate_ids: cand_ids.into_iter().collect(),
            origin_kinds: kinds.into_iter().collect(),
            reason,
            locations: Vec::new(),
        });
    }

    if let Some(sg) = support_goal {
        for sup in &sg.minimal_supports {
            if sup.support.is_empty() {
                continue;
            }
            let mut origins = BTreeSet::new();
            let mut kinds = BTreeSet::new();
            for cid in &sup.support {
                if let Some(&(oid, kind)) = cand_by_id.get(cid.as_str()) {
                    origins.insert(oid.to_owned());
                    kinds.insert(kind);
                }
            }
            let has_llm = kinds.contains(&OriginKind::LlmCandidate);
            let priority = if has_llm {
                "high_llm_candidate"
            } else {
                "low_unverified"
            };
            items.push(MultisourceTriageItem {
                priority: priority.to_owned(),
                kind: "support_candidate".to_owned(),
                source_ids: origins.into_iter().collect(),
                candidate_ids: sup.support.clone(),
                origin_kinds: kinds.into_iter().collect(),
                reason: format!(
                    "minimal candidate support requires verification: {}",
                    sup.support.join(", ")
                ),
                locations: Vec::new(),
            });
        }
        if let Some(witness) = &sg.insufficiency_witness {
            let mut all_cand_ids = Vec::new();
            let mut origins = BTreeSet::new();
            let mut kinds = BTreeSet::new();
            for (cid, (oid, kind)) in &cand_by_id {
                all_cand_ids.push((*cid).to_owned());
                origins.insert((*oid).to_owned());
                kinds.insert(*kind);
            }
            let has_llm = kinds.contains(&OriginKind::LlmCandidate);
            items.push(MultisourceTriageItem {
                priority: if has_llm {
                    "high_llm_candidate"
                } else {
                    "medium_conflict"
                }
                .to_owned(),
                kind: "insufficient_candidates".to_owned(),
                source_ids: origins.into_iter().collect(),
                candidate_ids: all_cand_ids,
                origin_kinds: kinds.into_iter().collect(),
                reason: format!(
                    "candidates are insufficient to support goal (witness has {} coord(s))",
                    witness.len()
                ),
                locations: Vec::new(),
            });
        }
    }

    fn prio_rank(p: &str) -> u8 {
        match p {
            "high_llm_candidate" => 0,
            "medium_conflict" => 1,
            _ => 2,
        }
    }
    items.sort_by(|a, b| {
        (
            prio_rank(&a.priority),
            &a.kind,
            &a.source_ids,
            &a.candidate_ids,
        )
            .cmp(&(
                prio_rank(&b.priority),
                &b.kind,
                &b.source_ids,
                &b.candidate_ids,
            ))
    });
    items
}
