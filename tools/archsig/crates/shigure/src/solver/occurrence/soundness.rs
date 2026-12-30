//! 一般有限設定での集合分割列挙と健全性検証。

use super::format_and_attr::build_class_lookup;
use super::setting_17_5::compute_eval_equivalence_classes;
use super::{SoundAnalysisOutcome, map_algebra_error_to_silence};
use crate::algebra::congruence::PredicateRecordKind;
use crate::algebra::partition::{enumerate_set_partitions, partition_refines};
use crate::ir::occurrence::{CheckedOccurrenceTask, OccurrenceReadingSpec};
use crate::ir::provenance::MathClause;
use crate::ir::result::{ApplicabilityCheck, SilenceReason};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn analyze_general_finite(
    task: &CheckedOccurrenceTask,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<SoundAnalysisOutcome, SilenceReason> {
    let mut per_sort_partitions: Vec<(String, Vec<Vec<Vec<String>>>)> = Vec::new();
    let max_part = crate::solver::runner::resolve_limit(
        task.max_partitions(),
        crate::control::limit_get(|l| l.max_set_partitions),
    );
    for sort in task.sorts() {
        let parts = if sort.is_fixed_value {
            vec![sort.elements.iter().map(|e| vec![e.clone()]).collect()]
        } else {
            enumerate_set_partitions(&sort.elements, max_part)
                .map_err(map_algebra_error_to_silence)?
        };
        per_sort_partitions.push((sort.name.clone(), parts));
    }

    let mut combinations = vec![BTreeMap::new()];
    for (s_name, parts) in &per_sort_partitions {
        let mut next = Vec::new();
        for base in &combinations {
            for (pi, p) in parts.iter().enumerate() {
                if pi & 63 == 0 {
                    crate::control::check_cancelled_silence("occurrence_partition_product")?;
                }
                if next.len() >= max_part {
                    return Err(SilenceReason::ResourceLimitExceeded {
                        limit_name: "max_set_partitions".to_owned(),
                        limit: max_part as u64,
                        observed: (next.len() + 1) as u64,
                        detail: format!(
                            "product of sound partition candidates exceeds max_partitions ({max_part})"
                        ),
                    });
                }
                let mut m = base.clone();
                m.insert(s_name.clone(), p.clone());
                next.push(m);
            }
        }
        combinations = next;
    }

    let all_readings: Vec<OccurrenceReadingSpec> = task
        .base_readings()
        .iter()
        .chain(task.explicit_contexts())
        .cloned()
        .collect();

    let mut sound_partitions = Vec::new();
    for cand in combinations {
        let lookup = build_class_lookup(&cand);
        if is_partition_sound(task, &all_readings, &lookup)? {
            sound_partitions.push(cand);
        }
    }

    checks.push(ApplicabilityCheck::passed(
        "general_finite_sound_identifications_enumerated",
        MathClause::AatCh17Ex17Dot7,
    ));

    let coarsest_sound_classes = sound_partitions
        .iter()
        .find(|cand| {
            sound_partitions.iter().all(|other| {
                task.sorts()
                    .iter()
                    .all(|s| partition_refines(&other[&s.name], &cand[&s.name]))
            })
        })
        .cloned();

    let ctx_classes = compute_eval_equivalence_classes(task);
    let sound_count = Some(sound_partitions.len());

    Ok(SoundAnalysisOutcome {
        context_equivalence_classes: ctx_classes,
        separating_contexts: vec![],
        sound_partitions,
        sound_identifications_count: sound_count,
        coarsest_sound_classes,
        extra_collisions: vec![],
    })
}

pub(in crate::solver) fn is_partition_sound(
    task: &CheckedOccurrenceTask,
    readings: &[OccurrenceReadingSpec],
    class_of: &BTreeMap<&str, BTreeMap<&str, usize>>,
) -> Result<bool, SilenceReason> {
    for (s, lhs, rhs) in task.identity_requests() {
        if class_of[s.as_str()][lhs.as_str()] != class_of[s.as_str()][rhs.as_str()] {
            return Ok(false);
        }
    }

    for s in task.sorts().iter().filter(|s| s.is_fixed_value) {
        let seen: BTreeSet<usize> = s
            .elements
            .iter()
            .map(|e| class_of[s.name.as_str()][e.as_str()])
            .collect();
        if seen.len() != s.elements.len() {
            return Ok(false);
        }
    }

    let preserve_set: BTreeSet<&str> = task
        .preserve_full_domains()
        .iter()
        .map(String::as_str)
        .collect();
    let preserve_all = preserve_set.contains("*");
    for r in readings {
        let mut class_val: BTreeMap<usize, Option<&str>> = BTreeMap::new();
        for (elem, val_opt) in &r.values {
            let cid = class_of[r.sort.as_str()][elem.as_str()];
            let v = val_opt.as_deref();
            if let Some(prev) = class_val.get(&cid) {
                if *prev != v {
                    return Ok(false);
                }
            } else {
                class_val.insert(cid, v);
            }
        }
    }

    let pos_ops: Vec<_> = task.op_records().iter().filter(|r| r.positive).collect();
    let neg_ops: Vec<_> = task.op_records().iter().filter(|r| !r.positive).collect();
    let tuple_cids = |arg_sorts: &[String], args: &[String]| -> Vec<usize> {
        arg_sorts
            .iter()
            .zip(args)
            .map(|(s, a)| class_of[s.as_str()][a.as_str()])
            .collect()
    };

    for i in 0..pos_ops.len() {
        let r1 = pos_ops[i];
        let c1 = tuple_cids(&r1.arg_sorts, &r1.args);
        let o1 = class_of[r1.out_sort.as_str()][r1.output.as_str()];
        for r2 in &pos_ops[i + 1..] {
            if r1.op_name == r2.op_name
                && r1.arg_sorts == r2.arg_sorts
                && r1.out_sort == r2.out_sort
                && c1 == tuple_cids(&r2.arg_sorts, &r2.args)
                && o1 != class_of[r2.out_sort.as_str()][r2.output.as_str()]
            {
                return Ok(false);
            }
        }
        for neg in &neg_ops {
            if r1.op_name == neg.op_name
                && r1.arg_sorts == neg.arg_sorts
                && r1.out_sort == neg.out_sort
                && c1 == tuple_cids(&neg.arg_sorts, &neg.args)
                && o1 == class_of[neg.out_sort.as_str()][neg.output.as_str()]
            {
                return Ok(false);
            }
        }
    }

    let mut pos_preds: Vec<(&PredicateRecordKind, &str, &[String], &[String])> = task
        .pred_records()
        .iter()
        .filter(|r| r.positive)
        .map(|r| {
            (
                &r.kind,
                r.name.as_str(),
                r.arg_sorts.as_slice(),
                r.args.as_slice(),
            )
        })
        .collect();
    for r in &pos_ops {
        pos_preds.push((
            &PredicateRecordKind::Domain,
            r.op_name.as_str(),
            r.arg_sorts.as_slice(),
            r.args.as_slice(),
        ));
    }

    for neg in task.pred_records().iter().filter(|r| !r.positive) {
        let nc = tuple_cids(&neg.arg_sorts, &neg.args);
        for &(pk, pn, pas, pa) in &pos_preds {
            if *pk == neg.kind
                && pn == neg.name
                && pas == neg.arg_sorts.as_slice()
                && tuple_cids(pas, pa) == nc
            {
                return Ok(false);
            }
        }
    }

    let unique_preds: BTreeSet<(&PredicateRecordKind, &str, &[String])> = pos_preds
        .iter()
        .map(|(pk, pn, pas, _)| (*pk, *pn, *pas))
        .collect();
    let max_tuples = crate::control::limit_get(|l| l.max_subset_steps);
    for (pk, pn, pas) in unique_preds {
        let want_full = preserve_all || preserve_set.contains(pn);
        if !want_full {
            continue;
        }
        let pos_cid_tuples: BTreeSet<Vec<usize>> = pos_preds
            .iter()
            .filter(|(k, n, s, _)| *k == pk && *n == pn && *s == pas)
            .map(|(_, _, s, a)| tuple_cids(s, a))
            .collect();
        let pos_arg_tuples: BTreeSet<Vec<&str>> = pos_preds
            .iter()
            .filter(|(k, n, s, _)| *k == pk && *n == pn && *s == pas)
            .map(|(_, _, _, a)| a.iter().map(String::as_str).collect())
            .collect();
        let mut total = 1usize;
        for s_name in pas {
            let n_elems = task
                .sorts()
                .iter()
                .find(|s| s.name == *s_name)
                .map_or(0, |s| s.elements.len());
            total = total.saturating_mul(n_elems);
            if total > max_tuples {
                return Err(SilenceReason::ResourceLimitExceeded {
                    limit_name: "max_subset_steps".to_owned(),
                    limit: max_tuples as u64,
                    observed: total as u64,
                    detail: format!(
                        "sound partition full tuple enumeration {total} exceeds limit ({max_tuples})"
                    ),
                });
            }
        }
        let mut all_tuples = vec![vec![]];
        for s_name in pas {
            let elems = &task
                .sorts()
                .iter()
                .find(|s| s.name == *s_name)
                .expect("validated sort")
                .elements;
            let mut next = Vec::new();
            for (pi, prefix) in all_tuples.iter().enumerate() {
                if pi & 63 == 0 {
                    crate::control::check_cancelled_silence("occurrence_is_partition_sound")?;
                }
                for e in elems {
                    let mut row = prefix.clone();
                    row.push(e.as_str());
                    next.push(row);
                }
            }
            all_tuples = next;
        }
        for tup in all_tuples {
            if !pos_arg_tuples.contains(&tup) {
                let cids: Vec<usize> = pas
                    .iter()
                    .zip(&tup)
                    .map(|(s, a)| class_of[s.as_str()][*a])
                    .collect();
                if pos_cid_tuples.contains(&cids) {
                    return Ok(false);
                }
            }
        }
    }

    Ok(true)
}

// =========================================================================
// 衝突・分離文脈の整形、および命題 17.11 補助属性の最小値域構成・再評価検算
// =========================================================================
