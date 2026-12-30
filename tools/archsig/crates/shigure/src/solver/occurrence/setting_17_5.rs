//! 設定 17.5（有限閉包・分割細分化）の入力構築・解析ヘルパ。

use super::SoundAnalysisOutcome;
use super::format_and_attr::{build_class_lookup, format_separating_witness};
use super::soundness::is_partition_sound;
use crate::algebra::congruence::PredicateRecordKind;
use crate::algebra::partition::{
    BaseReading, PartialOpTable, PartialRelTable, PartitionRefinementResult, RefinementInput,
    refine_partition,
};
use crate::ir::occurrence::{
    CheckedOccurrenceTask, OccurrenceOpSpec, OccurrenceReadingSpec, OccurrenceRelSpec,
};
use crate::ir::provenance::MathClause;
use crate::ir::result::occurrence_partial::{OccurrenceCollisionDetail, SeparatingContextDetail};
use crate::ir::result::{ApplicabilityCheck, SilenceReason};
use std::collections::{BTreeMap, BTreeSet};

type Setting175Inputs = (
    BTreeMap<String, Vec<String>>,
    BTreeSet<String>,
    Vec<BaseReading>,
    Vec<PartialOpTable>,
    Vec<PartialRelTable>,
);

pub(super) fn build_setting_17_5_inputs(
    task: &CheckedOccurrenceTask,
) -> Result<Setting175Inputs, SilenceReason> {
    if let Some(neg_op) = task.op_records().iter().find(|rec| !rec.positive) {
        return Err(SilenceReason::ApplicabilityConditionNotMet {
            condition: "no_negative_output_records".to_owned(),
            detail: format!(
                "negative output record `{}`({}) != `{}` is not permitted when all records must be positive",
                neg_op.op_name,
                neg_op.args.join(", "),
                neg_op.output
            ),
        });
    }

    let sort_map: BTreeMap<String, Vec<String>> = task
        .sorts()
        .iter()
        .map(|s| (s.name.clone(), s.elements.clone()))
        .collect();
    let fixed_sorts: BTreeSet<String> = task
        .sorts()
        .iter()
        .filter(|s| s.is_fixed_value)
        .map(|s| s.name.clone())
        .collect();
    let base_readings: Vec<BaseReading> = task
        .base_readings()
        .iter()
        .chain(task.explicit_contexts())
        .map(|r| BaseReading {
            name: r.name.clone(),
            sort: r.sort.clone(),
            values: r.values.clone(),
        })
        .collect();

    let mut ops = Vec::new();
    for op in task.operations() {
        let entries = build_setting_17_5_op_entries(op, &sort_map, task)?;
        ops.push(PartialOpTable {
            name: op.name.clone(),
            arg_sorts: op.arg_sorts.clone(),
            out_sort: op.out_sort.clone(),
            entries,
        });
    }

    let mut rels = Vec::new();
    for rel in task.relations() {
        let entries = build_setting_17_5_rel_entries(rel, &sort_map, task)?;
        rels.push(PartialRelTable {
            name: rel.name.clone(),
            arg_sorts: rel.arg_sorts.clone(),
            entries,
        });
    }

    Ok((sort_map, fixed_sorts, base_readings, ops, rels))
}

pub(super) fn analyze_setting_17_5(
    task: &CheckedOccurrenceTask,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<SoundAnalysisOutcome, SilenceReason> {
    let (sort_map, fixed_sorts, base_readings, ops, rels) = build_setting_17_5_inputs(task)?;

    let max_iterations = crate::solver::runner::resolve_limit(
        task.max_partitions(),
        crate::control::limit_get(|l| l.max_set_partitions),
    );
    let ref_res: PartitionRefinementResult = refine_partition(&RefinementInput {
        sorts: sort_map.clone(),
        fixed_sorts: fixed_sorts.clone(),
        base_readings: base_readings.clone(),
        ops: ops.clone(),
        rels: rels.clone(),
        max_iterations,
    })
    .map_err(map_refinement_err)?;

    checks.push(ApplicabilityCheck::passed(
        "setting_17_5_context_refinement_computed",
        MathClause::AatCh17Thm17Dot6,
    ));

    let separating_contexts: Vec<SeparatingContextDetail> = ref_res
        .witnesses
        .iter()
        .map(format_separating_witness)
        .collect();

    let mut extra_collisions = Vec::new();
    let class_of = build_class_lookup(&ref_res.classes);
    for (s, lhs, rhs) in task.identity_requests() {
        let cl = class_of[s.as_str()][lhs.as_str()];
        let cr = class_of[s.as_str()][rhs.as_str()];
        if cl != cr {
            let rep_l = ref_res.classes[s.as_str()][cl][0].as_str();
            let rep_r = ref_res.classes[s.as_str()][cr][0].as_str();
            let witness_expr = ref_res
                .witnesses
                .iter()
                .find(|w| {
                    w.sort == *s
                        && (((w.lhs == *lhs && w.rhs == *rhs) || (w.lhs == *rhs && w.rhs == *lhs))
                            || ((w.lhs == rep_l && w.rhs == rep_r)
                                || (w.lhs == rep_r && w.rhs == rep_l)))
                })
                .map(|w| w.context_expr.clone())
                .unwrap_or_else(|| "context_mismatch".to_owned());
            extra_collisions.push(OccurrenceCollisionDetail {
                kind: "context_separation_conflict".to_owned(),
                detail: format!(
                    "identity request ({lhs}, {rhs}) on sort `{s}` is separated by context `{witness_expr}`"
                ),
                derivation_steps: vec![format!("[sep:{witness_expr}] {s}: {lhs} != {rhs}")],
            });
        }
    }

    let all_readings: Vec<OccurrenceReadingSpec> = task
        .base_readings()
        .iter()
        .chain(task.explicit_contexts())
        .cloned()
        .collect();
    if !extra_collisions.is_empty() || !is_partition_sound(task, &all_readings, &class_of)? {
        return Ok(SoundAnalysisOutcome {
            context_equivalence_classes: ref_res.classes,
            separating_contexts,
            sound_partitions: vec![],
            sound_identifications_count: Some(0),
            coarsest_sound_classes: None,
            extra_collisions,
        });
    }

    let mut sound_partitions = vec![ref_res.classes.clone()];
    if !task.initial_readouts().is_empty() {
        let mut init_readings = base_readings;
        for ro in task.initial_readouts() {
            let mut values = BTreeMap::new();
            for e in &sort_map[ro.sort.as_str()] {
                values.insert(e.clone(), ro.values.get(e).cloned());
            }
            init_readings.push(BaseReading {
                name: format!("__initial_readout_{}", ro.sort),
                sort: ro.sort.clone(),
                values,
            });
        }
        let kerp_res = refine_partition(&RefinementInput {
            sorts: sort_map,
            fixed_sorts,
            base_readings: init_readings,
            ops,
            rels,
            max_iterations,
        })
        .map_err(map_refinement_err)?;
        let kerp_lookup = build_class_lookup(&kerp_res.classes);
        if kerp_res.classes != ref_res.classes
            && is_partition_sound(task, &all_readings, &kerp_lookup)?
        {
            sound_partitions.push(kerp_res.classes);
        }
    }

    Ok(SoundAnalysisOutcome {
        context_equivalence_classes: ref_res.classes.clone(),
        separating_contexts,
        sound_partitions,
        sound_identifications_count: None,
        coarsest_sound_classes: Some(ref_res.classes),
        extra_collisions,
    })
}

fn map_refinement_err(err: crate::algebra::poly::AlgebraError) -> SilenceReason {
    SilenceReason::from_algebra_with(err, |err| {
        let detail = format!("{err:?}");
        if detail.contains("iteration bound") || detail.contains("exceeded") {
            SilenceReason::FiniteEnumerationOutOfScope { detail }
        } else {
            SilenceReason::ApplicabilityConditionNotMet {
                condition: "setting_17_5_closed".to_owned(),
                detail,
            }
        }
    })
}

/// 定義 17.4 式 (17.2) に従い、許容評価文脈族と固定値 sort のみから文脈同値 $\approx_{\mathcal{V}}$ を計算する。
pub(super) fn compute_eval_equivalence_classes(
    task: &CheckedOccurrenceTask,
) -> BTreeMap<String, Vec<Vec<String>>> {
    let mut result = BTreeMap::new();
    for s in task.sorts() {
        if s.is_fixed_value {
            result.insert(
                s.name.clone(),
                s.elements.iter().map(|e| vec![e.clone()]).collect(),
            );
            continue;
        }
        let mut by_sig: BTreeMap<Vec<Option<Option<&str>>>, Vec<String>> = BTreeMap::new();
        for elem in &s.elements {
            let sig: Vec<Option<Option<&str>>> = task
                .base_readings()
                .iter()
                .chain(task.explicit_contexts())
                .filter(|r| r.sort == s.name)
                .map(|r| r.values.get(elem).map(|opt| opt.as_deref()))
                .collect();
            by_sig.entry(sig).or_default().push(elem.clone());
        }
        let mut cls: Vec<Vec<String>> = by_sig
            .into_values()
            .map(|mut g| {
                g.sort();
                g
            })
            .collect();
        cls.sort();
        result.insert(s.name.clone(), cls);
    }
    result
}

fn build_setting_17_5_op_entries(
    op: &OccurrenceOpSpec,
    sort_map: &BTreeMap<String, Vec<String>>,
    task: &CheckedOccurrenceTask,
) -> Result<BTreeMap<Vec<String>, Option<String>>, SilenceReason> {
    let mut entries = BTreeMap::new();
    for rec in task.op_records() {
        if rec.positive
            && rec.op_name == op.name
            && rec.arg_sorts == op.arg_sorts
            && let Some(prev) = entries.insert(rec.args.clone(), Some(rec.output.clone()))
            && prev.as_deref() != Some(rec.output.as_str())
        {
            return Err(SilenceReason::ApplicabilityConditionNotMet {
                condition: "setting_17_5_functional_op".to_owned(),
                detail: format!(
                    "operation `{}` has conflicting outputs on ({})",
                    op.name,
                    rec.args.join(", ")
                ),
            });
        }
    }
    for rec in task.pred_records() {
        if !rec.positive
            && rec.kind == PredicateRecordKind::Domain
            && rec.name == op.name
            && rec.arg_sorts == op.arg_sorts
        {
            if op.is_total {
                return Err(SilenceReason::ApplicabilityConditionNotMet {
                    condition: "setting_17_5_total_op".to_owned(),
                    detail: format!(
                        "total operation `{}` has absent domain record on ({})",
                        op.name,
                        rec.args.join(", ")
                    ),
                });
            }
            if let Some(Some(prev_out)) = entries.insert(rec.args.clone(), None) {
                return Err(SilenceReason::ApplicabilityConditionNotMet {
                    condition: "setting_17_5_consistent_op_domain".to_owned(),
                    detail: format!(
                        "operation `{}` has both output `{prev_out}` and absent domain on ({})",
                        op.name,
                        rec.args.join(", ")
                    ),
                });
            }
        }
    }

    let expected = count_arg_product(&op.arg_sorts, sort_map);
    if entries.len() != expected {
        return Err(SilenceReason::ApplicabilityConditionNotMet {
            condition: "setting_17_5_closed".to_owned(),
            detail: format!(
                "operation `{}` defines {} of {} tuples (incomplete domain under setting 17.5)",
                op.name,
                entries.len(),
                expected
            ),
        });
    }
    Ok(entries)
}

fn build_setting_17_5_rel_entries(
    rel: &OccurrenceRelSpec,
    sort_map: &BTreeMap<String, Vec<String>>,
    task: &CheckedOccurrenceTask,
) -> Result<BTreeMap<Vec<String>, bool>, SilenceReason> {
    let mut entries = BTreeMap::new();
    for rec in task.pred_records() {
        if rec.kind == PredicateRecordKind::Relation
            && rec.name == rel.name
            && rec.arg_sorts == rel.arg_sorts
            && let Some(prev) = entries.insert(rec.args.clone(), rec.positive)
            && prev != rec.positive
        {
            return Err(SilenceReason::ApplicabilityConditionNotMet {
                condition: "setting_17_5_consistent_rel".to_owned(),
                detail: format!(
                    "relation `{}` has conflicting records on ({})",
                    rel.name,
                    rec.args.join(", ")
                ),
            });
        }
    }

    let expected = count_arg_product(&rel.arg_sorts, sort_map);
    if entries.len() != expected {
        return Err(SilenceReason::ApplicabilityConditionNotMet {
            condition: "setting_17_5_closed".to_owned(),
            detail: format!(
                "relation `{}` defines {} of {} tuples (incomplete relation table under setting 17.5)",
                rel.name,
                entries.len(),
                expected
            ),
        });
    }
    Ok(entries)
}

pub(super) fn count_arg_product(
    arg_sorts: &[String],
    sort_map: &BTreeMap<String, Vec<String>>,
) -> usize {
    arg_sorts
        .iter()
        .map(|s| sort_map[s].len())
        .try_fold(1usize, |acc, x| acc.checked_mul(x))
        .unwrap_or(usize::MAX)
}
