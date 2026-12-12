//! AAT 第17章（出現同定・使用文脈同値・補助属性の最小値域）の計算核
//! （`shigure_occurrence`）。

use crate::algebra::congruence::{
    CollisionKind, CollisionWitness, CongruenceInput, CongruenceSort, DerivationReason,
    DerivationStep, PredicateRecord, PredicateRecordKind, compute_congruence_closure,
};
use crate::algebra::partition::{
    BaseReading, PartialOpTable, PartialRelTable, PartitionRefinementResult, RefinementInput,
    SeparatingWitness, enumerate_set_partitions, partition_refines, refine_partition,
};
use crate::ir::change::PointDomain;
use crate::ir::occurrence::{
    CheckedOccurrenceTask, OccurrenceOpSpec, OccurrenceReadingSpec, OccurrenceRelSpec,
};
use crate::ir::provenance::{MathClause, Provenance};
use crate::ir::result::occurrence_partial::{
    AttributeRealizationDetail, OccurrenceCollisionDetail, OccurrenceOutcomeDetail,
    SeparatingContextDetail,
};
use crate::ir::result::{
    ApplicabilityCheck, ReevalCheck, SilenceReason, SolverDetail, SolverOutcome, Verdict,
};
use crate::ir::term::CoeffDomain;
use std::collections::{BTreeMap, BTreeSet};

/// `shigure_occurrence`（第17章）の計算核入口。
pub fn solve_occurrence_task(task: &CheckedOccurrenceTask) -> SolverOutcome {
    let provenance = with_ch17_clauses(task.provenance());
    let mut runner = crate::solver::runner::TaskRunner::from_provenance(
        "occurrence",
        CoeffDomain::Z,
        PointDomain::RationalPoints,
        provenance,
    );
    if let Err(reason) = runner.check_cancelled() {
        return runner.undetermined(reason);
    }

    if let Err(reason) = runner.require_observed(
        task.undeclared_unobserved_slots(),
        MathClause::AatCh17Thm17Dot2,
    ) {
        return runner.undetermined(reason);
    }

    // Step (a): 定理 17.2・命題 17.3 の最小機能閉包と衝突検算（定義 17.1 の G_e^+ => D_p^+ を補完）
    let cong_input = build_congruence_input(task);
    let cong = match compute_congruence_closure(&cong_input) {
        Ok(res) => res,
        Err(err) => {
            let detail = format!("{err:?}");
            let reason = map_algebra_error_to_silence(err);
            runner.check_failed(
                "congruence_closure_within_bound",
                MathClause::AatCh17Thm17Dot2,
                detail,
            );
            return runner.undetermined(reason);
        }
    };
    runner.check_passed(
        "minimal_functional_closure_computed",
        MathClause::AatCh17Thm17Dot2,
    );

    let formatted_collisions: Vec<OccurrenceCollisionDetail> =
        cong.collisions.iter().map(format_collision).collect();

    if !cong.collisions.is_empty() {
        if cong.derivation_verified {
            runner.check_passed(
                "collision_witness_derivation_verified",
                MathClause::AatCh17Thm17Dot2,
            );
        } else {
            runner.check_failed(
                "collision_witness_derivation_verified",
                MathClause::AatCh17Thm17Dot2,
                "collision derivation step verification failed",
            );
        }
        let max_iterations = runner.resolve_limit(task.max_partitions(), |l| l.max_set_partitions);
        let eval_ctx = if task.context_closed_17_5()
            && let Ok((sort_map, fixed_sorts, base_readings, ops, rels)) =
                build_setting_17_5_inputs(task)
            && let Ok(ref_res) = refine_partition(&RefinementInput {
                sorts: sort_map,
                fixed_sorts,
                base_readings,
                ops,
                rels,
                max_iterations,
            }) {
            ref_res.classes
        } else {
            compute_eval_equivalence_classes(task)
        };
        let attr_fail = if !task.initial_readouts().is_empty() {
            Some(compute_attribute_failure_with_eval_kappa(
                task,
                &eval_ctx,
                "functional congruence closure collided before finding a sound attribute realization",
            ))
        } else {
            None
        };
        let detail = OccurrenceOutcomeDetail {
            minimal_functional_classes: cong.classes,
            collisions: formatted_collisions,
            derivation_verified: cong.derivation_verified,
            context_closed_17_5: task.context_closed_17_5(),
            context_equivalence_classes: eval_ctx,
            separating_contexts: vec![],
            sound_identifications_count: Some(0),
            coarsest_sound_exists: false,
            coarsest_sound_classes: None,
            attribute_realization: attr_fail,
        };
        return runner.finish(Verdict::Refuted, SolverDetail::Occurrence(Box::new(detail)));
    }

    // Step (b): 設定 17.5 の反復細分（定理 17.6・命題 17.8）または一般有限健全同定の全列挙（例 17.7）
    let sound_analysis = if task.context_closed_17_5() {
        analyze_setting_17_5(task, runner.checks_mut())
    } else {
        analyze_general_finite(task, runner.checks_mut())
    };

    let sound = match sound_analysis {
        Ok(s) => s,
        Err(silence) => {
            let detail = OccurrenceOutcomeDetail {
                minimal_functional_classes: cong.classes,
                collisions: vec![],
                derivation_verified: cong.derivation_verified,
                context_closed_17_5: task.context_closed_17_5(),
                context_equivalence_classes: BTreeMap::new(),
                separating_contexts: vec![],
                sound_identifications_count: None,
                coarsest_sound_exists: false,
                coarsest_sound_classes: None,
                attribute_realization: None,
            };
            return runner
                .undetermined_with_detail(silence, SolverDetail::Occurrence(Box::new(detail)));
        }
    };

    let mut collisions = formatted_collisions;
    collisions.extend(sound.extra_collisions);

    if sound.sound_partitions.is_empty() {
        let attr_fail = if !task.initial_readouts().is_empty() {
            Some(compute_attribute_failure_with_eval_kappa(
                task,
                &sound.context_equivalence_classes,
                "no sound identification satisfies both identity requests and context separation",
            ))
        } else {
            None
        };
        let detail = OccurrenceOutcomeDetail {
            minimal_functional_classes: cong.classes,
            collisions,
            derivation_verified: cong.derivation_verified,
            context_closed_17_5: task.context_closed_17_5(),
            context_equivalence_classes: sound.context_equivalence_classes,
            separating_contexts: sound.separating_contexts,
            sound_identifications_count: sound.sound_identifications_count,
            coarsest_sound_exists: false,
            coarsest_sound_classes: None,
            attribute_realization: attr_fail,
        };
        return runner.finish(Verdict::Refuted, SolverDetail::Occurrence(Box::new(detail)));
    }

    // Step (c): 設定 17.9 の最小補助属性値域サイズ・属性構成（例 17.12・例 17.13）
    let attribute_realization = if !task.initial_readouts().is_empty() {
        match compute_attribute_realization(
            task,
            &sound.context_equivalence_classes,
            &sound.sound_partitions,
        ) {
            Ok(attr) => {
                runner.check_passed(
                    "initial_readouts_attribute_realization_checked",
                    MathClause::AatCh17Thm17Dot11,
                );
                Some(attr)
            }
            Err(silence) => {
                let detail = OccurrenceOutcomeDetail {
                    minimal_functional_classes: cong.classes,
                    collisions: vec![],
                    derivation_verified: cong.derivation_verified,
                    context_closed_17_5: task.context_closed_17_5(),
                    context_equivalence_classes: BTreeMap::new(),
                    separating_contexts: vec![],
                    sound_identifications_count: None,
                    coarsest_sound_exists: false,
                    coarsest_sound_classes: None,
                    attribute_realization: None,
                };
                return runner
                    .undetermined_with_detail(silence, SolverDetail::Occurrence(Box::new(detail)));
            }
        }
    } else {
        None
    };

    let attr_failed = attribute_realization.as_ref().is_some_and(|a| {
        !a.sound_identification_exists || a.reevaluation.as_ref().is_some_and(|r| !r.matched)
    });
    let verdict = if attr_failed {
        Verdict::Refuted
    } else {
        Verdict::Established
    };

    let detail = OccurrenceOutcomeDetail {
        minimal_functional_classes: cong.classes,
        collisions,
        derivation_verified: cong.derivation_verified,
        context_closed_17_5: task.context_closed_17_5(),
        context_equivalence_classes: sound.context_equivalence_classes,
        separating_contexts: sound.separating_contexts,
        sound_identifications_count: sound.sound_identifications_count,
        coarsest_sound_exists: sound.coarsest_sound_classes.is_some(),
        coarsest_sound_classes: sound.coarsest_sound_classes,
        attribute_realization,
    };
    runner.finish(verdict, SolverDetail::Occurrence(Box::new(detail)))
}

struct SoundAnalysisOutcome {
    context_equivalence_classes: BTreeMap<String, Vec<Vec<String>>>,
    separating_contexts: Vec<SeparatingContextDetail>,
    sound_partitions: Vec<BTreeMap<String, Vec<Vec<String>>>>,
    sound_identifications_count: Option<usize>,
    coarsest_sound_classes: Option<BTreeMap<String, Vec<Vec<String>>>>,
    extra_collisions: Vec<OccurrenceCollisionDetail>,
}

fn with_ch17_clauses(base: &Provenance) -> Provenance {
    let mut prov = base.clone();
    for clause in [
        MathClause::AatCh17Thm17Dot2,
        MathClause::AatCh17Def17Dot4,
        MathClause::AatCh17Thm17Dot6,
        MathClause::AatCh17Ex17Dot7,
        MathClause::AatCh17Thm17Dot10,
        MathClause::AatCh17Thm17Dot11,
    ] {
        if !prov.clauses.contains(&clause) {
            prov.clauses.push(clause);
        }
    }
    prov
}

pub(super) fn map_algebra_error_to_silence(
    err: crate::algebra::poly::AlgebraError,
) -> SilenceReason {
    SilenceReason::from_algebra_with(err, |other| SilenceReason::FiniteEnumerationOutOfScope {
        detail: format!("{other:?}"),
    })
}

/// 定義 17.1 の含意（正のグラフ記録 $G_e^+(\bar{a}, y)$ は定義域記録 $D_p^+(\bar{a})$ を伴う）を
/// 補完して最小機能閉包用入力を構築する。
fn build_congruence_input(task: &CheckedOccurrenceTask) -> CongruenceInput {
    let sorts = task
        .sorts()
        .iter()
        .map(|s| CongruenceSort {
            name: s.name.clone(),
            elements: s.elements.clone(),
            is_fixed_value: s.is_fixed_value,
        })
        .collect();

    let mut pred_records = task.pred_records().to_vec();
    let mut existing_pos_dom: BTreeSet<(String, Vec<String>)> = pred_records
        .iter()
        .filter(|r| r.positive && r.kind == PredicateRecordKind::Domain)
        .map(|r| (r.name.clone(), r.args.clone()))
        .collect();

    for rec in task.op_records().iter().filter(|r| r.positive) {
        let key = (rec.op_name.clone(), rec.args.clone());
        if existing_pos_dom.insert(key) {
            pred_records.push(PredicateRecord {
                kind: PredicateRecordKind::Domain,
                name: rec.op_name.clone(),
                arg_sorts: rec.arg_sorts.clone(),
                args: rec.args.clone(),
                positive: true,
            });
        }
    }

    CongruenceInput {
        sorts,
        requests: task.identity_requests().to_vec(),
        op_records: task.op_records().to_vec(),
        predicate_records: pred_records,
        max_steps: crate::solver::runner::resolve_limit(
            task.max_congruence_steps(),
            crate::control::limit_get(|l| l.max_congruence_steps),
        ),
    }
}

type Setting175Inputs = (
    BTreeMap<String, Vec<String>>,
    BTreeSet<String>,
    Vec<BaseReading>,
    Vec<PartialOpTable>,
    Vec<PartialRelTable>,
);

fn build_setting_17_5_inputs(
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

fn analyze_setting_17_5(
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
fn compute_eval_equivalence_classes(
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

fn count_arg_product(arg_sorts: &[String], sort_map: &BTreeMap<String, Vec<String>>) -> usize {
    arg_sorts
        .iter()
        .map(|s| sort_map[s].len())
        .try_fold(1usize, |acc, x| acc.checked_mul(x))
        .unwrap_or(usize::MAX)
}

fn analyze_general_finite(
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

pub(super) fn is_partition_sound(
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

fn format_collision(w: &CollisionWitness) -> OccurrenceCollisionDetail {
    let (kind, detail) = match &w.kind {
        CollisionKind::FixedValueCollision { sort, lhs, rhs } => (
            "fixed_value_collision".to_owned(),
            format!("fixed sort `{sort}` elements `{lhs}` != `{rhs}` became equivalent"),
        ),
        CollisionKind::OutputRecordCollision {
            op_name,
            pos_args,
            pos_out,
            neg_args,
            neg_out,
        } => (
            "output_record_collision".to_owned(),
            format!(
                "positive `{op_name}({}) = {pos_out}` contradicts negative `{op_name}({}) != {neg_out}`",
                pos_args.join(", "),
                neg_args.join(", ")
            ),
        ),
        CollisionKind::DomainRecordCollision {
            op_name,
            pos_args,
            neg_args,
        } => (
            "domain_record_collision".to_owned(),
            format!(
                "positive domain `{op_name}({})` contradicts absent domain `{op_name}({})`",
                pos_args.join(", "),
                neg_args.join(", ")
            ),
        ),
        CollisionKind::RelationRecordCollision {
            rel_name,
            pos_args,
            neg_args,
        } => (
            "relation_record_collision".to_owned(),
            format!(
                "positive relation `{rel_name}({})` contradicts negative `{rel_name}({})`",
                pos_args.join(", "),
                neg_args.join(", ")
            ),
        ),
    };
    let derivation_steps = w.derivation.iter().map(format_derivation_step).collect();
    OccurrenceCollisionDetail {
        kind,
        detail,
        derivation_steps,
    }
}

fn format_derivation_step(step: &DerivationStep) -> String {
    match &step.reason {
        DerivationReason::IdentityRequest { sort, lhs, rhs } => {
            format!("[req] {sort}: {lhs} ~ {rhs}")
        }
        DerivationReason::Reflexivity { sort, elem } => {
            format!("[refl] {sort}: {elem} ~ {elem}")
        }
        DerivationReason::Symmetry { sort, lhs, rhs } => {
            format!("[sym] {sort}: {lhs} ~ {rhs}")
        }
        DerivationReason::Transitivity { sort, a, b, c } => {
            format!("[trans] {sort}: {a} ~ {b} ~ {c}")
        }
        DerivationReason::Functionality {
            op_name,
            args_a,
            args_b,
            out_a,
            out_b,
        } => format!(
            "[func:{op_name}] ({}) ~ ({}) => {out_a} ~ {out_b}",
            args_a.join(", "),
            args_b.join(", ")
        ),
    }
}

fn format_separating_witness(w: &SeparatingWitness) -> SeparatingContextDetail {
    SeparatingContextDetail {
        sort: w.sort.clone(),
        lhs: w.lhs.clone(),
        rhs: w.rhs.clone(),
        context_expr: w.context_expr.clone(),
        lhs_value: w.lhs_value.clone(),
        rhs_value: w.rhs_value.clone(),
        verified: w.verified,
    }
}

type ClassPartitionMap = BTreeMap<String, Vec<Vec<String>>>;
type KappaPartitionList<'a> = Vec<(BTreeMap<String, usize>, &'a ClassPartitionMap)>;

fn build_class_lookup(classes: &ClassPartitionMap) -> BTreeMap<&str, BTreeMap<&str, usize>> {
    let mut out = BTreeMap::new();
    for (sort, cls_list) in classes {
        let mut m = BTreeMap::new();
        for (cid, cls) in cls_list.iter().enumerate() {
            for elem in cls {
                m.insert(elem.as_str(), cid);
            }
        }
        out.insert(sort.as_str(), m);
    }
    out
}

fn fiber_key_for<'a>(task: &'a CheckedOccurrenceTask, sort_name: &str, elem: &str) -> &'a str {
    task.initial_readouts()
        .iter()
        .find(|ro| ro.sort == sort_name)
        .and_then(|ro| ro.values.get(elem))
        .map(String::as_str)
        .unwrap_or("_")
}

/// 評価分離のみ（操作非保存）に対する各 sort の最小補助属性値域サイズ $\kappa_s(\mathcal{S})$ を求める（定理 17.10）。
fn compute_eval_separation_kappa(
    task: &CheckedOccurrenceTask,
    context_classes: &ClassPartitionMap,
) -> BTreeMap<String, usize> {
    let ctx_lookup = build_class_lookup(context_classes);
    let mut eval_kappa = BTreeMap::new();
    for sort in task.sorts() {
        let mut per_fiber: BTreeMap<&str, BTreeSet<usize>> = BTreeMap::new();
        for (idx, elem) in sort.elements.iter().enumerate() {
            let fk = fiber_key_for(task, &sort.name, elem);
            let cid = ctx_lookup
                .get(sort.name.as_str())
                .and_then(|m| m.get(elem.as_str()))
                .copied()
                .unwrap_or(idx);
            per_fiber.entry(fk).or_default().insert(cid);
        }
        eval_kappa.insert(
            sort.name.clone(),
            per_fiber.into_values().map(|s| s.len()).max().unwrap_or(0),
        );
    }
    eval_kappa
}

fn compute_attribute_failure_with_eval_kappa(
    task: &CheckedOccurrenceTask,
    context_classes: &ClassPartitionMap,
    reason: &str,
) -> AttributeRealizationDetail {
    AttributeRealizationDetail {
        eval_separation_kappa: compute_eval_separation_kappa(task, context_classes),
        sound_identification_exists: false,
        minimal_sound_kappa_tuples: vec![],
        selected_attribute_assignment: BTreeMap::new(),
        failure_reason: Some(reason.to_owned()),
        reevaluation: None,
    }
}

/// 命題 17.11: 全健全同定のうち $\theta_s \subseteq \ker p_s$ を満たすものから各 sort のファイバ別最大クラス数
/// $\kappa_s(\theta)$ を計算し、パレート極小な組とその属性実現 $\alpha_s$ を構成・再評価検算する。
fn compute_attribute_realization(
    task: &CheckedOccurrenceTask,
    context_classes: &ClassPartitionMap,
    sound_partitions: &[ClassPartitionMap],
) -> Result<AttributeRealizationDetail, SilenceReason> {
    let eval_separation_kappa = compute_eval_separation_kappa(task, context_classes);
    let mut kappa_with_part: KappaPartitionList<'_> = Vec::new();
    let mut rejected_ker_p_pairs = Vec::new();

    for part in sound_partitions {
        let mut ker_p_ok = true;
        for ro in task.initial_readouts() {
            if let Some(cls_list) = part.get(&ro.sort) {
                for cls in cls_list {
                    if let Some(first) = cls.first() {
                        let v0 = ro.values.get(first).map(String::as_str);
                        if let Some(other) = cls
                            .iter()
                            .skip(1)
                            .find(|e| ro.values.get(e.as_str()).map(String::as_str) != v0)
                        {
                            rejected_ker_p_pairs.push(format!(
                                "{}: {} ~ {} yet p({})={:?} != p({})={:?}",
                                ro.sort,
                                first,
                                other,
                                first,
                                v0,
                                other,
                                ro.values.get(other.as_str()).map(String::as_str)
                            ));
                            ker_p_ok = false;
                            break;
                        }
                    }
                }
            }
            if !ker_p_ok {
                break;
            }
        }
        if !ker_p_ok {
            continue;
        }

        let lookup = build_class_lookup(part);
        let mut tuple = BTreeMap::new();
        for sort in task.sorts() {
            let mut per_fiber: BTreeMap<&str, BTreeSet<usize>> = BTreeMap::new();
            for elem in &sort.elements {
                let fk = fiber_key_for(task, &sort.name, elem);
                let cid = lookup[sort.name.as_str()][elem.as_str()];
                per_fiber.entry(fk).or_default().insert(cid);
            }
            tuple.insert(
                sort.name.clone(),
                per_fiber.into_values().map(|s| s.len()).max().unwrap_or(0),
            );
        }
        kappa_with_part.push((tuple, part));
    }

    let mut minimal_pairs: KappaPartitionList<'_> = Vec::new();
    for &(ref kt, part) in &kappa_with_part {
        let dominated = kappa_with_part.iter().any(|(other, _)| {
            other != kt
                && kt.keys().all(|k| other[k] <= kt[k])
                && kt.keys().any(|k| other[k] < kt[k])
        });
        if !dominated && !minimal_pairs.iter().any(|(m, _)| m == kt) {
            minimal_pairs.push((kt.clone(), part));
        }
    }
    minimal_pairs.sort_by_key(|(kt, _)| kt.values().sum::<usize>());

    let minimal_sound_kappa_tuples: Vec<BTreeMap<String, usize>> =
        minimal_pairs.iter().map(|(kt, _)| kt.clone()).collect();

    let Some((_, best_part)) = minimal_pairs.first() else {
        let reason = if rejected_ker_p_pairs.is_empty() {
            "no sound identification preserving initial readouts (theta <= ker p) exists".to_owned()
        } else {
            format!(
                "no sound identification satisfies theta_s <= ker(p_s): {}",
                rejected_ker_p_pairs.join("; ")
            )
        };
        return Ok(compute_attribute_failure_with_eval_kappa(
            task,
            context_classes,
            &reason,
        ));
    };

    let best_lookup = build_class_lookup(best_part);
    let mut selected_attribute_assignment: BTreeMap<String, BTreeMap<String, usize>> =
        BTreeMap::new();
    let mut recovered_classes: BTreeMap<String, Vec<Vec<String>>> = BTreeMap::new();

    for sort in task.sorts() {
        let mut fiber_cids: BTreeMap<&str, BTreeMap<usize, usize>> = BTreeMap::new();
        let mut assign = BTreeMap::new();
        let mut by_pair: BTreeMap<(&str, usize), Vec<String>> = BTreeMap::new();
        for elem in &sort.elements {
            let fk = fiber_key_for(task, &sort.name, elem);
            let cid = best_lookup[sort.name.as_str()][elem.as_str()];
            let map = fiber_cids.entry(fk).or_default();
            let next_id = map.len();
            let aux_val = *map.entry(cid).or_insert(next_id);
            assign.insert(elem.clone(), aux_val);
            by_pair.entry((fk, aux_val)).or_default().push(elem.clone());
        }
        selected_attribute_assignment.insert(sort.name.clone(), assign);
        let mut cls: Vec<Vec<String>> = by_pair
            .into_values()
            .map(|mut g| {
                g.sort();
                g
            })
            .collect();
        cls.sort();
        recovered_classes.insert(sort.name.clone(), cls);
    }

    let mut expected_norm = (*best_part).clone();
    for cls in expected_norm.values_mut() {
        for g in cls.iter_mut() {
            g.sort();
        }
        cls.sort();
    }
    let rec_lookup = build_class_lookup(&recovered_classes);
    let all_readings: Vec<OccurrenceReadingSpec> = task
        .base_readings()
        .iter()
        .chain(task.explicit_contexts())
        .cloned()
        .collect();
    let matches_part = recovered_classes == expected_norm;
    let sound_ok = is_partition_sound(task, &all_readings, &rec_lookup)?;
    let reeval = ReevalCheck {
        checked: true,
        matched: matches_part && sound_ok,
        detail: if matches_part && sound_ok {
            "recovered equivalence from (p_s, alpha_s) matches sound quotient and preserves all requests/ops/readings"
                .to_owned()
        } else {
            format!("attribute recovery mismatch (part_eq={matches_part}, sound={sound_ok})")
        },
    };

    Ok(AttributeRealizationDetail {
        eval_separation_kappa,
        sound_identification_exists: true,
        minimal_sound_kappa_tuples,
        selected_attribute_assignment,
        failure_reason: None,
        reevaluation: Some(reeval),
    })
}
