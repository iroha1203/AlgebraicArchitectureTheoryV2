//! AAT 第17章（出現同定・使用文脈同値・補助属性の最小値域）の計算核
//! （`shigure_occurrence`）。

mod format_and_attr;
mod setting_17_5;
mod soundness;

use crate::algebra::congruence::{
    CongruenceInput, CongruenceSort, PredicateRecord, PredicateRecordKind,
    compute_congruence_closure,
};
use crate::algebra::partition::{RefinementInput, refine_partition};
use crate::ir::change::PointDomain;
use crate::ir::occurrence::CheckedOccurrenceTask;
use crate::ir::provenance::{MathClause, Provenance};
use crate::ir::result::occurrence_partial::{
    OccurrenceCollisionDetail, OccurrenceOutcomeDetail, SeparatingContextDetail,
};
use crate::ir::result::{SilenceReason, SolverDetail, SolverOutcome, Verdict};
use crate::ir::term::CoeffDomain;
use format_and_attr::{
    compute_attribute_failure_with_eval_kappa, compute_attribute_realization, format_collision,
};
use setting_17_5::{
    analyze_setting_17_5, build_setting_17_5_inputs, compute_eval_equivalence_classes,
};
use soundness::analyze_general_finite;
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
