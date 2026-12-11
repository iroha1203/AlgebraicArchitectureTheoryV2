//! AAT 付録 E（§E.1–E.5）段階移行最適経路計画（`shigure_migration_plan`）統合入口。

use crate::ir::migration_plan::CheckedMigrationPlanTask;
use crate::ir::provenance::MathClause;
use crate::ir::result::migration::MigrationPlanOutcomeDetail;
use crate::ir::result::{EmptyWitness, SilenceReason, SolverDetail, SolverOutcome, Verdict};
use crate::solver::migration_bridges::solve_named_bridges;
use crate::solver::migration_state_graph::solve_state_graph;
use crate::solver::migration_tree_groupoid::solve_tree_groupoid;
use crate::solver::runner::TaskRunner;

/// `shigure_migration_plan` の計算核入口（AAT 付録 E §E.1–E.5）。
pub fn solve_migration_plan_task(task: &CheckedMigrationPlanTask) -> SolverOutcome {
    let domain = task.coeff_domain().clone();
    let spec = task.spec();
    let mut runner = TaskRunner::with_empty_clauses("migration_plan", domain, task.provenance());
    if let Err(reason) = runner.check_cancelled() {
        return runner.undetermined(reason);
    }

    if let Err(reason) =
        runner.require_observed(&task.all_unobserved_slots(), MathClause::G140P0Dot1)
    {
        return runner.undetermined(reason);
    }

    if spec.unbounded_paths {
        runner.fail(
            "bounded_finite_migration_scope",
            MathClause::AatAppEProbEDot1,
            "unbounded_paths",
        );
        return runner.undetermined(SilenceReason::UnboundedSearchOutOfScope {
            detail:
                "Problem E.1: length-unbounded local path reconstruction is outside decidable scope"
                    .to_owned(),
        });
    }
    if spec.infinite_candidates {
        runner.fail(
            "finite_candidate_family_scope",
            MathClause::AatAppEProbEDot1,
            "infinite_candidates",
        );
        return runner.undetermined(SilenceReason::FiniteEnumerationOutOfScope {
            detail: "Problem E.1: infinite candidate paths (e.g. infimum without attainment) cannot be finitely enumerated"
                .to_owned(),
        });
    }

    let mut refuted = false;
    let mut reeval_failed: Option<String> = None;
    let mut empty_witness_detail: Option<String> = None;

    let named_bridges = if let Some(nb) = task.named_bridges() {
        runner.add_clauses([
            MathClause::AatAppESetEDot3,
            MathClause::AatAppEThmEDot4,
            MathClause::AatAppEPropEDot7,
        ]);
        match solve_named_bridges(nb, runner.checks_mut()) {
            Ok((res, block_refuted, ew_note)) => {
                if !res.reeval_verified && reeval_failed.is_none() {
                    reeval_failed = Some(ew_note.clone().unwrap_or_else(|| {
                        "named bridges independent reevaluation failed".to_owned()
                    }));
                }
                if block_refuted {
                    refuted = true;
                    if let Some(msg) = ew_note {
                        empty_witness_detail = Some(msg);
                    }
                }
                Some(res)
            }
            Err(reason) => return runner.undetermined(reason),
        }
    } else {
        None
    };

    let state_graph = if let Some(sg) = task.state_graph() {
        runner.add_clause(MathClause::AatAppEThmEDot5);
        match solve_state_graph(sg, runner.checks_mut()) {
            Ok((res, block_refuted, ew_note)) => {
                if !res.reeval_verified && reeval_failed.is_none() {
                    reeval_failed = Some(ew_note.clone().unwrap_or_else(|| {
                        "state graph independent reevaluation failed".to_owned()
                    }));
                }
                if block_refuted {
                    refuted = true;
                    if let Some(msg) = ew_note {
                        empty_witness_detail = Some(msg);
                    }
                }
                Some(res)
            }
            Err(reason) => return runner.undetermined(reason),
        }
    } else {
        None
    };

    let tree_groupoid = if let Some(tg) = task.tree_groupoid() {
        runner.add_clause(MathClause::AatAppEThmEDot6);
        match solve_tree_groupoid(tg, runner.checks_mut()) {
            Ok((res, block_refuted, ew_note)) => {
                if !res.reeval_verified && reeval_failed.is_none() {
                    reeval_failed = Some(ew_note.clone().unwrap_or_else(|| {
                        "tree groupoid independent reevaluation failed".to_owned()
                    }));
                }
                if block_refuted {
                    refuted = true;
                    if let Some(msg) = ew_note {
                        empty_witness_detail = Some(msg);
                    }
                }
                Some(res)
            }
            Err(reason) => return runner.undetermined(reason),
        }
    } else {
        None
    };

    let detail = MigrationPlanOutcomeDetail {
        task_name: task.name().to_owned(),
        named_bridges,
        state_graph,
        tree_groupoid,
    };

    if let Some(err_detail) = reeval_failed {
        return runner.undetermined_with_detail(
            SilenceReason::ApplicabilityConditionNotMet {
                condition: "migration_plan_reevaluation".to_owned(),
                detail: err_detail,
            },
            SolverDetail::MigrationPlan(Box::new(detail)),
        );
    }

    let verdict = if refuted {
        Verdict::Refuted
    } else {
        Verdict::Established
    };
    let empty_witness = empty_witness_detail.map(|detail_msg| EmptyWitness {
        generators: vec![detail_msg],
        cofactors: vec!["1".to_owned()],
        verified: true,
    });

    runner.finish_with(
        verdict,
        SolverDetail::MigrationPlan(Box::new(detail)),
        |out| {
            out.empty_witness = empty_witness;
        },
    )
}
