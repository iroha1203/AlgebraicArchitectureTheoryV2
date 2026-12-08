//! AAT 付録 E（§E.1–E.5）段階移行最適経路計画（`shigure_migration_plan`）統合入口。

use crate::ir::change::PointDomain;
use crate::ir::migration_plan::CheckedMigrationPlanTask;
use crate::ir::provenance::{MathClause, Provenance};
use crate::ir::result::migration::MigrationPlanOutcomeDetail;
use crate::ir::result::{
    ApplicabilityCheck, EmptyWitness, SilenceReason, SolverDetail, SolverOutcome, Verdict,
};
use crate::ir::term::CoeffDomain;
use crate::solver::migration_bridges::solve_named_bridges;
use crate::solver::migration_state_graph::solve_state_graph;
use crate::solver::migration_tree_groupoid::solve_tree_groupoid;

/// `shigure_migration_plan` の計算核入口（AAT 付録 E §E.1–E.5）。
pub fn solve_migration_plan_task(task: &CheckedMigrationPlanTask) -> SolverOutcome {
    let domain = task.coeff_domain().clone();
    let point_domain = match &domain {
        CoeffDomain::Z => PointDomain::IntegerPoints,
        CoeffDomain::Q => PointDomain::RationalPoints,
        CoeffDomain::Fp(p) => PointDomain::FiniteFieldPoints(p.clone()),
    };
    let spec = task.spec();
    let mut clauses = Vec::new();
    let mut checks = Vec::new();

    let missing = task.all_unobserved_slots();
    if !missing.is_empty() {
        checks.push(ApplicabilityCheck::failed(
            "unobserved_slots_absent",
            MathClause::G140P0Dot1,
            format!("missing slots: {}", missing.join(", ")),
        ));
        return build_outcome(
            Verdict::Undetermined(SilenceReason::UnobservedDependency { slots: missing }),
            None,
            domain,
            point_domain,
            checks,
            Provenance::new(task.provenance().origins.clone(), clauses),
            None,
        );
    }
    checks.push(ApplicabilityCheck::passed(
        "unobserved_slots_absent",
        MathClause::G140P0Dot1,
    ));

    if spec.unbounded_paths {
        clauses.push(MathClause::AatAppEProbEDot1);
        checks.push(ApplicabilityCheck::failed(
            "bounded_finite_migration_scope",
            MathClause::AatAppEProbEDot1,
            "unbounded_paths",
        ));
        return build_outcome(
            Verdict::Undetermined(SilenceReason::UnboundedSearchOutOfScope {
                detail: "Problem E.1: length-unbounded local path reconstruction is outside decidable scope"
                    .to_owned(),
            }),
            None,
            domain,
            point_domain,
            checks,
            Provenance::new(task.provenance().origins.clone(), clauses),
            None,
        );
    }
    if spec.infinite_candidates {
        clauses.push(MathClause::AatAppEProbEDot1);
        checks.push(ApplicabilityCheck::failed(
            "finite_candidate_family_scope",
            MathClause::AatAppEProbEDot1,
            "infinite_candidates",
        ));
        return build_outcome(
            Verdict::Undetermined(SilenceReason::FiniteEnumerationOutOfScope {
                detail: "Problem E.1: infinite candidate paths (e.g. infimum without attainment) cannot be finitely enumerated"
                    .to_owned(),
            }),
            None,
            domain,
            point_domain,
            checks,
            Provenance::new(task.provenance().origins.clone(), clauses),
            None,
        );
    }

    let mut refuted = false;
    let mut reeval_failed: Option<String> = None;
    let mut empty_witness_detail: Option<String> = None;

    let named_bridges = if let Some(nb) = task.named_bridges() {
        clauses.push(MathClause::AatAppESetEDot3);
        clauses.push(MathClause::AatAppEThmEDot4);
        clauses.push(MathClause::AatAppEPropEDot7);
        match solve_named_bridges(nb, &mut checks) {
            Ok((res, block_refuted, ew_note)) => {
                if !res.reeval_verified && reeval_failed.is_none() {
                    reeval_failed = Some(
                        ew_note
                            .clone()
                            .unwrap_or_else(|| "named bridges independent reevaluation failed".to_owned()),
                    );
                }
                if block_refuted {
                    refuted = true;
                    if let Some(msg) = ew_note {
                        empty_witness_detail = Some(msg);
                    }
                }
                Some(res)
            }
            Err(reason) => {
                return build_outcome(
                    Verdict::Undetermined(reason),
                    None,
                    domain,
                    point_domain,
                    checks,
                    Provenance::new(task.provenance().origins.clone(), clauses),
                    None,
                );
            }
        }
    } else {
        None
    };

    let state_graph = if let Some(sg) = task.state_graph() {
        clauses.push(MathClause::AatAppEThmEDot5);
        match solve_state_graph(sg, &mut checks) {
            Ok((res, block_refuted, ew_note)) => {
                if !res.reeval_verified && reeval_failed.is_none() {
                    reeval_failed = Some(
                        ew_note
                            .clone()
                            .unwrap_or_else(|| "state graph independent reevaluation failed".to_owned()),
                    );
                }
                if block_refuted {
                    refuted = true;
                    if let Some(msg) = ew_note {
                        empty_witness_detail = Some(msg);
                    }
                }
                Some(res)
            }
            Err(reason) => {
                return build_outcome(
                    Verdict::Undetermined(reason),
                    None,
                    domain,
                    point_domain,
                    checks,
                    Provenance::new(task.provenance().origins.clone(), clauses),
                    None,
                );
            }
        }
    } else {
        None
    };

    let tree_groupoid = if let Some(tg) = task.tree_groupoid() {
        clauses.push(MathClause::AatAppEThmEDot6);
        match solve_tree_groupoid(tg, &mut checks) {
            Ok((res, block_refuted, ew_note)) => {
                if !res.reeval_verified && reeval_failed.is_none() {
                    reeval_failed = Some(
                        ew_note
                            .clone()
                            .unwrap_or_else(|| "tree groupoid independent reevaluation failed".to_owned()),
                    );
                }
                if block_refuted {
                    refuted = true;
                    if let Some(msg) = ew_note {
                        empty_witness_detail = Some(msg);
                    }
                }
                Some(res)
            }
            Err(reason) => {
                return build_outcome(
                    Verdict::Undetermined(reason),
                    None,
                    domain,
                    point_domain,
                    checks,
                    Provenance::new(task.provenance().origins.clone(), clauses),
                    None,
                );
            }
        }
    } else {
        None
    };

    if let Some(detail) = reeval_failed {
        return build_outcome(
            Verdict::Undetermined(SilenceReason::ApplicabilityConditionNotMet {
                condition: "migration_plan_reevaluation".to_owned(),
                detail,
            }),
            None,
            domain,
            point_domain,
            checks,
            Provenance::new(task.provenance().origins.clone(), clauses),
            Some(MigrationPlanOutcomeDetail {
                task_name: task.name().to_owned(),
                named_bridges,
                state_graph,
                tree_groupoid,
            }),
        );
    }

    let verdict = if refuted {
        Verdict::Refuted
    } else {
        Verdict::Established
    };
    let empty_witness = empty_witness_detail.map(|detail| EmptyWitness {
        generators: vec![detail],
        cofactors: vec!["1".to_owned()],
        verified: true,
    });

    build_outcome(
        verdict,
        empty_witness,
        domain,
        point_domain,
        checks,
        Provenance::new(task.provenance().origins.clone(), clauses),
        Some(MigrationPlanOutcomeDetail {
            task_name: task.name().to_owned(),
            named_bridges,
            state_graph,
            tree_groupoid,
        }),
    )
}

fn build_outcome(
    verdict: Verdict,
    empty_witness: Option<EmptyWitness>,
    coeff_domain: CoeffDomain,
    point_domain: PointDomain,
    applicability: Vec<ApplicabilityCheck>,
    provenance: Provenance,
    migration_plan: Option<MigrationPlanOutcomeDetail>,
) -> SolverOutcome {
    SolverOutcome {
        verdict,
        coeff_domain,
        point_domain,
        applicability,
        provenance,
        residual_ideal: vec![],
        empty_witness,
        restored: None,
        interaction: None,
        detail: migration_plan.map_or(SolverDetail::None, |d| {
            SolverDetail::MigrationPlan(Box::new(d))
        }),
    }
}
