//! AAT 第20章後半（§20.9–20.11）許容変更下の局所可視性・共有照合忠実性・最小公開補完
//! （`shigure_visibility`）計算核統合入口。

use super::visibility_affine::solve_affine;
use super::visibility_table::solve_finite_table;
use crate::ir::change::PointDomain;
use crate::ir::provenance::{MathClause, Provenance};
use crate::ir::result::{ApplicabilityCheck, ShigureOutcome, SilenceReason, Verdict};
use crate::ir::result_ch20::VisibilityOutcomeDetail;
use crate::ir::term::CoeffDomain;
use crate::ir::visibility::CheckedVisibilityTask;

/// `shigure_visibility` の計算核入口（AAT 第20章 §20.9–20.11）。
pub fn solve_visibility_task(task: &CheckedVisibilityTask) -> ShigureOutcome {
    let domain = task.coeff_domain().clone();
    let point_domain = match &domain {
        CoeffDomain::Z => PointDomain::IntegerPoints,
        CoeffDomain::Q => PointDomain::RationalPoints,
        CoeffDomain::Fp(p) => PointDomain::FiniteFieldPoints(p.clone()),
    };
    let spec = task.spec();
    let mut clauses = Vec::new();
    let mut checks = Vec::new();

    if !spec.unobserved_slots.is_empty() {
        checks.push(ApplicabilityCheck::failed(
            "unobserved_slots_absent",
            MathClause::G140P0Dot1,
            format!("missing slots: {}", spec.unobserved_slots.join(", ")),
        ));
        return build_outcome(
            Verdict::Undetermined(SilenceReason::UnobservedDependency {
                slots: spec.unobserved_slots.clone(),
            }),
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

    if spec.nonlinear_out_of_scope {
        clauses.push(MathClause::AatCh20Set20Dot18);
        checks.push(ApplicabilityCheck::failed(
            "affine_or_finite_visibility_scope",
            MathClause::AatCh20Set20Dot18,
            "nonlinear_out_of_scope",
        ));
        return build_outcome(
            Verdict::Undetermined(SilenceReason::NonLinearRationalOrIntegerExistence {
                point_domain: point_domain.clone(),
                detail: "Chapter 20 visibility completion handles finite tables and affine families; nonlinear infinite domain is outside decidable scope"
                    .to_owned(),
            }),
            domain,
            point_domain,
            checks,
            Provenance::new(task.provenance().origins.clone(), clauses),
            None,
        );
    }
    checks.push(ApplicabilityCheck::passed(
        "affine_or_finite_visibility_scope",
        MathClause::AatCh20Set20Dot18,
    ));

    let res = if let Some(ft) = &spec.finite_table {
        solve_finite_table(ft, &mut clauses, &mut checks)
    } else if let Some(af) = &spec.affine {
        solve_affine(af, &domain, &mut clauses, &mut checks)
    } else {
        unreachable!("CheckedVisibilityTask guarantees exactly one of finite_table or affine")
    };

    match res {
        Ok((detail, established)) => {
            let verdict = if established && detail.completion_exists && detail.reevaluation.matched
            {
                Verdict::Established
            } else {
                Verdict::Refuted
            };
            build_outcome(
                verdict,
                domain,
                point_domain,
                checks,
                Provenance::new(task.provenance().origins.clone(), clauses),
                Some(detail),
            )
        }
        Err(reason) => build_outcome(
            Verdict::Undetermined(reason),
            domain,
            point_domain,
            checks,
            Provenance::new(task.provenance().origins.clone(), clauses),
            None,
        ),
    }
}

fn build_outcome(
    verdict: Verdict,
    coeff_domain: CoeffDomain,
    point_domain: PointDomain,
    applicability: Vec<ApplicabilityCheck>,
    provenance: Provenance,
    visibility: Option<VisibilityOutcomeDetail>,
) -> ShigureOutcome {
    let mut outcome = ShigureOutcome::empty_fields(
        verdict,
        coeff_domain,
        point_domain,
        applicability,
        provenance,
    );
    outcome.visibility = visibility;
    outcome
}
