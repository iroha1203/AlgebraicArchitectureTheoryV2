//! AAT 第24章（§24.1–24.6）全域多項式操作の最大安全状態スキーム・安定語長計算核入口。

use super::safe_scheme_control::solve_safe_scheme_control;
use super::safe_scheme_field::{solve_safe_scheme_fp, solve_safe_scheme_q};
use super::safe_scheme_z::solve_safe_scheme_z;
use crate::algebra::poly_expr::AlgebraError;
use crate::ir::change::PointDomain;
use crate::ir::provenance::{MathClause, Provenance};
use crate::ir::result::{ApplicabilityCheck, SilenceReason, SolverDetail, SolverOutcome, Verdict};
use crate::ir::result::safe_scheme::SafeSchemeOutcomeDetail;
use crate::ir::safe_scheme::CheckedSafeSchemeTask;
use crate::ir::term::CoeffDomain;

pub(super) fn map_algebra_err(err: AlgebraError) -> SilenceReason {
    SilenceReason::from_algebra_with(err, |other| SilenceReason::FiniteEnumerationOutOfScope {
        detail: other.to_string(),
    })
}

/// 第24章 §24.1–24.6: 全域多項式操作の最大安全状態スキーム計算入口。
pub fn solve_safe_scheme_task(task: &CheckedSafeSchemeTask) -> SolverOutcome {
    let domain = task.coeff_domain().clone();
    let point_domain = match &domain {
        CoeffDomain::Z => PointDomain::IntegerPoints,
        CoeffDomain::Q => PointDomain::RationalPoints,
        CoeffDomain::Fp(p) => PointDomain::FiniteFieldPoints(p.clone()),
    };
    let spec = task.spec();
    let mut clauses = vec![
        MathClause::AatCh24Set24Dot1,
        MathClause::AatCh24Lem24Dot2,
        MathClause::AatCh24Thm24Dot3,
        MathClause::AatCh24Thm24Dot4,
    ];
    let mut checks = Vec::new();
    let origins = task.provenance().origins.clone();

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
            Provenance::new(origins, clauses),
            Vec::new(),
            None,
        );
    }
    checks.push(ApplicabilityCheck::passed(
        "unobserved_slots_absent",
        MathClause::G140P0Dot1,
    ));

    // 命題 24.7 / 問題 24.8: 有限制御位置付き区分多項式系か、あるいは無ガード全域多項式系かを分岐する。
    let res = if !spec.control_locations.is_empty() {
        clauses.push(MathClause::AatCh24Prob24Dot8);
        checks.push(ApplicabilityCheck::passed(
            "finite_control_piecewise_polynomial_operations",
            MathClause::AatCh24Prob24Dot8,
        ));
        solve_safe_scheme_control(spec, &mut clauses, &mut checks)
    } else {
        let guarded_ops: Vec<&str> = spec
            .operations
            .iter()
            .filter(|op| op.guard.is_some())
            .map(|op| op.name.as_str())
            .collect();
        if !guarded_ops.is_empty() {
            clauses.push(MathClause::AatCh24Prop24Dot7);
            let detail = format!(
                "guarded operations [{}] preclude uniform algebraic word-length bound",
                guarded_ops.join(", ")
            );
            checks.push(ApplicabilityCheck::failed(
                "unguarded_global_polynomial_operations",
                MathClause::AatCh24Prop24Dot7,
                &detail,
            ));
            return build_outcome(
                Verdict::Undetermined(SilenceReason::ApplicabilityConditionNotMet {
                    condition: "unguarded_global_polynomial_operations".to_owned(),
                    detail,
                }),
                domain,
                point_domain,
                checks,
                Provenance::new(origins, clauses),
                Vec::new(),
                None,
            );
        }
        checks.push(ApplicabilityCheck::passed(
            "unguarded_global_polynomial_operations",
            MathClause::AatCh24Set24Dot1,
        ));

        match &domain {
            CoeffDomain::Q => solve_safe_scheme_q(spec, &mut clauses, &mut checks),
            CoeffDomain::Fp(p) => solve_safe_scheme_fp(spec, p, &mut clauses, &mut checks),
            CoeffDomain::Z => solve_safe_scheme_z(spec, &mut clauses, &mut checks),
        }
    };

    match res {
        Ok(detail) => {
            if !detail.dual_state_results.is_empty() || detail.non_reduced_preserved {
                clauses.push(MathClause::AatCh24Ex24Dot6);
            }
            if detail.stabilizing_word_length == 1
                && spec.vars.len() == 1
                && spec.operations.len() == 1
            {
                clauses.push(MathClause::AatCh24Ex24Dot5);
            }
            let all_states_safe = detail
                .initial_state_results
                .iter()
                .all(|r| r.safe_for_all_words)
                && detail
                    .dual_state_results
                    .iter()
                    .all(|r| r.safe_for_all_words);
            let all_verified = detail.reevaluation.matched
                && detail.closure_identities.iter().all(|c| c.verified)
                && detail.initial_state_results.iter().all(|r| r.verified)
                && detail.dual_state_results.iter().all(|r| r.verified)
                && detail.empty_witness.as_ref().is_none_or(|w| w.verified);

            let verdict = if !all_verified {
                Verdict::Undetermined(SilenceReason::FiniteEnumerationOutOfScope {
                    detail: "safe_scheme internal reevaluation check failed".to_owned(),
                })
            } else if all_states_safe {
                Verdict::Established
            } else {
                Verdict::Refuted
            };
            let residual_ideal = detail.groebner_basis.clone();
            build_outcome(
                verdict,
                domain,
                point_domain,
                checks,
                Provenance::new(origins, clauses),
                residual_ideal,
                Some(detail),
            )
        }
        Err(reason) => build_outcome(
            Verdict::Undetermined(reason),
            domain,
            point_domain,
            checks,
            Provenance::new(origins, clauses),
            Vec::new(),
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
    residual_ideal: Vec<String>,
    safe_scheme: Option<SafeSchemeOutcomeDetail>,
) -> SolverOutcome {
    let mut outcome = SolverOutcome::empty_fields(
        verdict,
        coeff_domain,
        point_domain,
        applicability,
        provenance,
    );
    outcome.residual_ideal = residual_ideal;
    outcome.detail = safe_scheme.map_or(SolverDetail::None, |d| {
        SolverDetail::SafeScheme(Box::new(d))
    });
    outcome
}
