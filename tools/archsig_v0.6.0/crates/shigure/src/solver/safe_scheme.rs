//! AAT 第24章（§24.1–24.6）全域多項式操作の最大安全状態スキーム・安定語長計算核入口。

use super::safe_scheme_control::solve_safe_scheme_control;
use super::safe_scheme_field::{solve_safe_scheme_fp, solve_safe_scheme_q};
use super::safe_scheme_z::solve_safe_scheme_z;
use crate::algebra::poly_expr::AlgebraError;
use crate::ir::provenance::MathClause;
use crate::ir::result::{SilenceReason, SolverDetail, SolverOutcome, Verdict};
use crate::ir::safe_scheme::CheckedSafeSchemeTask;
use crate::ir::term::CoeffDomain;
use crate::solver::runner::TaskRunner;

pub(super) fn map_algebra_err(err: AlgebraError) -> SilenceReason {
    SilenceReason::from_algebra_with(err, |other| SilenceReason::FiniteEnumerationOutOfScope {
        detail: other.to_string(),
    })
}

/// 第24章 §24.1–24.6: 全域多項式操作の最大安全状態スキーム計算入口。
pub fn solve_safe_scheme_task(task: &CheckedSafeSchemeTask) -> SolverOutcome {
    let domain = task.coeff_domain().clone();
    let spec = task.spec();
    let mut runner =
        TaskRunner::with_empty_clauses("safe_scheme", domain.clone(), task.provenance());
    runner.add_clauses([
        MathClause::AatCh24Set24Dot1,
        MathClause::AatCh24Lem24Dot2,
        MathClause::AatCh24Thm24Dot3,
        MathClause::AatCh24Thm24Dot4,
    ]);
    if let Err(reason) = runner.check_cancelled() {
        return runner.undetermined(reason);
    }

    if let Err(reason) = runner.require_observed(&spec.unobserved_slots, MathClause::G140P0Dot1) {
        return runner.undetermined(reason);
    }

    // 命題 24.7 / 問題 24.8: 有限制御位置付き区分多項式系か、あるいは無ガード全域多項式系かを分岐する。
    let res = if !spec.control_locations.is_empty() {
        runner.pass(
            "finite_control_piecewise_polynomial_operations",
            MathClause::AatCh24Prob24Dot8,
        );
        let (checks, clauses) = runner.checks_clauses_mut();
        solve_safe_scheme_control(spec, clauses, checks)
    } else {
        let guarded_ops: Vec<&str> = spec
            .operations
            .iter()
            .filter(|op| op.guard.is_some())
            .map(|op| op.name.as_str())
            .collect();
        if !guarded_ops.is_empty() {
            let detail = format!(
                "guarded operations [{}] preclude uniform algebraic word-length bound",
                guarded_ops.join(", ")
            );
            runner.fail(
                "unguarded_global_polynomial_operations",
                MathClause::AatCh24Prop24Dot7,
                &detail,
            );
            return runner.undetermined(SilenceReason::GuardedOperationRequiresModelCheck {
                guarded_operations: guarded_ops.iter().map(|s| (*s).to_owned()).collect(),
                detail,
            });
        }
        runner.check_passed(
            "unguarded_global_polynomial_operations",
            MathClause::AatCh24Set24Dot1,
        );

        let (checks, clauses) = runner.checks_clauses_mut();
        match &domain {
            CoeffDomain::Q => solve_safe_scheme_q(spec, clauses, checks),
            CoeffDomain::Fp(p) => solve_safe_scheme_fp(spec, p, clauses, checks),
            CoeffDomain::Z => solve_safe_scheme_z(spec, clauses, checks),
        }
    };

    match res {
        Ok(detail) => {
            if !detail.dual_state_results.is_empty() || detail.non_reduced_preserved {
                runner.add_clause(MathClause::AatCh24Ex24Dot6);
            }
            if detail.stabilizing_word_length == 1
                && spec.vars.len() == 1
                && spec.operations.len() == 1
            {
                runner.add_clause(MathClause::AatCh24Ex24Dot5);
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
            runner.finish_with(verdict, SolverDetail::SafeScheme(Box::new(detail)), |out| {
                out.residual_ideal = residual_ideal;
            })
        }
        Err(reason) => runner.undetermined(reason),
    }
}
