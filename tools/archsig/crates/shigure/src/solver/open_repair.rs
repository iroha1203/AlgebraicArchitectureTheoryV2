//! AAT 第11章 §11.12（閉部分観測からの不能証拠と境界固定の内部置換）計算核入口と体演算ヘルパ。

use super::open_repair_impossibility::solve_closed_impossibility;
use super::open_repair_replace::solve_internal_replace;
use crate::algebra::artin::{RrefResult, rref_field};
use crate::algebra::poly_expr::AlgebraError;
use crate::algebra::scalar::{FpElem, Rat};
use crate::algebra::syzygy::FieldCoeff;
use crate::ir::open_repair::CheckedOpenRepairTask;
use crate::ir::provenance::MathClause;
use crate::ir::result::open_repair::OpenRepairOutcomeDetail;
use crate::ir::result::{SilenceReason, SolverDetail, SolverOutcome, Verdict};
use crate::ir::term::{CoeffDomain, ScalarLit};

pub(super) fn map_algebra_err(err: AlgebraError) -> SilenceReason {
    SilenceReason::from_algebra_with(err, |other| SilenceReason::FiniteEnumerationOutOfScope {
        detail: other.to_string(),
    })
}

pub(super) fn convert_lit<C: FieldCoeff>(
    lit: &ScalarLit,
    domain: &CoeffDomain,
) -> Result<C, SilenceReason> {
    if matches!(domain, CoeffDomain::Z) {
        return Err(SilenceReason::UnsupportedCoeffRing {
            domain: CoeffDomain::Z,
            detail: "open_repair requires field coefficients (Q or Fp(p))".to_owned(),
        });
    }
    C::from_scalar_lit_in_domain(lit, domain).map_err(|err| match err {
        AlgebraError::DomainMismatch { .. } => SilenceReason::UnsupportedCoeffRing {
            domain: domain.clone(),
            detail: format!("incompatible scalar literal in {domain:?} open_repair task"),
        },
        other => map_algebra_err(other),
    })
}

pub(super) fn nonzero_rref_rows<C: FieldCoeff>(
    matrix: &[Vec<C>],
    num_cols: usize,
    zero: &C,
) -> Result<RrefResult<C>, SilenceReason> {
    let rref = rref_field(matrix, num_cols, zero).map_err(map_algebra_err)?;
    let rows: Vec<Vec<C>> = rref
        .matrix
        .into_iter()
        .filter(|r| r.iter().any(|x| !x.coeff_is_zero()))
        .collect();
    Ok(RrefResult {
        rank: rref.rank,
        pivot_cols: rref.pivot_cols,
        matrix: rows,
    })
}

pub(super) fn push_clause_unique(clauses: &mut Vec<MathClause>, c: MathClause) {
    if !clauses.contains(&c) {
        clauses.push(c);
    }
}

pub(super) struct ReplaceOutcome {
    pub(super) detail: crate::ir::result::open_repair::InternalReplaceDetail,
    pub(super) closed_cover_failure: Option<SilenceReason>,
}

/// 第11章 §11.12 `shigure_open_repair` 計算入口。
pub fn solve_open_repair_task(task: &CheckedOpenRepairTask) -> SolverOutcome {
    let spec = task.spec();
    let domain = task.coeff_domain().clone();
    let mut runner = crate::solver::runner::TaskRunner::with_empty_clauses(
        "open_repair",
        domain.clone(),
        task.provenance(),
    );
    if let Err(reason) = runner.check_cancelled() {
        return runner.undetermined(reason);
    }

    if let Err(reason) = runner.require_observed(&spec.unobserved_slots, MathClause::G140P0Dot1) {
        return runner.undetermined(reason);
    }

    if matches!(domain, CoeffDomain::Z) {
        let clause = if spec.closed_impossibility.is_some() {
            MathClause::AatCh11Thm11Dot24
        } else {
            MathClause::AatCh11Cor11Dot25
        };
        runner.check_failed(
            "field_coeff_domain_required",
            clause,
            "open_repair requires field coefficients (Q or Fp(p))",
        );
        return runner.undetermined(SilenceReason::UnsupportedCoeffRing {
            domain: CoeffDomain::Z,
            detail: "open_repair requires field coefficients (Q or Fp(p))".to_owned(),
        });
    }

    match &domain {
        CoeffDomain::Q => run_with_field::<Rat>(spec, &domain, runner, &Rat::zero()),
        CoeffDomain::Fp(p) => match FpElem::try_zero(p.clone()) {
            Ok(zero) => run_with_field::<FpElem>(spec, &domain, runner, &zero),
            Err(err) => runner.undetermined(map_algebra_err(err)),
        },
        CoeffDomain::Z => unreachable!(),
    }
}

fn run_with_field<C: FieldCoeff>(
    spec: &crate::ir::open_repair::OpenRepairTaskSpec,
    domain: &CoeffDomain,
    mut runner: crate::solver::runner::TaskRunner,
    zero: &C,
) -> SolverOutcome {
    let limits = runner.limits().clone();
    let closed_impossibility = match &spec.closed_impossibility {
        Some(ci) => {
            runner.add_clause(MathClause::AatCh11Thm11Dot24);
            match solve_closed_impossibility(ci, domain, zero, &limits, runner.checks_mut()) {
                Ok(detail) => Some(detail),
                Err(reason) => return runner.undetermined(reason),
            }
        }
        None => None,
    };

    let internal_replace = match &spec.internal_replace {
        Some(ir) => {
            runner.add_clause(MathClause::AatCh11Cor11Dot25);
            runner.add_clause(MathClause::AatCh11Prop11Dot10);
            let out = {
                let (checks, clauses) = runner.checks_clauses_mut();
                solve_internal_replace(ir, domain, zero, &limits, clauses, checks)
            };
            match out {
                Ok(out) => {
                    if let Some(reason) = out.closed_cover_failure {
                        return runner.undetermined_with_detail(
                            reason,
                            SolverDetail::OpenRepair(Box::new(OpenRepairOutcomeDetail {
                                closed_impossibility,
                                internal_replace: Some(out.detail),
                            })),
                        );
                    }
                    Some(out.detail)
                }
                Err(reason) => return runner.undetermined(reason),
            }
        }
        None => None,
    };

    let all_reeval = closed_impossibility
        .as_ref()
        .is_none_or(|c| c.reevaluation.matched)
        && internal_replace
            .as_ref()
            .is_none_or(|r| r.reevaluation.matched);

    if !all_reeval {
        return runner.undetermined(SilenceReason::FiniteEnumerationOutOfScope {
            detail: "open_repair internal reevaluation check failed".to_owned(),
        });
    }

    let ci_ok = closed_impossibility
        .as_ref()
        .is_none_or(|c| !c.impossibility_confirmed);
    let ir_ok = internal_replace
        .as_ref()
        .is_none_or(|r| r.all_shared_relations_equal && r.groupoid_equivalent != Some(false));

    let verdict = if ci_ok && ir_ok {
        Verdict::Established
    } else {
        Verdict::Refuted
    };

    runner.finish(
        verdict,
        SolverDetail::OpenRepair(Box::new(OpenRepairOutcomeDetail {
            closed_impossibility,
            internal_replace,
        })),
    )
}
