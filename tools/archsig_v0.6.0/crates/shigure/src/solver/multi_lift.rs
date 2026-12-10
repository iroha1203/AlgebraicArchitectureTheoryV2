//! AAT 第12章 §12.8–12.10（二変更混合・三重持ち上げ・非可換重なり・将来要求耐性）計算核入口。

use super::multi_lift_future::solve_future_req;
use super::multi_lift_overlap::solve_nonabelian_overlap;
use super::multi_lift_triple::solve_triple_lift;
use crate::algebra::poly::Poly;
use crate::algebra::poly_expr::AlgebraError;
use crate::algebra::scalar::{FpElem, Rat};
use crate::ir::multi_lift::CheckedMultiLiftTask;
use crate::ir::provenance::MathClause;
use crate::ir::result::multi_lift::MultiLiftOutcomeDetail;
use crate::ir::result::{SilenceReason, SolverDetail, SolverOutcome, Verdict};
use crate::ir::term::{CoeffDomain, ScalarLit};
use crate::solver::runner::TaskRunner;
use num_bigint::{BigInt, BigUint};

pub(super) fn map_algebra_err(err: AlgebraError) -> SilenceReason {
    SilenceReason::from_algebra_with(err, |other| SilenceReason::FiniteEnumerationOutOfScope {
        detail: other.to_string(),
    })
}

pub(super) fn scalar_lit_to_rat(lit: &ScalarLit) -> Result<Rat, SilenceReason> {
    match lit {
        ScalarLit::Q { num, den } => Rat::new(num.clone(), den.clone()).ok_or_else(|| {
            SilenceReason::FiniteEnumerationOutOfScope {
                detail: "zero denominator in rational literal".to_owned(),
            }
        }),
        ScalarLit::Z(n) => Ok(Rat::from_int(n.clone())),
        ScalarLit::Fp { .. } => Err(SilenceReason::UnsupportedCoeffRing {
            domain: CoeffDomain::Q,
            detail: "finite-field literal in Q multi_lift task".to_owned(),
        }),
    }
}

pub(super) fn scalar_lit_to_fp_checked(
    lit: &ScalarLit,
    p: &BigUint,
) -> Result<FpElem, SilenceReason> {
    match lit {
        ScalarLit::Fp { value, modulus } if modulus == p => Ok(FpElem::from_checked_prime(
            BigInt::from(value.clone()),
            p.clone(),
        )),
        ScalarLit::Z(n) => Ok(FpElem::from_checked_prime(n.clone(), p.clone())),
        _ => Err(SilenceReason::UnsupportedCoeffRing {
            domain: CoeffDomain::Fp(p.clone()),
            detail: "incompatible scalar literal in Fp multi_lift task".to_owned(),
        }),
    }
}

/// 第12章 §12.8–12.10 `shigure_multi_lift` 計算入口。
pub fn solve_multi_lift_task(task: &CheckedMultiLiftTask) -> SolverOutcome {
    let spec = task.spec();
    let domain = task.coeff_domain().clone();
    let runner = TaskRunner::with_empty_clauses("multi_lift", domain.clone(), task.provenance());
    runner.run(|r| {
        r.require_observed(&spec.unobserved_slots, MathClause::G140P0Dot1)?;

        let limits = r.limits().clone();

        let nonabelian_overlap = if let Some(ov) = &spec.nonabelian_overlap {
            r.add_clause(MathClause::AatCh12Prop12Dot18);
            let (checks, clauses) = r.checks_clauses_mut();
            Some(solve_nonabelian_overlap(ov, &limits, clauses, checks)?)
        } else {
            None
        };

        let needs_field = spec.triple_lift.is_some() || spec.future_req.is_some();
        let (triple_lift, future_req) = if needs_field {
            if matches!(domain, CoeffDomain::Z) {
                r.check_failed(
                    "field_coeff_domain_required",
                    MathClause::AatCh12Set12Dot15,
                    "triple_lift and future_req require field coefficients (Q or Fp(p))",
                );
                return Err(SilenceReason::UnsupportedCoeffRing {
                    domain: CoeffDomain::Z,
                    detail: "multi_lift triple_lift and future_req require field coefficients (Q or Fp(p))".to_owned(),
                });
            }
            r.check_passed("field_coeff_domain_required", MathClause::AatCh12Set12Dot15);

            let tl_res = match &spec.triple_lift {
                Some(tl) => {
                    r.add_clauses([MathClause::AatCh12Set12Dot15, MathClause::AatCh12Thm12Dot16]);
                    let res = match &domain {
                        CoeffDomain::Q => {
                            let zero = Rat::from_int(BigInt::from(0));
                            solve_triple_lift(
                                tl,
                                &zero,
                                Poly::from_expr_q,
                                scalar_lit_to_rat,
                                &limits,
                                r.checks_mut(),
                            )?
                        }
                        CoeffDomain::Fp(p) => {
                            let zero = FpElem::try_zero(p.clone()).map_err(map_algebra_err)?;
                            solve_triple_lift(
                                tl,
                                &zero,
                                |e, b| Poly::from_expr_fp(e, b, p),
                                |lit| scalar_lit_to_fp_checked(lit, p),
                                &limits,
                                r.checks_mut(),
                            )?
                        }
                        CoeffDomain::Z => unreachable!(),
                    };
                    Some(res)
                }
                None => None,
            };

            let fr_res = match &spec.future_req {
                Some(fr) => {
                    r.add_clauses([
                        MathClause::AatCh12Prop12Dot20,
                        MathClause::AatCh12Thm12Dot21,
                        MathClause::AatAppCLemCDot11,
                    ]);
                    if !fr.theory_comparisons.is_empty() {
                        r.add_clause(MathClause::AatCh12Prop12Dot23);
                    }
                    let res = match &domain {
                        CoeffDomain::Q => {
                            let zero = Rat::from_int(BigInt::from(0));
                            solve_future_req(
                                fr,
                                &zero,
                                Poly::from_expr_q,
                                scalar_lit_to_rat,
                                &limits,
                                r.checks_mut(),
                            )?
                        }
                        CoeffDomain::Fp(p) => {
                            let zero = FpElem::try_zero(p.clone()).map_err(map_algebra_err)?;
                            solve_future_req(
                                fr,
                                &zero,
                                |e, b| Poly::from_expr_fp(e, b, p),
                                |lit| scalar_lit_to_fp_checked(lit, p),
                                &limits,
                                r.checks_mut(),
                            )?
                        }
                        CoeffDomain::Z => unreachable!(),
                    };
                    Some(res)
                }
                None => None,
            };
            (tl_res, fr_res)
        } else {
            (None, None)
        };

        let all_verified = triple_lift.as_ref().is_none_or(|t| t.reevaluation.matched)
            && nonabelian_overlap
                .as_ref()
                .is_none_or(|o| o.reevaluation.matched)
            && future_req.as_ref().is_none_or(|f| f.reevaluation.matched);

        if !all_verified {
            return Err(SilenceReason::FiniteEnumerationOutOfScope {
                detail: "multi_lift internal reevaluation check failed".to_owned(),
            });
        }

        let triple_ok = triple_lift.as_ref().is_none_or(|t| {
            t.base_point_valid
                && t.all_directions_tangent
                && t.pair_results.iter().all(|p| p.mixed_obstruction_zero)
                && t.triple_results.iter().all(|tr| tr.triple_lift_exists)
        });
        let overlap_ok = nonabelian_overlap
            .as_ref()
            .is_none_or(|o| o.compatibility_verified && o.gluing_correction_exists);
        let future_ok = future_req.as_ref().is_none_or(|f| {
            f.candidates
                .iter()
                .all(|c| c.base_point_valid && c.requirement_lifts.iter().all(|rl| rl.liftable))
        });

        let verdict = if triple_ok && overlap_ok && future_ok {
            Verdict::Established
        } else {
            Verdict::Refuted
        };

        Ok((
            verdict,
            SolverDetail::MultiLift(Box::new(MultiLiftOutcomeDetail {
                triple_lift,
                nonabelian_overlap,
                future_req,
            })),
        ))
    })
}
