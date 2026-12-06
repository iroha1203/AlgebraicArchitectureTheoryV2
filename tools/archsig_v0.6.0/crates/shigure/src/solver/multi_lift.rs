//! AAT 第12章 §12.8–12.10（二変更混合・三重持ち上げ・非可換重なり・将来要求耐性）計算核入口。

use super::multi_lift_future::solve_future_req;
use super::multi_lift_overlap::solve_nonabelian_overlap;
use super::multi_lift_triple::solve_triple_lift;
use crate::algebra::poly::Poly;
use crate::algebra::poly_expr::AlgebraError;
use crate::algebra::scalar::{FpElem, Rat};
use crate::ir::change::PointDomain;
use crate::ir::multi_lift::CheckedMultiLiftTask;
use crate::ir::provenance::{MathClause, Provenance};
use crate::ir::result::{ApplicabilityCheck, ShigureOutcome, SilenceReason, Verdict};
use crate::ir::result_ch12::MultiLiftOutcomeDetail;
use crate::ir::term::{CoeffDomain, ScalarLit};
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

pub(super) fn scalar_lit_to_fp(lit: &ScalarLit, p: &BigUint) -> Result<FpElem, SilenceReason> {
    match lit {
        ScalarLit::Fp { value, modulus } if modulus == p => {
            FpElem::new(BigInt::from(value.clone()), p.clone()).ok_or_else(|| {
                map_algebra_err(AlgebraError::InvalidPrimeModulus { modulus: p.clone() })
            })
        }
        ScalarLit::Z(n) => FpElem::new(n.clone(), p.clone()).ok_or_else(|| {
            map_algebra_err(AlgebraError::InvalidPrimeModulus { modulus: p.clone() })
        }),
        _ => Err(SilenceReason::UnsupportedCoeffRing {
            domain: CoeffDomain::Fp(p.clone()),
            detail: "incompatible scalar literal in Fp multi_lift task".to_owned(),
        }),
    }
}

/// 第12章 §12.8–12.10 `shigure_multi_lift` 計算入口。
pub fn solve_multi_lift_task(task: &CheckedMultiLiftTask) -> ShigureOutcome {
    let spec = task.spec();
    let domain = task.coeff_domain().clone();
    let point_domain = match &domain {
        CoeffDomain::Z => PointDomain::IntegerPoints,
        CoeffDomain::Q => PointDomain::RationalPoints,
        CoeffDomain::Fp(p) => PointDomain::FiniteFieldPoints(p.clone()),
    };
    let origins = task.provenance().origins.clone();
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
            Provenance::new(origins, clauses),
            None,
        );
    }
    checks.push(ApplicabilityCheck::passed(
        "unobserved_slots_absent",
        MathClause::G140P0Dot1,
    ));

    let limits = crate::limits::active_limits();

    let nonabelian_overlap = if let Some(ov) = &spec.nonabelian_overlap {
        clauses.push(MathClause::AatCh12Prop12Dot18);
        match solve_nonabelian_overlap(ov, &limits, &mut clauses, &mut checks) {
            Ok(detail) => Some(detail),
            Err(reason) => {
                return build_outcome(
                    Verdict::Undetermined(reason),
                    domain,
                    point_domain,
                    checks,
                    Provenance::new(origins, clauses),
                    None,
                );
            }
        }
    } else {
        None
    };

    let needs_field = spec.triple_lift.is_some() || spec.future_req.is_some();
    let (triple_lift, future_req) = if needs_field {
        if matches!(domain, CoeffDomain::Z) {
            checks.push(ApplicabilityCheck::failed(
                "field_coeff_domain_required",
                MathClause::AatCh12Set12Dot15,
                "triple_lift and future_req require field coefficients (Q or Fp(p))",
            ));
            return build_outcome(
                Verdict::Undetermined(SilenceReason::UnsupportedCoeffRing {
                    domain: CoeffDomain::Z,
                    detail: "multi_lift triple_lift and future_req require field coefficients (Q or Fp(p))".to_owned(),
                }),
                domain,
                point_domain,
                checks,
                Provenance::new(origins, clauses),
                None,
            );
        }
        checks.push(ApplicabilityCheck::passed(
            "field_coeff_domain_required",
            MathClause::AatCh12Set12Dot15,
        ));

        let tl_res = match &spec.triple_lift {
            Some(tl) => {
                clauses.push(MathClause::AatCh12Set12Dot15);
                clauses.push(MathClause::AatCh12Thm12Dot16);
                let out = match &domain {
                    CoeffDomain::Q => {
                        let zero = Rat::from_int(BigInt::from(0));
                        solve_triple_lift(
                            tl,
                            &zero,
                            Poly::from_expr_q,
                            scalar_lit_to_rat,
                            &limits,
                            &mut clauses,
                            &mut checks,
                        )
                    }
                    CoeffDomain::Fp(p) => match FpElem::zero(p.clone()) {
                        Some(zero) => solve_triple_lift(
                            tl,
                            &zero,
                            |e, b| Poly::from_expr_fp(e, b, p),
                            |lit| scalar_lit_to_fp(lit, p),
                            &limits,
                            &mut clauses,
                            &mut checks,
                        ),
                        None => Err(map_algebra_err(AlgebraError::InvalidPrimeModulus {
                            modulus: p.clone(),
                        })),
                    },
                    CoeffDomain::Z => unreachable!(),
                };
                match out {
                    Ok(res) => Some(res),
                    Err(reason) => {
                        return build_outcome(
                            Verdict::Undetermined(reason),
                            domain,
                            point_domain,
                            checks,
                            Provenance::new(origins, clauses),
                            None,
                        );
                    }
                }
            }
            None => None,
        };

        let fr_res = match &spec.future_req {
            Some(fr) => {
                clauses.push(MathClause::AatCh12Prop12Dot20);
                clauses.push(MathClause::AatCh12Thm12Dot21);
                clauses.push(MathClause::AatAppCLemCDot11);
                clauses.push(MathClause::AatAppCLemCDot12);
                if !fr.theory_comparisons.is_empty() {
                    clauses.push(MathClause::AatCh12Prop12Dot23);
                }
                let out = match &domain {
                    CoeffDomain::Q => {
                        let zero = Rat::from_int(BigInt::from(0));
                        solve_future_req(
                            fr,
                            &zero,
                            Poly::from_expr_q,
                            scalar_lit_to_rat,
                            &limits,
                            &mut checks,
                        )
                    }
                    CoeffDomain::Fp(p) => match FpElem::zero(p.clone()) {
                        Some(zero) => solve_future_req(
                            fr,
                            &zero,
                            |e, b| Poly::from_expr_fp(e, b, p),
                            |lit| scalar_lit_to_fp(lit, p),
                            &limits,
                            &mut checks,
                        ),
                        None => Err(map_algebra_err(AlgebraError::InvalidPrimeModulus {
                            modulus: p.clone(),
                        })),
                    },
                    CoeffDomain::Z => unreachable!(),
                };
                match out {
                    Ok(res) => Some(res),
                    Err(reason) => {
                        return build_outcome(
                            Verdict::Undetermined(reason),
                            domain,
                            point_domain,
                            checks,
                            Provenance::new(origins, clauses),
                            None,
                        );
                    }
                }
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
        return build_outcome(
            Verdict::Undetermined(SilenceReason::FiniteEnumerationOutOfScope {
                detail: "multi_lift internal reevaluation check failed".to_owned(),
            }),
            domain,
            point_domain,
            checks,
            Provenance::new(origins, clauses),
            None,
        );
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

    build_outcome(
        verdict,
        domain,
        point_domain,
        checks,
        Provenance::new(origins, clauses),
        Some(MultiLiftOutcomeDetail {
            triple_lift,
            nonabelian_overlap,
            future_req,
        }),
    )
}

fn build_outcome(
    verdict: Verdict,
    coeff_domain: CoeffDomain,
    point_domain: PointDomain,
    applicability: Vec<ApplicabilityCheck>,
    provenance: Provenance,
    multi_lift: Option<MultiLiftOutcomeDetail>,
) -> ShigureOutcome {
    let mut outcome = ShigureOutcome::empty_fields(
        verdict,
        coeff_domain,
        point_domain,
        applicability,
        provenance,
    );
    outcome.multi_lift = multi_lift;
    outcome
}
