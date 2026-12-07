//! AAT 第11章 §11.12（閉部分観測からの不能証拠と境界固定の内部置換）計算核入口と体演算ヘルパ。

use super::open_repair_impossibility::solve_closed_impossibility;
use super::open_repair_replace::solve_internal_replace;
use crate::algebra::artin::{RrefResult, rref_field};
use crate::algebra::poly_expr::AlgebraError;
use crate::algebra::scalar::{FpElem, Rat};
use crate::algebra::syzygy::FieldCoeff;
use crate::ir::change::PointDomain;
use crate::ir::open_repair::CheckedOpenRepairTask;
use crate::ir::provenance::{MathClause, Provenance};
use crate::ir::result::{ApplicabilityCheck, SilenceReason, SolverDetail, SolverOutcome, Verdict};
use crate::ir::result::open_repair::OpenRepairOutcomeDetail;
use crate::ir::term::{CoeffDomain, ScalarLit};
use num_bigint::BigInt;

pub(super) fn map_algebra_err(err: AlgebraError) -> SilenceReason {
    SilenceReason::from_algebra_with(err, |other| SilenceReason::FiniteEnumerationOutOfScope {
        detail: other.to_string(),
    })
}

pub(super) trait OpenRepairField: FieldCoeff {
    fn from_lit(lit: &ScalarLit) -> Result<Self, SilenceReason>;
    fn fmt_elem(&self) -> String;
}

impl OpenRepairField for Rat {
    fn from_lit(lit: &ScalarLit) -> Result<Self, SilenceReason> {
        match lit {
            ScalarLit::Q { num, den } => Rat::new(num.clone(), den.clone()).ok_or_else(|| {
                SilenceReason::FiniteEnumerationOutOfScope {
                    detail: "zero denominator in rational literal".to_owned(),
                }
            }),
            ScalarLit::Z(n) => Ok(Rat::from_int(n.clone())),
            ScalarLit::Fp { .. } => Err(SilenceReason::UnsupportedCoeffRing {
                domain: CoeffDomain::Q,
                detail: "finite-field literal in Q open_repair task".to_owned(),
            }),
        }
    }

    fn fmt_elem(&self) -> String {
        if self.den() == &BigInt::from(1) {
            self.num().to_string()
        } else {
            format!("{}/{}", self.num(), self.den())
        }
    }
}

impl OpenRepairField for FpElem {
    fn from_lit(lit: &ScalarLit) -> Result<Self, SilenceReason> {
        match lit {
            ScalarLit::Fp { value, modulus } => {
                FpElem::new(BigInt::from(value.clone()), modulus.clone()).ok_or_else(|| {
                    map_algebra_err(AlgebraError::InvalidPrimeModulus {
                        modulus: modulus.clone(),
                    })
                })
            }
            ScalarLit::Z(_) | ScalarLit::Q { .. } => {
                Err(SilenceReason::FiniteEnumerationOutOfScope {
                    detail: "internal Fp conversion requires explicit modulus".to_owned(),
                })
            }
        }
    }

    fn fmt_elem(&self) -> String {
        self.value().to_string()
    }
}

pub(super) fn convert_lit<C: OpenRepairField>(
    lit: &ScalarLit,
    domain: &CoeffDomain,
) -> Result<C, SilenceReason> {
    match domain {
        CoeffDomain::Q => C::from_lit(lit),
        CoeffDomain::Fp(p) => match lit {
            ScalarLit::Fp { value, modulus } if modulus == p => C::from_lit(lit),
            ScalarLit::Z(n) => {
                let mut rem = n % BigInt::from(p.clone());
                if rem < BigInt::from(0) {
                    rem += BigInt::from(p.clone());
                }
                let (_, mag) = rem.into_parts();
                C::from_lit(&ScalarLit::Fp {
                    value: mag,
                    modulus: p.clone(),
                })
            }
            _ => Err(SilenceReason::UnsupportedCoeffRing {
                domain: CoeffDomain::Fp(p.clone()),
                detail: "incompatible scalar literal in Fp open_repair task".to_owned(),
            }),
        },
        CoeffDomain::Z => Err(SilenceReason::UnsupportedCoeffRing {
            domain: CoeffDomain::Z,
            detail: "open_repair requires field coefficients (Q or Fp(p))".to_owned(),
        }),
    }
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
    let point_domain = match &domain {
        CoeffDomain::Z => PointDomain::IntegerPoints,
        CoeffDomain::Q => PointDomain::RationalPoints,
        CoeffDomain::Fp(p) => PointDomain::FiniteFieldPoints(p.clone()),
    };
    let origins = task.provenance().origins.clone();
    let clauses = Vec::new();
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

    if matches!(domain, CoeffDomain::Z) {
        let clause = if spec.closed_impossibility.is_some() {
            MathClause::AatCh11Thm11Dot24
        } else {
            MathClause::AatCh11Cor11Dot25
        };
        checks.push(ApplicabilityCheck::failed(
            "field_coeff_domain_required",
            clause,
            "open_repair requires field coefficients (Q or Fp(p))",
        ));
        return build_outcome(
            Verdict::Undetermined(SilenceReason::UnsupportedCoeffRing {
                domain: CoeffDomain::Z,
                detail: "open_repair requires field coefficients (Q or Fp(p))".to_owned(),
            }),
            domain,
            point_domain,
            checks,
            Provenance::new(origins, clauses),
            None,
        );
    }

    let limits = crate::limits::active_limits();
    match &domain {
        CoeffDomain::Q => {
            let zero = Rat::from_int(BigInt::from(0));
            run_with_field::<Rat>(
                spec,
                &domain,
                point_domain,
                origins,
                clauses,
                checks,
                &zero,
                &limits,
            )
        }
        CoeffDomain::Fp(p) => match FpElem::zero(p.clone()) {
            Some(zero) => run_with_field::<FpElem>(
                spec,
                &domain,
                point_domain,
                origins,
                clauses,
                checks,
                &zero,
                &limits,
            ),
            None => {
                let err = map_algebra_err(AlgebraError::InvalidPrimeModulus { modulus: p.clone() });
                build_outcome(
                    Verdict::Undetermined(err),
                    domain,
                    point_domain,
                    checks,
                    Provenance::new(origins, clauses),
                    None,
                )
            }
        },
        CoeffDomain::Z => unreachable!(),
    }
}

#[allow(clippy::too_many_arguments)]
fn run_with_field<C: OpenRepairField>(
    spec: &crate::ir::open_repair::OpenRepairTaskSpec,
    domain: &CoeffDomain,
    point_domain: PointDomain,
    origins: Vec<crate::ir::provenance::SourceRef>,
    mut clauses: Vec<MathClause>,
    mut checks: Vec<ApplicabilityCheck>,
    zero: &C,
    limits: &crate::ShigureLimits,
) -> SolverOutcome {
    let closed_impossibility = match &spec.closed_impossibility {
        Some(ci) => {
            push_clause_unique(&mut clauses, MathClause::AatCh11Thm11Dot24);
            match solve_closed_impossibility(ci, domain, zero, limits, &mut checks) {
                Ok(detail) => Some(detail),
                Err(reason) => {
                    return build_outcome(
                        Verdict::Undetermined(reason),
                        domain.clone(),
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

    let internal_replace = match &spec.internal_replace {
        Some(ir) => {
            push_clause_unique(&mut clauses, MathClause::AatCh11Cor11Dot25);
            push_clause_unique(&mut clauses, MathClause::AatCh11Prop11Dot10);
            match solve_internal_replace(ir, domain, zero, limits, &mut clauses, &mut checks) {
                Ok(out) => {
                    if let Some(reason) = out.closed_cover_failure {
                        return build_outcome(
                            Verdict::Undetermined(reason),
                            domain.clone(),
                            point_domain,
                            checks,
                            Provenance::new(origins, clauses),
                            Some(OpenRepairOutcomeDetail {
                                closed_impossibility,
                                internal_replace: Some(out.detail),
                            }),
                        );
                    }
                    Some(out.detail)
                }
                Err(reason) => {
                    return build_outcome(
                        Verdict::Undetermined(reason),
                        domain.clone(),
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

    let all_reeval = closed_impossibility
        .as_ref()
        .is_none_or(|c| c.reevaluation.matched)
        && internal_replace
            .as_ref()
            .is_none_or(|r| r.reevaluation.matched);

    if !all_reeval {
        return build_outcome(
            Verdict::Undetermined(SilenceReason::FiniteEnumerationOutOfScope {
                detail: "open_repair internal reevaluation check failed".to_owned(),
            }),
            domain.clone(),
            point_domain,
            checks,
            Provenance::new(origins, clauses),
            None,
        );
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

    build_outcome(
        verdict,
        domain.clone(),
        point_domain,
        checks,
        Provenance::new(origins, clauses),
        Some(OpenRepairOutcomeDetail {
            closed_impossibility,
            internal_replace,
        }),
    )
}

fn build_outcome(
    verdict: Verdict,
    coeff_domain: CoeffDomain,
    point_domain: PointDomain,
    applicability: Vec<ApplicabilityCheck>,
    provenance: Provenance,
    open_repair: Option<OpenRepairOutcomeDetail>,
) -> SolverOutcome {
    let mut outcome = SolverOutcome::empty_fields(
        verdict,
        coeff_domain,
        point_domain,
        applicability,
        provenance,
    );
    outcome.detail = open_repair.map_or(SolverDetail::None, |d| {
        SolverDetail::OpenRepair(Box::new(d))
    });
    outcome
}
