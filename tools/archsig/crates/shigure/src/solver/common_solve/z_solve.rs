//! 整数環 `Z` 上の多項式系解法・単位ピボット商環判定・アフィン/非線形求解。

use super::{
    ParamWitness, SystemSolveOutcome, collect_eval_and_extra, eliminate_unit_affine_laws,
    extract_obligation_ambient_eqs, lift_z_to_q, refuted_system, undetermined_system,
};
use crate::algebra::{
    AffineSolutionZ, AlgebraError, ExprBindings, GroebnerBasis, MonomialOrder, Poly, Rat,
    StrongGroebnerBasisZ, VarOrder, rabinowitsch_solve, solve_affine_z, try_hensel_newton_root_z,
    try_prime_power_refutation_z,
};
use crate::ir::change::{EvalCondition, PointDomain};
use crate::ir::provenance::MathClause;
use crate::ir::result::{ApplicabilityCheck, EmptyWitness, SilenceReason, Verdict};
use crate::ir::term::PolyExpr;
use crate::solver::common_solve_q::solve_q_system;
use crate::solver::context::display_polys;
use crate::solver::preservation::{PreservationObligation, map_algebra_silence};
use crate::solver::restore::{find_witness_point_z, polys_to_affine_system_z};
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};

/// 0 パラメータの `Z` 商環所属義務 `target in (source_laws)` が単位ピボット代入・整数 cofactor で厳密判定できるか検査する。
pub(crate) fn decide_z_quotient_unit_safe(
    ob: &PreservationObligation,
    param_vars: &VarOrder,
) -> Result<Option<bool>, SilenceReason> {
    if !param_vars.is_empty() {
        return Ok(None);
    }
    let (_, bindings) = ExprBindings::from_slices(&ob.state_vars, &ob.arg_vars, &[])
        .map_err(map_algebra_silence)?;
    let n = ob.state_vars.len() + ob.arg_vars.len();
    let var_names: Vec<String> = ob.state_vars.iter().chain(&ob.arg_vars).cloned().collect();
    let var_order = VarOrder::new(var_names).map_err(map_algebra_silence)?;

    let mut cur_target = Poly::from_expr_z(&ob.target, &bindings).map_err(map_algebra_silence)?;
    let mut cur_laws: Vec<Poly<BigInt>> = Vec::with_capacity(ob.source_laws.len());
    for l in &ob.source_laws {
        let p = Poly::from_expr_z(l, &bindings).map_err(map_algebra_silence)?;
        if !p.is_zero() {
            cur_laws.push(p);
        }
    }

    eliminate_unit_affine_laws(n, &mut cur_target, &mut cur_laws, |c| {
        c.abs().is_one().then(|| -c)
    })?;

    if cur_laws.is_empty() {
        return Ok(Some(cur_target.is_zero()));
    }
    if cur_target.is_zero() {
        return Ok(Some(true));
    }

    let laws_q: Vec<Poly<Rat>> = cur_laws.iter().map(lift_z_to_q).collect();
    let target_q = lift_z_to_q(&cur_target);
    let gb = GroebnerBasis::compute(&laws_q, var_order, MonomialOrder::Grevlex)
        .map_err(map_algebra_silence)?;
    let mem = gb.membership(&target_q).map_err(map_algebra_silence)?;
    if mem.is_member {
        if mem
            .cofactors
            .iter()
            .all(|c| c.terms().values().all(|r| r.den().is_one()))
        {
            return Ok(Some(true));
        }
        // 分母がある場合は Z[x] Strong Gröbner 基底で厳密判定する。
        let limits = crate::limits::active_limits();
        let strong_gb = StrongGroebnerBasisZ::compute_with_limits(
            &cur_laws,
            gb.vars().clone(),
            MonomialOrder::Grevlex,
            &limits,
        )
        .map_err(map_algebra_silence)?;
        let z_mem = strong_gb
            .membership_with_limits(&cur_target, &limits)
            .map_err(map_algebra_silence)?;
        if !z_mem.verified {
            return Ok(None);
        }
        return Ok(Some(z_mem.is_member));
    }
    // I·Z[x] ⊆ I·Q[x] のため、Q 上での非所属は Z 上での非所属を厳密に含意する。
    Ok(Some(false))
}

pub(super) fn solve_z_system(
    obligations: &[PreservationObligation],
    extra_param_eqs: &[PolyExpr],
    eval_conds: &[&EvalCondition],
    point_domain: &PointDomain,
    param_vars: &VarOrder,
    mut checks: Vec<ApplicabilityCheck>,
) -> SystemSolveOutcome {
    let has_source_laws = obligations.iter().any(|o| !o.source_laws.is_empty());

    if *point_domain == PointDomain::UniversalRing {
        let reason = SilenceReason::ApplicabilityConditionNotMet {
            condition: "universal_ring_solution_space_out_of_scope".to_owned(),
            detail: "UniversalRing solution-space restoration over Z cannot be approximated by rational Q-sections".to_owned(),
        };
        checks.push(ApplicabilityCheck::failed(
            "universal_ring_solution_space_out_of_scope",
            MathClause::G141D1,
            reason.code(),
        ));
        return undetermined_system(checks, vec![], reason);
    }

    if *point_domain != PointDomain::IntegerPoints {
        if has_source_laws && *point_domain != PointDomain::AlgebraicClosure {
            let reason = SilenceReason::QuotientIdealOutOfScope {
                detail: "parametric quotient state-law membership over Z (with possible Z-torsion) is out of scope; use Q or algebraic_closure".to_owned(),
            };
            checks.push(ApplicabilityCheck::failed(
                "z_quotient_out_of_scope",
                MathClause::G141D5,
                reason.code(),
            ));
            return undetermined_system(checks, vec![], reason);
        }
        return solve_q_system(
            obligations,
            extra_param_eqs,
            eval_conds,
            point_domain,
            param_vars,
            true,
            checks,
        );
    }

    if has_source_laws {
        match try_decide_unit_z_quotients(
            obligations,
            extra_param_eqs,
            eval_conds,
            param_vars,
            &mut checks,
        ) {
            Ok(Some(res)) => return res,
            Ok(None) => {}
            Err(reason) => return undetermined_system(checks, vec![], reason),
        }
        let reason = SilenceReason::QuotientIdealOutOfScope {
            detail: "parametric quotient state-law membership over Z is out of scope; use Q or algebraic_closure".to_owned(),
        };
        checks.push(ApplicabilityCheck::failed(
            "z_quotient_out_of_scope",
            MathClause::G141D5,
            reason.code(),
        ));
        return undetermined_system(checks, vec![], reason);
    }

    let param_bind = ExprBindings::params_only(param_vars);
    let mut eqs_z = Vec::new();
    for ob in obligations {
        if let Err(reason) =
            extract_obligation_ambient_eqs(ob, param_vars, Poly::from_expr_z, &mut eqs_z)
        {
            return undetermined_system(checks, vec![], reason);
        }
    }
    let (ex_eqs, invs_z) =
        match collect_eval_and_extra(extra_param_eqs, eval_conds, &param_bind, Poly::from_expr_z) {
            Ok(pair) => pair,
            Err(r) => return undetermined_system(checks, vec![], r),
        };
    eqs_z.extend(ex_eqs);
    solve_affine_or_nonlinear_z(&eqs_z, &invs_z, param_vars, checks)
}

pub(crate) fn try_decide_unit_z_quotients(
    obligations: &[PreservationObligation],
    extra_param_eqs: &[PolyExpr],
    eval_conds: &[&EvalCondition],
    param_vars: &VarOrder,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<Option<SystemSolveOutcome>, SilenceReason> {
    if !param_vars.is_empty() {
        return Ok(None);
    }
    let param_bind = ExprBindings::params_only(param_vars);
    let (mut eqs_z, invs_z) =
        collect_eval_and_extra(extra_param_eqs, eval_conds, &param_bind, Poly::from_expr_z)?;
    for ob in obligations {
        if ob.source_laws.is_empty() {
            let (_, ob_bind) = ExprBindings::from_slices(&ob.state_vars, &ob.arg_vars, &[])
                .map_err(map_algebra_silence)?;
            let p = Poly::from_expr_z(&ob.target, &ob_bind).map_err(map_algebra_silence)?;
            if !p.is_zero() {
                eqs_z.push(Poly::one(0, BigInt::zero()));
            }
        } else {
            match decide_z_quotient_unit_safe(ob, param_vars)? {
                Some(true) => {}
                Some(false) => eqs_z.push(Poly::one(0, BigInt::zero())),
                None => return Ok(None),
            }
        }
    }
    Ok(Some(solve_affine_or_nonlinear_z(
        &eqs_z,
        &invs_z,
        param_vars,
        std::mem::take(checks),
    )))
}

pub(crate) fn solve_affine_or_nonlinear_z(
    eqs_z: &[Poly<BigInt>],
    invs_z: &[Poly<BigInt>],
    param_vars: &VarOrder,
    mut checks: Vec<ApplicabilityCheck>,
) -> SystemSolveOutcome {
    let residual_display = display_polys(eqs_z, param_vars);
    let all_affine = eqs_z.iter().all(Poly::is_affine);
    if !all_affine {
        let eqs_q: Vec<Poly<Rat>> = eqs_z.iter().map(lift_z_to_q).collect();
        let invs_q: Vec<Poly<Rat>> = invs_z.iter().map(lift_z_to_q).collect();
        match rabinowitsch_solve(&eqs_q, &invs_q, param_vars) {
            Ok(rab) if rab.is_empty_over_closure => {
                checks.push(ApplicabilityCheck::passed(
                    "rabinowitsch_emptiness_verified",
                    MathClause::G141D5,
                ));
                return refuted_system(checks, residual_display, rab.empty_witness);
            }
            Err(
                e @ (AlgebraError::ResourceLimitExceeded { .. } | AlgebraError::Cancelled { .. }),
            ) => {
                let reason = map_algebra_silence(e);
                checks.push(ApplicabilityCheck::failed(
                    "integer_point_existence_decidable",
                    MathClause::G141D4,
                    reason.code(),
                ));
                return undetermined_system(checks, residual_display, reason);
            }
            _ => {}
        }
        // 付録 C.9 補題 C.12: 素数冪局所反証 → Newton 単純根復元（厳密検算付き）
        let limits = crate::limits::active_limits();
        match try_prime_power_refutation_z(eqs_z, invs_z, param_vars.len(), &limits) {
            Ok(Some(obs)) if obs.verified => {
                checks.push(ApplicabilityCheck::passed(
                    "hensel_local_obstruction_verified",
                    MathClause::AatAppCLemCDot12,
                ));
                let wit = EmptyWitness {
                    generators: residual_display.clone(),
                    cofactors: vec![format!(
                        "mod_{}^{} = {}",
                        obs.prime, obs.exponent, obs.modulus
                    )],
                    verified: true,
                };
                return refuted_system(checks, residual_display, Some(wit));
            }
            Err(
                e @ (AlgebraError::ResourceLimitExceeded { .. } | AlgebraError::Cancelled { .. }),
            ) => {
                return undetermined_system(checks, residual_display, map_algebra_silence(e));
            }
            _ => {}
        }
        match try_hensel_newton_root_z(eqs_z, invs_z, param_vars.len(), None, &limits) {
            Ok(Some(w)) if w.verified => {
                checks.push(ApplicabilityCheck::passed(
                    "hensel_newton_root_verified",
                    MathClause::AatAppCLemCDot12,
                ));
                let assignments = param_vars
                    .vars()
                    .iter()
                    .zip(&w.point)
                    .map(|(n, v)| (n.clone(), v.to_string()))
                    .collect();
                return SystemSolveOutcome {
                    verdict: Verdict::Established,
                    checks,
                    residual_display,
                    empty_witness: None,
                    witness: Some(ParamWitness::ZPoint {
                        point: w.point,
                        assignments,
                    }),
                };
            }
            Err(
                e @ (AlgebraError::ResourceLimitExceeded { .. } | AlgebraError::Cancelled { .. }),
            ) => {
                return undetermined_system(checks, residual_display, map_algebra_silence(e));
            }
            _ => {}
        }
        let reason = SilenceReason::NonLinearRationalOrIntegerExistence {
            point_domain: PointDomain::IntegerPoints,
            detail: "general integer-point existence for nonlinear equations is out of scope"
                .to_owned(),
        };
        checks.push(ApplicabilityCheck::failed(
            "integer_point_existence_decidable",
            MathClause::G141D4,
            reason.code(),
        ));
        return undetermined_system(checks, residual_display, reason);
    }

    let Ok((mat, rhs)) = polys_to_affine_system_z(eqs_z, param_vars.len()) else {
        return undetermined_system(
            checks,
            residual_display,
            SilenceReason::ApplicabilityConditionNotMet {
                condition: "affine_system_expected".to_owned(),
                detail: "failed to convert Z system to matrix".to_owned(),
            },
        );
    };
    match solve_affine_z(&mat, &rhs, param_vars.len()) {
        Ok(AffineSolutionZ::Inconsistent { verified: true, .. }) => {
            checks.push(ApplicabilityCheck::passed(
                "smith_normal_form_inconsistency_verified",
                MathClause::G141D4,
            ));
            refuted_system(checks, residual_display, None)
        }
        Ok(AffineSolutionZ::Consistent {
            particular,
            kernel_basis,
            verified: true,
            ..
        }) => {
            let chosen = if invs_z.is_empty() {
                Some(particular)
            } else {
                match find_witness_point_z(&particular, &kernel_basis, eqs_z, invs_z) {
                    Ok(pt) => pt,
                    Err(reason) => return undetermined_system(checks, residual_display, reason),
                }
            };
            let Some(pt) = chosen else {
                if kernel_basis.is_empty() {
                    checks.push(ApplicabilityCheck::passed(
                        "unique_integer_point_violates_open_condition",
                        MathClause::G141D4,
                    ));
                    return refuted_system(checks, residual_display, None);
                }
                let limits = crate::limits::active_limits();
                if let Ok(Some(obs)) =
                    try_prime_power_refutation_z(eqs_z, invs_z, param_vars.len(), &limits)
                    && obs.verified
                {
                    checks.push(ApplicabilityCheck::passed(
                        "hensel_local_obstruction_verified",
                        MathClause::AatAppCLemCDot12,
                    ));
                    let wit = EmptyWitness {
                        generators: residual_display.clone(),
                        cofactors: vec![format!(
                            "mod_{}^{} = {}",
                            obs.prime, obs.exponent, obs.modulus
                        )],
                        verified: true,
                    };
                    return refuted_system(checks, residual_display, Some(wit));
                }
                return undetermined_system(
                    checks,
                    residual_display,
                    SilenceReason::NonLinearRationalOrIntegerExistence {
                        point_domain: PointDomain::IntegerPoints,
                        detail: "no integer point making invertibles units (|g|=1) verified"
                            .to_owned(),
                    },
                );
            };
            let assignments = param_vars
                .vars()
                .iter()
                .zip(&pt)
                .map(|(n, v)| (n.clone(), v.to_string()))
                .collect();
            checks.push(ApplicabilityCheck::passed(
                "smith_normal_form_solution_verified",
                MathClause::G141D4,
            ));
            SystemSolveOutcome {
                verdict: Verdict::Established,
                checks,
                residual_display,
                empty_witness: None,
                witness: Some(ParamWitness::ZPoint {
                    point: pt,
                    assignments,
                }),
            }
        }
        Ok(_) => undetermined_system(
            checks,
            residual_display,
            SilenceReason::ApplicabilityConditionNotMet {
                condition: "smith_normal_form_verification".to_owned(),
                detail: "Smith normal form verification failed".to_owned(),
            },
        ),
        Err(e) => undetermined_system(checks, residual_display, map_algebra_silence(e)),
    }
}
