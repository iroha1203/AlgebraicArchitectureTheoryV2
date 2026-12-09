//! Z アフィン（Smith 標準形）および F_p 有限全列挙のドメイン特化ソルバ（G-141 D4）。

use crate::algebra::{
    AffineSolutionZ, ExprBindings, FpAlgebraicOutcome, FpElem, Poly, Rat, VarOrder,
    quotient_membership_locus_fp, rabinowitsch_solve, solve_affine_z, solve_fp_algebraic,
    try_prime_power_refutation_z,
};
use crate::ir::change::{EvalCondition, PointDomain};
use crate::ir::provenance::MathClause;
use crate::ir::result::{ApplicabilityCheck, EmptyWitness, SilenceReason, SolverOutcome};
use crate::ir::term::PolyExpr;
use crate::ir::validate::CheckedShigureTask;
use crate::solver::common_solve::{
    collect_eval_and_extra, decide_fp_quotient_exact, extract_obligation_ambient_eqs, lift_z_to_q,
};
use crate::solver::context::{SolveCtx, display_polys};
use crate::solver::preservation::{PreservationObligation, map_algebra_silence};
use crate::solver::restore::{
    find_witness_point_z, polys_to_affine_system_z, restore_and_reeval_fp, restore_and_reeval_z,
};
use num_bigint::{BigInt, BigUint};

pub(crate) fn solve_affine_direct_z(
    task: &CheckedShigureTask,
    eval_cond: Option<&EvalCondition>,
    eqs_z: &[Poly<BigInt>],
    invs_z: &[Poly<BigInt>],
    param_vars: &VarOrder,
    mut ctx: SolveCtx,
) -> SolverOutcome {
    let residual_display = display_polys(eqs_z, param_vars);
    let (mat, rhs) = match polys_to_affine_system_z(eqs_z, param_vars.len()) {
        Ok(sys) => sys,
        Err(reason) => return ctx.undetermined(residual_display, reason),
    };
    match solve_affine_z(&mat, &rhs, param_vars.len()) {
        Ok(AffineSolutionZ::Inconsistent { verified: true, .. }) => {
            ctx.checks.push(ApplicabilityCheck::passed(
                "smith_normal_form_inconsistency_verified",
                MathClause::G141D4,
            ));
            ctx.refuted(residual_display, None)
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
                    Err(reason) => return ctx.undetermined(residual_display, reason),
                }
            };
            let Some(pt) = chosen else {
                // 自由変数 0（唯一解が不成立）または代数閉包上で空（1 in I）なら確実に Refuted。
                let eqs_q: Vec<Poly<Rat>> = eqs_z.iter().map(lift_z_to_q).collect();
                let invs_q: Vec<Poly<Rat>> = invs_z.iter().map(lift_z_to_q).collect();
                match rabinowitsch_solve(&eqs_q, &invs_q, param_vars) {
                    Ok(rab) if rab.is_empty_over_closure => {
                        ctx.checks.push(ApplicabilityCheck::passed(
                            "rabinowitsch_emptiness_verified",
                            MathClause::G141D5,
                        ));
                        return ctx.refuted(residual_display, rab.empty_witness);
                    }
                    Err(e)
                        if matches!(
                            e,
                            crate::algebra::poly::AlgebraError::ResourceLimitExceeded { .. }
                                | crate::algebra::poly::AlgebraError::Cancelled { .. }
                        ) =>
                    {
                        let reason = map_algebra_silence(e);
                        ctx.checks.push(ApplicabilityCheck::failed(
                            "integer_open_witness_verified",
                            MathClause::G141D4,
                            reason.code(),
                        ));
                        return ctx.undetermined(residual_display, reason);
                    }
                    _ => {}
                }
                if kernel_basis.is_empty() {
                    ctx.checks.push(ApplicabilityCheck::passed(
                        "unique_integer_point_violates_open_condition",
                        MathClause::G141D4,
                    ));
                    return ctx.refuted(residual_display, None);
                }
                let limits = crate::limits::active_limits();
                if let Ok(Some(obs)) =
                    try_prime_power_refutation_z(eqs_z, invs_z, param_vars.len(), &limits)
                    && obs.verified
                {
                    ctx.checks.push(ApplicabilityCheck::passed(
                        "hensel_local_obstruction_verified",
                        MathClause::AatAppCLemCDot12,
                    ));
                    return ctx.refuted(
                        residual_display,
                        Some(EmptyWitness {
                            generators: vec![format!(
                                "mod_{}^{} = {}",
                                obs.prime, obs.exponent, obs.modulus
                            )],
                            cofactors: vec![],
                            verified: true,
                        }),
                    );
                }
                let reason = SilenceReason::NonLinearRationalOrIntegerExistence {
                    point_domain: PointDomain::IntegerPoints,
                    detail: "no concrete integer point making invertible expressions units in Z (|g| = 1) was verified within deterministic witness search".to_owned(),
                };
                ctx.checks.push(ApplicabilityCheck::failed(
                    "integer_open_witness_verified",
                    MathClause::G141D4,
                    reason.code(),
                ));
                return ctx.undetermined(residual_display, reason);
            };
            match restore_and_reeval_z(task.pair(), eval_cond, param_vars, &pt) {
                Ok(artifact) if artifact.reeval.matched => {
                    ctx.checks.push(ApplicabilityCheck::passed(
                        "smith_normal_form_solution_verified",
                        MathClause::G141D4,
                    ));
                    ctx.established(residual_display, Some(artifact), None)
                }
                Ok(artifact) => ctx.undetermined(
                    residual_display,
                    SilenceReason::ApplicabilityConditionNotMet {
                        condition: "restored_model_reevaluation_matched".to_owned(),
                        detail: artifact.reeval.detail,
                    },
                ),
                Err(reason) => ctx.undetermined(residual_display, reason),
            }
        }
        Ok(_) => ctx.undetermined(
            residual_display,
            SilenceReason::ApplicabilityConditionNotMet {
                condition: "smith_normal_form_verification".to_owned(),
                detail: "Smith normal form result failed independent verification".to_owned(),
            },
        ),
        Err(e) => ctx.undetermined(residual_display, map_algebra_silence(e)),
    }
}

pub(crate) fn solve_over_fp(
    task: &CheckedShigureTask,
    obligations: &[PreservationObligation],
    eval_cond: Option<&EvalCondition>,
    param_vars: &VarOrder,
    modulus: &BigUint,
    mut ctx: SolveCtx,
) -> SolverOutcome {
    if ctx.point_domain != PointDomain::FiniteFieldPoints(modulus.clone()) {
        let reason = SilenceReason::ApplicabilityConditionNotMet {
            condition: "universal_ring_solution_space_out_of_scope".to_owned(),
            detail: format!(
                "point domain `{}` cannot be decided by Fp({modulus})-point enumeration alone",
                ctx.point_domain
            ),
        };
        ctx.checks.push(ApplicabilityCheck::failed(
            "fp_point_domain_exact",
            MathClause::G141D4,
            reason.code(),
        ));
        return ctx.undetermined(vec![], reason);
    }
    let limits = crate::limits::active_limits();
    let zero_fp = match crate::algebra::FpElem::try_zero(modulus.clone()) {
        Ok(z) => z,
        Err(e) => {
            let reason = SilenceReason::from_algebra_with(e, |_| {
                SilenceReason::UnsupportedCoeffRing {
                    domain: crate::ir::term::CoeffDomain::Fp(modulus.clone()),
                    detail: format!("modulus `{modulus}` is not prime"),
                }
            });
            return ctx.undetermined(vec![], reason);
        }
    };
    let eval_refs: Vec<&EvalCondition> = eval_cond.into_iter().collect();
    let (all_eqs, strata) = match collect_fp_strata(
        obligations,
        &[],
        &eval_refs,
        param_vars,
        modulus,
        &zero_fp,
        &limits,
        &mut ctx.checks,
    ) {
        Ok(pair) => pair,
        Err(reason) => return ctx.undetermined(vec![], reason),
    };
    let residual_display = display_polys(&all_eqs, param_vars);
    let mut ref_witness = None;
    for (s_eqs, s_invs) in &strata {
        match solve_fp_algebraic(s_eqs, s_invs, param_vars, modulus, 1, &limits) {
            Ok(FpAlgebraicOutcome::Solutions(sols)) if !sols.is_empty() => {
                ctx.checks.push(ApplicabilityCheck::passed(
                    "fp_algebraic_solver_complete",
                    MathClause::G141D4,
                ));
                match restore_and_reeval_fp(task.pair(), eval_cond, param_vars, &sols[0], modulus) {
                    Ok(artifact) if artifact.reeval.matched => {
                        return ctx.established(residual_display, Some(artifact), None);
                    }
                    Ok(artifact) => {
                        return ctx.undetermined(
                            residual_display,
                            SilenceReason::ApplicabilityConditionNotMet {
                                condition: "restored_model_reevaluation_matched".to_owned(),
                                detail: artifact.reeval.detail,
                            },
                        );
                    }
                    Err(reason) => return ctx.undetermined(residual_display, reason),
                }
            }
            Ok(FpAlgebraicOutcome::Solutions(_)) => {}
            Ok(FpAlgebraicOutcome::Empty { witness }) => {
                if ref_witness.is_none() {
                    ref_witness = witness;
                }
            }
            Err(reason) => return ctx.undetermined(residual_display, reason),
        }
    }
    ctx.checks.push(ApplicabilityCheck::passed(
        "fp_algebraic_solver_complete",
        MathClause::G141D4,
    ));
    ctx.refuted(residual_display, ref_witness)
}

pub(crate) type FpStrataPair = (
    Vec<Poly<FpElem>>,
    Vec<(Vec<Poly<FpElem>>, Vec<Poly<FpElem>>)>,
);

#[allow(clippy::too_many_arguments)]
pub(crate) fn collect_fp_strata(
    obligations: &[PreservationObligation],
    extra_param_eqs: &[PolyExpr],
    eval_conds: &[&EvalCondition],
    param_vars: &VarOrder,
    modulus: &BigUint,
    fp_zero: &FpElem,
    limits: &crate::limits::ShigureLimits,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<FpStrataPair, SilenceReason> {
    let param_bind = ExprBindings::params_only(param_vars);
    let mut ambient_eqs = Vec::new();
    let mut quotient_groups = Vec::new();
    for ob in obligations {
        if !ob.source_laws.is_empty() {
            if param_vars.is_empty() {
                match decide_fp_quotient_exact(ob, modulus)? {
                    Some(true) => continue,
                    Some(false) => {
                        ambient_eqs.push(Poly::one(0, fp_zero.clone()));
                        continue;
                    }
                    None => {
                        let reason = SilenceReason::QuotientIdealOutOfScope {
                            detail: "nonlinear multi-generator quotient state-law membership over F_p is out of scope".to_owned(),
                        };
                        checks.push(ApplicabilityCheck::failed(
                            "fp_quotient_out_of_scope",
                            MathClause::G141D4,
                            reason.code(),
                        ));
                        return Err(reason);
                    }
                }
            }
            let (_, ob_bind) =
                ExprBindings::from_slices(&ob.state_vars, &ob.arg_vars, param_vars.vars())
                    .map_err(map_algebra_silence)?;
            let target_p =
                Poly::from_expr_fp(&ob.target, &ob_bind, modulus).map_err(map_algebra_silence)?;
            if target_p.is_zero() {
                continue;
            }
            let mut src_polys = Vec::new();
            for l in &ob.source_laws {
                let p = Poly::from_expr_fp(l, &ob_bind, modulus).map_err(map_algebra_silence)?;
                if !p.is_zero() {
                    src_polys.push(p);
                }
            }
            let sa = ob.state_vars.len() + ob.arg_vars.len();
            match quotient_membership_locus_fp(
                &target_p, &src_polys, sa, param_vars, fp_zero, limits,
            ) {
                Ok(grp) => quotient_groups.push(grp),
                Err(reason) => {
                    checks.push(ApplicabilityCheck::failed(
                        "fp_quotient_out_of_scope",
                        MathClause::G141D4,
                        reason.code(),
                    ));
                    return Err(reason);
                }
            }
            continue;
        }
        extract_obligation_ambient_eqs(
            ob,
            param_vars,
            |e, b| Poly::from_expr_fp(e, b, modulus),
            &mut ambient_eqs,
        )?;
    }

    let (ex_eqs, invs_fp) =
        collect_eval_and_extra(extra_param_eqs, eval_conds, &param_bind, |e, b| {
            Poly::from_expr_fp(e, b, modulus)
        })?;
    ambient_eqs.extend(ex_eqs);
    let mut strata = vec![(ambient_eqs.clone(), invs_fp)];
    for grp in quotient_groups {
        if grp.is_empty() {
            strata.clear();
            break;
        }
        let mut next = Vec::new();
        for (cur_eqs, cur_invs) in &strata {
            for s in &grp {
                if next.len() >= limits.max_quotient_branches {
                    return Err(SilenceReason::ResourceLimitExceeded {
                        limit_name: "max_quotient_branches".to_owned(),
                        limit: limits.max_quotient_branches as u64,
                        observed: next.len().saturating_add(1) as u64,
                        detail: "Fp quotient branch intersection exceeded max_quotient_branches"
                            .to_owned(),
                    });
                }
                let mut eqs = cur_eqs.clone();
                eqs.extend(s.equations.iter().cloned());
                let mut invs = cur_invs.clone();
                invs.extend(s.invertibles.iter().cloned());
                next.push((eqs, invs));
            }
        }
        strata = next;
    }
    Ok((ambient_eqs, strata))
}
