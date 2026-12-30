//! 有限体 `Fp` 上の多項式系解法・商環所属判定・層分解。

use super::{
    ParamWitness, SystemSolveOutcome, collect_eval_and_extra, eliminate_unit_affine_laws,
    extract_obligation_ambient_eqs, refuted_system, undetermined_system,
};
use crate::algebra::{
    ExprBindings, FpAlgebraicOutcome, FpElem, Poly, VarOrder, decide_fp_ideal_membership,
    quotient_membership_locus_fp, solve_fp_algebraic,
};
use crate::ir::change::{EvalCondition, PointDomain};
use crate::ir::provenance::MathClause;
use crate::ir::result::{ApplicabilityCheck, SilenceReason, Verdict};
use crate::ir::term::PolyExpr;
use crate::solver::context::display_polys;
use crate::solver::preservation::{PreservationObligation, map_algebra_silence};
use num_bigint::BigUint;

pub(super) fn solve_fp_system(
    obligations: &[PreservationObligation],
    extra_param_eqs: &[PolyExpr],
    eval_conds: &[&EvalCondition],
    modulus: &BigUint,
    point_domain: &PointDomain,
    param_vars: &VarOrder,
    mut checks: Vec<ApplicabilityCheck>,
) -> SystemSolveOutcome {
    if *point_domain != PointDomain::FiniteFieldPoints(modulus.clone()) {
        let reason = SilenceReason::ApplicabilityConditionNotMet {
            condition: "point_domain_matches_coeff_domain".to_owned(),
            detail: format!("point domain `{point_domain}` cannot be decided over Fp({modulus})"),
        };
        checks.push(ApplicabilityCheck::failed(
            "fp_point_domain_exact",
            MathClause::G141D4,
            reason.code(),
        ));
        return undetermined_system(checks, vec![], reason);
    }

    let fp_zero = match FpElem::try_zero(modulus.clone()) {
        Ok(z) => z,
        Err(e) => {
            return undetermined_system(
                checks,
                vec![],
                SilenceReason::from_algebra_with(e, |_| {
                    SilenceReason::ApplicabilityConditionNotMet {
                        condition: "valid_fp_modulus".to_owned(),
                        detail: format!("modulus {modulus} is below 2"),
                    }
                }),
            );
        }
    };
    let limits = crate::limits::active_limits();
    let (ambient_eqs, strata) = match collect_fp_strata(
        &FpStrataInput {
            obligations,
            extra_param_eqs,
            eval_conds,
            param_vars,
            modulus,
            fp_zero: &fp_zero,
            limits: &limits,
        },
        &mut checks,
    ) {
        Ok(pair) => pair,
        Err(reason) => return undetermined_system(checks, vec![], reason),
    };

    let residual_display = display_polys(&ambient_eqs, param_vars);
    let mut ref_witness = None;
    for (s_eqs, s_invs) in &strata {
        match solve_fp_algebraic(s_eqs, s_invs, param_vars, modulus, 1, &limits) {
            Ok(FpAlgebraicOutcome::Solutions(sols)) if !sols.is_empty() => {
                let first = &sols[0];
                checks.push(ApplicabilityCheck::passed(
                    "fp_algebraic_solver_complete",
                    MathClause::G141D4,
                ));
                let assignments = param_vars
                    .vars()
                    .iter()
                    .zip(first)
                    .map(|(n, v)| (n.clone(), v.value().to_string()))
                    .collect();
                return SystemSolveOutcome {
                    verdict: Verdict::Established,
                    checks,
                    residual_display,
                    empty_witness: None,
                    witness: Some(ParamWitness::FpPoint {
                        point: first.clone(),
                        modulus: modulus.clone(),
                        assignments,
                    }),
                };
            }
            Ok(FpAlgebraicOutcome::Solutions(_)) => {}
            Ok(FpAlgebraicOutcome::Empty { witness }) => {
                if ref_witness.is_none() {
                    ref_witness = witness;
                }
            }
            Err(reason) => return undetermined_system(checks, residual_display, reason),
        }
    }
    checks.push(ApplicabilityCheck::passed(
        "fp_algebraic_solver_complete",
        MathClause::G141D4,
    ));
    refuted_system(checks, residual_display, ref_witness)
}

/// 0 パラメータの `Fp` 商環所属義務 `target in (source_laws)` を
/// 線形ピボット消去と Grevlex 多変数除算で厳密判定する（単元非判定の多生成元非線形系は `Ok(None)` で沈黙）。
pub(crate) fn decide_fp_quotient_exact(
    ob: &PreservationObligation,
    modulus: &BigUint,
) -> Result<Option<bool>, SilenceReason> {
    let n = ob.state_vars.len() + ob.arg_vars.len();
    let (_, bindings) = ExprBindings::from_slices(&ob.state_vars, &ob.arg_vars, &[])
        .map_err(map_algebra_silence)?;
    let mut cur_target =
        Poly::from_expr_fp(&ob.target, &bindings, modulus).map_err(map_algebra_silence)?;
    let mut cur_laws: Vec<Poly<FpElem>> = Vec::with_capacity(ob.source_laws.len());
    for l in &ob.source_laws {
        let p = Poly::from_expr_fp(l, &bindings, modulus).map_err(map_algebra_silence)?;
        if !p.is_zero() {
            cur_laws.push(p);
        }
    }
    if cur_laws
        .iter()
        .any(|l| l.is_constant() && l.constant_value().inv().is_some())
    {
        return Ok(Some(true));
    }

    eliminate_unit_affine_laws(n, &mut cur_target, &mut cur_laws, |c| {
        c.inv().map(|inv| inv.neg_elem())
    })?;

    if cur_laws
        .iter()
        .any(|l| l.is_constant() && l.constant_value().inv().is_some())
    {
        return Ok(Some(true));
    }
    if cur_laws.is_empty() {
        return Ok(Some(cur_target.is_zero()));
    }
    if cur_target.is_zero() {
        return Ok(Some(true));
    }

    let var_names: Vec<String> = ob.state_vars.iter().chain(&ob.arg_vars).cloned().collect();
    let var_order = VarOrder::new(var_names).map_err(map_algebra_silence)?;
    let limits = crate::limits::active_limits();
    let zero_fp = cur_target.zero_coeff().clone();
    decide_fp_ideal_membership(&cur_target, &cur_laws, &var_order, &zero_fp, &limits).map(Some)
}

pub(crate) type FpStrataPair = (
    Vec<Poly<FpElem>>,
    Vec<(Vec<Poly<FpElem>>, Vec<Poly<FpElem>>)>,
);

pub(crate) struct FpStrataInput<'a> {
    pub(crate) obligations: &'a [PreservationObligation],
    pub(crate) extra_param_eqs: &'a [PolyExpr],
    pub(crate) eval_conds: &'a [&'a EvalCondition],
    pub(crate) param_vars: &'a VarOrder,
    pub(crate) modulus: &'a BigUint,
    pub(crate) fp_zero: &'a FpElem,
    pub(crate) limits: &'a crate::limits::ShigureLimits,
}

pub(crate) fn collect_fp_strata(
    input: &FpStrataInput<'_>,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<FpStrataPair, SilenceReason> {
    let FpStrataInput {
        obligations,
        extra_param_eqs,
        eval_conds,
        param_vars,
        modulus,
        fp_zero,
        limits,
    } = *input;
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
