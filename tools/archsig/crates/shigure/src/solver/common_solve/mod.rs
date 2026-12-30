//! Phase 2（図式補完・一段変更経路・合法状態移送）で共有する多項式系解法と Z 商環単位ピボット判定。

mod fp_solve;
mod z_solve;

pub(crate) use fp_solve::decide_fp_quotient_exact;
use fp_solve::solve_fp_system;
use z_solve::solve_z_system;
#[cfg(test)]
pub(crate) use z_solve::try_decide_unit_z_quotients;
pub(crate) use z_solve::{decide_z_quotient_unit_safe, solve_affine_or_nonlinear_z};

use crate::algebra::{
    AlgebraError, ExprBindings, FpElem, Monomial, Poly, Rat, RingCoeff, VarOrder,
};
use crate::ir::change::{EvalCondition, PointDomain};
use crate::ir::provenance::MathClause;
use crate::ir::result::{ApplicabilityCheck, EmptyWitness, SilenceReason, Verdict};
use crate::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use crate::solver::common_solve_q::solve_q_system;
use crate::solver::preservation::{
    PreservationObligation, extract_ambient_param_coeffs, map_algebra_silence,
};
use crate::solver::restore::ExtractedSubstitutionQ;
use num_bigint::{BigInt, BigUint};
use num_traits::One;
use std::collections::BTreeMap;

/// 多項式系を解いて得られた具体点・アフィン代入 witness。
#[derive(Clone, Debug)]
pub(crate) enum ParamWitness {
    QSubst {
        subst: ExtractedSubstitutionQ,
    },
    QPoint {
        point: Vec<Rat>,
        assignments: BTreeMap<String, String>,
    },
    ZPoint {
        point: Vec<BigInt>,
        assignments: BTreeMap<String, String>,
    },
    FpPoint {
        point: Vec<FpElem>,
        modulus: BigUint,
        assignments: BTreeMap<String, String>,
    },
}

impl ParamWitness {
    pub fn to_param_subst(&self, param_vars: &VarOrder) -> BTreeMap<String, PolyExpr> {
        match self {
            ParamWitness::QSubst { subst } => subst.param_subst.clone(),
            ParamWitness::QPoint { point, .. } => param_vars
                .vars()
                .iter()
                .zip(point)
                .map(|(n, r)| (n.clone(), rat_expr(r)))
                .collect(),
            ParamWitness::ZPoint { point, .. } => param_vars
                .vars()
                .iter()
                .zip(point)
                .map(|(n, z)| (n.clone(), PolyExpr::Const(ScalarLit::Z(z.clone()))))
                .collect(),
            ParamWitness::FpPoint { point, .. } => param_vars
                .vars()
                .iter()
                .zip(point)
                .map(|(n, f)| {
                    (
                        n.clone(),
                        PolyExpr::Const(ScalarLit::Fp {
                            value: f.value().clone(),
                            modulus: f.modulus().clone(),
                        }),
                    )
                })
                .collect(),
        }
    }

    pub fn display_assignments(&self) -> BTreeMap<String, String> {
        match self {
            ParamWitness::QSubst { subst } => subst.display_assignments.clone(),
            ParamWitness::QPoint { assignments, .. }
            | ParamWitness::ZPoint { assignments, .. }
            | ParamWitness::FpPoint { assignments, .. } => assignments.clone(),
        }
    }

    pub fn unassigned_parameters(&self) -> Vec<String> {
        match self {
            ParamWitness::QSubst { subst } => subst.unassigned_parameters.clone(),
            _ => vec![],
        }
    }

    pub fn free_parameters(&self) -> Vec<String> {
        match self {
            ParamWitness::QSubst { subst } => subst.free_parameters.clone(),
            _ => vec![],
        }
    }

    pub fn remaining_nonlinear(&self) -> &[Poly<Rat>] {
        match self {
            ParamWitness::QSubst { subst } => &subst.remaining_nonlinear,
            _ => &[],
        }
    }
}

pub(crate) fn rat_expr(r: &Rat) -> PolyExpr {
    if r.den().is_one() {
        PolyExpr::Const(ScalarLit::Z(r.num().clone()))
    } else {
        PolyExpr::Const(ScalarLit::Q {
            num: r.num().clone(),
            den: r.den().clone(),
        })
    }
}

/// Phase 2 共通ソルバの出力。
pub(crate) struct SystemSolveOutcome {
    pub verdict: Verdict,
    pub checks: Vec<ApplicabilityCheck>,
    pub residual_display: Vec<String>,
    pub empty_witness: Option<EmptyWitness>,
    pub witness: Option<ParamWitness>,
}

/// 複数の `EvalCondition` 間の `point_domain` 一致を検査し、既定の `PointDomain` を決める。
pub(crate) fn resolve_consistent_point_domain(
    coeff_domain: &CoeffDomain,
    eval_conds: &[&EvalCondition],
) -> Result<PointDomain, SilenceReason> {
    if let Some(first) = eval_conds.first() {
        for other in &eval_conds[1..] {
            if other.point_domain != first.point_domain {
                return Err(SilenceReason::ApplicabilityConditionNotMet {
                    condition: "consistent_point_domain".to_owned(),
                    detail: format!(
                        "conflicting point domains `{}` and `{}`",
                        first.point_domain, other.point_domain
                    ),
                });
            }
        }
        return Ok(first.point_domain.clone());
    }
    Ok(match coeff_domain {
        CoeffDomain::Q | CoeffDomain::Z => PointDomain::AlgebraicClosure,
        CoeffDomain::Fp(p) => PointDomain::FiniteFieldPoints(p.clone()),
    })
}

pub(crate) fn undetermined_system(
    checks: Vec<ApplicabilityCheck>,
    residual_display: Vec<String>,
    reason: SilenceReason,
) -> SystemSolveOutcome {
    SystemSolveOutcome {
        verdict: Verdict::Undetermined(reason),
        checks,
        residual_display,
        empty_witness: None,
        witness: None,
    }
}

pub(crate) fn refuted_system(
    checks: Vec<ApplicabilityCheck>,
    residual_display: Vec<String>,
    empty_witness: Option<EmptyWitness>,
) -> SystemSolveOutcome {
    SystemSolveOutcome {
        verdict: Verdict::Refuted,
        checks,
        residual_display,
        empty_witness,
        witness: None,
    }
}

pub(crate) type PolyPair<C> = (Vec<Poly<C>>, Vec<Poly<C>>);

pub(crate) fn collect_eval_and_extra<C: RingCoeff, F>(
    extra: &[PolyExpr],
    eval_conds: &[&EvalCondition],
    param_bind: &ExprBindings,
    convert: F,
) -> Result<PolyPair<C>, SilenceReason>
where
    F: Fn(&PolyExpr, &ExprBindings) -> Result<Poly<C>, crate::algebra::AlgebraError>,
{
    let mut eqs = Vec::new();
    let mut invs = Vec::new();
    for ex in extra {
        let p = convert(ex, param_bind).map_err(map_algebra_silence)?;
        if !p.is_zero() {
            eqs.push(p);
        }
    }
    for cond in eval_conds {
        for eq in &cond.equations {
            let p = convert(&eq.expr, param_bind).map_err(map_algebra_silence)?;
            if !p.is_zero() {
                eqs.push(p);
            }
        }
        for inv in &cond.invertibles {
            invs.push(convert(&inv.expr, param_bind).map_err(map_algebra_silence)?);
        }
    }
    Ok((eqs, invs))
}

/// 任意の数の保存義務・追加パラメータ等式・複数の評価条件を統一的に解く。
pub(crate) fn solve_obligations_and_evals(
    obligations: &[PreservationObligation],
    extra_param_eqs: &[PolyExpr],
    eval_conds: &[&EvalCondition],
    coeff_domain: &CoeffDomain,
    point_domain: &PointDomain,
    param_vars: &VarOrder,
) -> SystemSolveOutcome {
    let mut checks = Vec::new();
    let param_bind = ExprBindings::params_only(param_vars);

    for cond in eval_conds {
        for item in &cond.evaluations {
            let err = match coeff_domain {
                CoeffDomain::Q => Poly::from_expr_q(&item.expr, &param_bind).err(),
                CoeffDomain::Z
                    if !matches!(
                        point_domain,
                        PointDomain::IntegerPoints | PointDomain::UniversalRing
                    ) =>
                {
                    Poly::from_expr_q(&item.expr, &param_bind).err()
                }
                CoeffDomain::Z => Poly::from_expr_z(&item.expr, &param_bind).err(),
                CoeffDomain::Fp(m) => Poly::from_expr_fp(&item.expr, &param_bind, m).err(),
            };
            if let Some(e) = err {
                let reason = map_algebra_silence(e);
                checks.push(ApplicabilityCheck::failed(
                    "evaluation_map_well_formed",
                    MathClause::G140E1E2,
                    reason.code(),
                ));
                return undetermined_system(checks, vec![], reason);
            }
        }
    }

    match coeff_domain {
        CoeffDomain::Fp(modulus) => solve_fp_system(
            obligations,
            extra_param_eqs,
            eval_conds,
            modulus,
            point_domain,
            param_vars,
            checks,
        ),
        CoeffDomain::Z => solve_z_system(
            obligations,
            extra_param_eqs,
            eval_conds,
            point_domain,
            param_vars,
            checks,
        ),
        CoeffDomain::Q => solve_q_system(
            obligations,
            extra_param_eqs,
            eval_conds,
            point_domain,
            param_vars,
            false,
            checks,
        ),
    }
}

pub(super) fn eliminate_unit_affine_laws<C: RingCoeff>(
    num_vars: usize,
    cur_target: &mut Poly<C>,
    cur_laws: &mut Vec<Poly<C>>,
    unit_neg_inv: impl Fn(&C) -> Option<C>,
) -> Result<(), SilenceReason> {
    let mut changed = true;
    while changed && !cur_laws.is_empty() {
        changed = false;
        let found = cur_laws.iter().enumerate().find_map(|(idx, law)| {
            if !law.is_affine() {
                return None;
            }
            (0..num_vars).find_map(|v| {
                let c = affine_linear_coeff(law, v)?;
                let neg_inv = unit_neg_inv(&c)?;
                let mut rhs = Poly::zero(num_vars, law.zero_coeff().clone());
                for (m, coeff) in law.terms() {
                    if m.exps()[v] == 0 {
                        rhs.add_term(m.clone(), neg_inv.mul_ref(coeff));
                    }
                }
                Some((idx, v, rhs))
            })
        });
        if let Some((idx, v, rhs)) = found {
            changed = true;
            cur_laws.remove(idx);
            *cur_target = substitute_single_var(cur_target, v, &rhs)?;
            let mut next = Vec::with_capacity(cur_laws.len());
            for l in cur_laws.drain(..) {
                let sl = substitute_single_var(&l, v, &rhs)?;
                if !sl.is_zero() {
                    next.push(sl);
                }
            }
            *cur_laws = next;
        }
    }
    Ok(())
}

pub(crate) fn extract_obligation_ambient_eqs<C: RingCoeff>(
    ob: &PreservationObligation,
    param_vars: &VarOrder,
    parse_expr: impl FnOnce(&PolyExpr, &ExprBindings) -> Result<Poly<C>, AlgebraError>,
    out: &mut Vec<Poly<C>>,
) -> Result<(), SilenceReason> {
    let Ok((_, ob_bind)) =
        ExprBindings::from_slices(&ob.state_vars, &ob.arg_vars, param_vars.vars())
    else {
        return Err(SilenceReason::ApplicabilityConditionNotMet {
            condition: "binding_well_formed".to_owned(),
            detail: "failed to construct bindings".to_owned(),
        });
    };
    let p = parse_expr(&ob.target, &ob_bind).map_err(map_algebra_silence)?;
    let sa = ob.state_vars.len() + ob.arg_vars.len();
    out.extend(
        extract_ambient_param_coeffs(&p, sa, param_vars.len())
            .into_iter()
            .filter(|c| !c.is_zero()),
    );
    Ok(())
}

fn affine_linear_coeff<C: RingCoeff>(poly: &Poly<C>, var: usize) -> Option<C> {
    poly.terms()
        .iter()
        .find(|(m, _)| m.total_degree() == 1 && m.exps()[var] == 1)
        .map(|(_, c)| c.clone())
}

fn substitute_single_var<C: RingCoeff>(
    poly: &Poly<C>,
    var: usize,
    rhs: &Poly<C>,
) -> Result<Poly<C>, SilenceReason> {
    let mut acc = Poly::zero(poly.num_vars(), poly.zero_coeff().clone());
    for (mono, coeff) in poly.terms() {
        let mut exps = mono.exps().to_vec();
        let power = exps[var];
        exps[var] = 0;
        let mut term = Poly::zero(poly.num_vars(), poly.zero_coeff().clone());
        term.add_term(Monomial::from_exps(exps), coeff.clone());
        for _ in 0..power {
            term = term.checked_mul(rhs).map_err(map_algebra_silence)?;
        }
        acc = acc.add(&term);
    }
    Ok(acc)
}

pub(crate) fn lift_z_to_q(poly: &Poly<BigInt>) -> Poly<Rat> {
    poly.to_rat_poly()
}
