//! 多項式スキーム実現ファイバーの列挙および記号 witness 構成。

use super::family_eval::{
    EnumRealization, RealizationFiberEnum, ScalarVal, build_assignment_map,
    scalar_from_rat_in_domain, univariate_rational_roots,
};
use crate::algebra::{
    AffineSolutionQ, AffineSolutionZ, AlgebraError, ExprBindings, FpElem, GroebnerBasis,
    LocallyClosedStratum, MonomialOrder, Poly, Rat, VarOrder, rabinowitsch_solve, solve_affine_q,
    solve_affine_z,
};
use crate::ir::change::{NamedPoly, PointDomain};
use crate::ir::provenance::SourceRef;
use crate::ir::result::{EmptyWitness, SilenceReason};
use crate::ir::result::family_robustness::RealizationWitness;
use crate::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use crate::solver::chevalley_sections::pick_rational_point_in_stratum;
use crate::solver::context::{clear_denominators_to_z, display_polys};
use crate::solver::preservation::map_algebra_silence;
use crate::solver::restore::{find_witness_point_q, polys_to_affine_system_q};
use num_traits::{One, Signed};
use std::collections::BTreeMap;

pub(crate) struct SchemeEnumInput<'a> {
    pub var_names: &'a [String],
    pub vars: &'a VarOrder,
    pub equations: &'a [NamedPoly],
    pub invertibles: &'a [NamedPoly],
    pub reading_q: &'a [PolyExpr],
    pub base_value: &'a [ScalarLit],
    pub domain: &'a CoeffDomain,
    pub point_domain: &'a PointDomain,
    pub is_raw_candidate: bool,
    pub origin: &'a SourceRef,
    pub max_points: usize,
    pub limit_name: &'static str,
}

pub(crate) fn enumerate_scheme_realizations(
    input: SchemeEnumInput<'_>,
) -> Result<(RealizationFiberEnum, Option<EmptyWitness>), SilenceReason> {
    let SchemeEnumInput {
        var_names: u_names,
        vars: u_vars,
        equations,
        invertibles,
        reading_q,
        base_value,
        domain,
        point_domain,
        is_raw_candidate,
        origin,
        max_points,
        limit_name,
    } = input;

    if *point_domain == PointDomain::UniversalRing {
        return Err(SilenceReason::UniversalRingOutOfScope {
            detail: "point fiber enumeration does not evaluate over UniversalRing; use algebraic_closure, rational_points, integer_points, or finite_field_points".to_owned(),
        });
    }
    let bind = ExprBindings::params_only(u_vars);
    let mut eq_exprs: Vec<PolyExpr> = equations.iter().map(|e| e.expr.clone()).collect();
    for (q_expr, b_lit) in reading_q.iter().zip(base_value) {
        eq_exprs.push(PolyExpr::diff(
            q_expr.clone(),
            PolyExpr::Const(b_lit.clone()),
        ));
    }
    let inv_exprs: Vec<PolyExpr> = invertibles.iter().map(|i| i.expr.clone()).collect();

    if let CoeffDomain::Fp(p) = domain {
        let eqs: Vec<Poly<FpElem>> = eq_exprs
            .iter()
            .map(|e| Poly::from_expr_fp(e, &bind, p))
            .collect::<Result<_, _>>()
            .map_err(map_algebra_silence)?;
        let invs: Vec<Poly<FpElem>> = inv_exprs
            .iter()
            .map(|e| Poly::from_expr_fp(e, &bind, p))
            .collect::<Result<_, _>>()
            .map_err(map_algebra_silence)?;
        let sol = crate::algebra::linear::solve_fp_enumeration_with_limit_name(
            &eqs,
            &invs,
            u_names.len(),
            p,
            max_points,
            limit_name,
        )?;
        if sol.solutions.len() > max_points {
            return Err(SilenceReason::ResourceLimitExceeded {
                limit_name: limit_name.to_owned(),
                limit: max_points as u64,
                observed: sol.solutions.len() as u64,
                detail: format!(
                    "Fp({p}) realization count {} exceeds limit ({max_points})",
                    sol.solutions.len()
                ),
            });
        }
        let members = sol
            .solutions
            .into_iter()
            .map(|pt| {
                let vals: Vec<ScalarVal> = pt.into_iter().map(ScalarVal::Fp).collect();
                let assignments = build_assignment_map(u_names, &vals);
                EnumRealization {
                    member_id: None,
                    values: vals,
                    assignments,
                    is_raw_candidate,
                    origin: origin.clone(),
                    presentation: None,
                }
            })
            .collect();
        return Ok((RealizationFiberEnum::Finite(members), None));
    }

    let eqs_q: Vec<Poly<Rat>> = eq_exprs
        .iter()
        .map(|e| Poly::from_expr_q(e, &bind))
        .collect::<Result<_, _>>()
        .map_err(map_algebra_silence)?;
    let invs_q: Vec<Poly<Rat>> = inv_exprs
        .iter()
        .map(|e| Poly::from_expr_q(e, &bind))
        .collect::<Result<_, _>>()
        .map_err(map_algebra_silence)?;

    let rab = rabinowitsch_solve(&eqs_q, &invs_q, u_vars).map_err(map_algebra_silence)?;
    if rab.is_empty_over_closure {
        return Ok((RealizationFiberEnum::Finite(vec![]), rab.empty_witness));
    }

    if u_names.is_empty() {
        let inv_ok = invs_q.iter().all(|iv| {
            let v = iv.constant_value();
            match point_domain {
                PointDomain::IntegerPoints => v.den().is_one() && v.num().abs().is_one(),
                _ => !v.is_zero(),
            }
        });
        if !inv_ok {
            return Ok((RealizationFiberEnum::Finite(vec![]), None));
        }
        let assignments = BTreeMap::new();
        return Ok((
            RealizationFiberEnum::Finite(vec![EnumRealization {
                member_id: None,
                values: vec![],
                assignments,
                is_raw_candidate,
                origin: origin.clone(),
                presentation: None,
            }]),
            None,
        ));
    }

    if rab.parameter_equations.iter().all(Poly::is_affine) {
        let (mat, rhs) = polys_to_affine_system_q(&rab.parameter_equations, u_names.len())?;
        if let AffineSolutionQ::Consistent {
            particular,
            kernel_basis,
            verified: true,
        } = solve_affine_q(&mat, &rhs, u_names.len()).map_err(map_algebra_silence)?
            && kernel_basis.is_empty()
        {
            let inv_ok = invs_q.iter().all(|iv| {
                iv.eval_at(&particular).is_ok_and(|v| match point_domain {
                    PointDomain::IntegerPoints => v.den().is_one() && v.num().abs().is_one(),
                    _ => !v.is_zero(),
                })
            });
            let domain_ok = match point_domain {
                PointDomain::IntegerPoints => particular.iter().all(|v| v.den().is_one()),
                _ => true,
            };
            if !inv_ok || !domain_ok {
                return Ok((RealizationFiberEnum::Finite(vec![]), None));
            }
            let vals: Vec<ScalarVal> = particular
                .iter()
                .map(|r| scalar_from_rat_in_domain(r.clone(), domain))
                .collect();
            let assignments = build_assignment_map(u_names, &vals);
            return Ok((
                RealizationFiberEnum::Finite(vec![EnumRealization {
                    member_id: None,
                    values: vals,
                    assignments,
                    is_raw_candidate,
                    origin: origin.clone(),
                    presentation: None,
                }]),
                None,
            ));
        }
    }

    if u_names.len() == 1 && !rab.parameter_equations.is_empty() {
        let gb = GroebnerBasis::compute(
            &rab.parameter_equations,
            u_vars.clone(),
            MonomialOrder::Grevlex,
        )
        .map_err(map_algebra_silence)?;
        let gens = gb.basis_polys();
        if gens.len() == 1 && !gens[0].is_zero() {
            let (roots, exhausted) = univariate_rational_roots(gens[0])?;
            let valid_roots: Vec<Rat> = roots
                .into_iter()
                .filter(|r| {
                    let pt = vec![r.clone()];
                    let int_ok = *point_domain != PointDomain::IntegerPoints || r.den().is_one();
                    let inv_ok = invs_q.iter().all(|iv| {
                        iv.eval_at(&pt).is_ok_and(|v| match point_domain {
                            PointDomain::IntegerPoints => {
                                v.den().is_one() && v.num().abs().is_one()
                            }
                            _ => !v.is_zero(),
                        })
                    });
                    int_ok && inv_ok
                })
                .collect();
            if *point_domain != PointDomain::AlgebraicClosure || exhausted {
                let members = valid_roots
                    .into_iter()
                    .map(|r| {
                        let sv = scalar_from_rat_in_domain(r, domain);
                        let vals = vec![sv];
                        let assignments = build_assignment_map(u_names, &vals);
                        EnumRealization {
                            member_id: None,
                            values: vals,
                            assignments,
                            is_raw_candidate,
                            origin: origin.clone(),
                            presentation: None,
                        }
                    })
                    .collect();
                return Ok((RealizationFiberEnum::Finite(members), None));
            }
        }
    }

    if matches!(
        point_domain,
        PointDomain::RationalPoints | PointDomain::IntegerPoints
    ) {
        if *point_domain == PointDomain::IntegerPoints
            && rab.parameter_equations.iter().all(Poly::is_affine)
            && !rab.parameter_equations.is_empty()
            && invs_q.is_empty()
        {
            let eqs_z = clear_denominators_to_z(&rab.parameter_equations);
            if let Ok((mat, rhs)) =
                crate::solver::restore::polys_to_affine_system_z(&eqs_z, u_names.len())
            {
                match solve_affine_z(&mat, &rhs, u_names.len()) {
                    Ok(AffineSolutionZ::Consistent {
                        particular,
                        kernel_basis,
                        verified: true,
                        ..
                    }) if kernel_basis.is_empty() => {
                        let vals: Vec<ScalarVal> =
                            particular.into_iter().map(ScalarVal::Z).collect();
                        let assignments = build_assignment_map(u_names, &vals);
                        return Ok((
                            RealizationFiberEnum::Finite(vec![EnumRealization {
                                member_id: None,
                                values: vals,
                                assignments,
                                is_raw_candidate,
                                origin: origin.clone(),
                                presentation: None,
                            }]),
                            None,
                        ));
                    }
                    Ok(AffineSolutionZ::Inconsistent { verified: true, .. }) => {
                        return Ok((RealizationFiberEnum::Finite(vec![]), None));
                    }
                    Ok(AffineSolutionZ::Consistent {
                        kernel_basis,
                        verified: true,
                        ..
                    }) if !kernel_basis.is_empty() => {
                        return Err(SilenceReason::FiniteEnumerationOutOfScope {
                            detail: "cannot finitely enumerate infinite affine integer realization fiber".to_owned(),
                        });
                    }
                    Err(
                        e @ (AlgebraError::ResourceLimitExceeded { .. }
                        | AlgebraError::Cancelled { .. }),
                    ) => {
                        return Err(map_algebra_silence(e));
                    }
                    _ => {}
                }
            }
        }
        if rab.parameter_equations.iter().all(Poly::is_affine)
            && invs_q.iter().all(Poly::is_affine)
            && let Ok((mat, rhs)) =
                polys_to_affine_system_q(&rab.parameter_equations, u_names.len())
        {
            match solve_affine_q(&mat, &rhs, u_names.len()) {
                Ok(AffineSolutionQ::Consistent {
                    kernel_basis,
                    verified: true,
                    ..
                }) if !kernel_basis.is_empty() => {
                    return Err(SilenceReason::FiniteEnumerationOutOfScope {
                        detail: "cannot finitely enumerate infinite affine rational/integer fiber"
                            .to_owned(),
                    });
                }
                Err(
                    e @ (AlgebraError::ResourceLimitExceeded { .. }
                    | AlgebraError::Cancelled { .. }),
                ) => {
                    return Err(map_algebra_silence(e));
                }
                _ => {}
            }
        }
        return Err(SilenceReason::NonLinearRationalOrIntegerExistence {
            point_domain: point_domain.clone(),
            detail:
                "cannot finitely enumerate nonlinear or infinite rational/integer realization fiber"
                    .to_owned(),
        });
    }

    let sample_witness = Some(build_symbolic_realization_witness(
        u_names,
        u_vars,
        &rab.parameter_equations,
        &invs_q,
        is_raw_candidate,
        origin,
    ));
    Ok((
        RealizationFiberEnum::NonFiniteScheme { sample_witness },
        None,
    ))
}

fn build_symbolic_realization_witness(
    u_names: &[String],
    u_vars: &VarOrder,
    param_eqs: &[Poly<Rat>],
    invs_q: &[Poly<Rat>],
    is_raw_candidate: bool,
    origin: &SourceRef,
) -> RealizationWitness {
    let mut concrete_pt: Option<Vec<Rat>> = None;
    if param_eqs.iter().all(Poly::is_affine)
        && let Ok((mat, rhs)) = polys_to_affine_system_q(param_eqs, u_names.len())
        && let Ok(AffineSolutionQ::Consistent {
            particular,
            kernel_basis,
            verified: true,
        }) = solve_affine_q(&mat, &rhs, u_names.len())
        && let Ok(Some(pt)) = find_witness_point_q(&particular, &kernel_basis, param_eqs, invs_q)
    {
        concrete_pt = Some(pt);
    }
    if concrete_pt.is_none() {
        let stratum = LocallyClosedStratum {
            equations: param_eqs.to_vec(),
            invertibles: invs_q.to_vec(),
        };
        if let Ok(Some(pt)) = pick_rational_point_in_stratum(&stratum, u_vars) {
            concrete_pt = Some(pt);
        }
    }
    if let Some(pt) = concrete_pt {
        let mut assignments = BTreeMap::new();
        for (n, v) in u_names.iter().zip(&pt) {
            assignments.insert(n.clone(), v.to_string());
        }
        return RealizationWitness {
            member_id: None,
            assignments,
            is_raw_candidate,
            origin: origin.clone(),
        };
    }

    let eqs_str = display_polys(param_eqs, u_vars);
    let invs_str = display_polys(invs_q, u_vars);
    let mut parts = Vec::new();
    if !eqs_str.is_empty() {
        parts.push(format!("{} = 0", eqs_str.join(", ")));
    }
    if !invs_str.is_empty() {
        parts.push(format!("{} != 0", invs_str.join(", ")));
    }
    let mut assignments = BTreeMap::new();
    for n in u_names {
        let desc = if parts.is_empty() {
            n.clone()
        } else {
            format!("generic({n}; {})", parts.join("; "))
        };
        assignments.insert(n.clone(), desc);
    }
    RealizationWitness {
        member_id: None,
        assignments,
        is_raw_candidate,
        origin: origin.clone(),
    }
}
