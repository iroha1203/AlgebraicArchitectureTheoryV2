//! 第24章 `safe_scheme` 整数環 $\mathbb{Z}$ バックエンド。
//!
//! 定数整数補因子は `SnfFactorizationZ`（3 検算フラグ確認）、
//! 多項式補因子は $\mathbb{Q}$-Gröbner 埋込みと全分母 $1$ 検査＋厳密 $\mathbb{Z}[x]$ 再展開で判定し、
//! 分母が $1$ でない多生成元（非単項）$\mathbb{Z}$ イデアルは誤確定せず
//! `SilenceReason::UnsupportedCoeffRing` による undetermined（判断不能）を返す。

use super::safe_scheme::map_algebra_err;
use super::safe_scheme_eval::{
    GenEntry, OpRepls, build_vars_and_bindings, evaluate_dual_states, evaluate_initial_states,
    verify_and_build_closure_identity,
};
use crate::algebra::MonomialOrder;
use crate::algebra::StrongGroebnerBasisZ;
use crate::algebra::groebner::GroebnerBasis;
use crate::algebra::poly::{Monomial, Poly, VarOrder};
use crate::algebra::scalar::Rat;
use crate::algebra::snf::SnfFactorizationZ;
use crate::ir::provenance::MathClause;
use crate::ir::result::safe_scheme::SafeSchemeOutcomeDetail;
use crate::ir::result::{ApplicabilityCheck, EmptyWitness, ReevalCheck, SilenceReason};
use crate::ir::safe_scheme::SafeSchemeTaskSpec;
use crate::ir::term::{CoeffDomain, ScalarLit};
use crate::limits::ShigureLimits;
use crate::limits::ShigureLimitsExt;
use num_bigint::BigInt;
use num_traits::{One, Zero};
use std::collections::BTreeSet;

pub(super) fn scalar_lit_to_z(lit: &ScalarLit) -> Result<BigInt, SilenceReason> {
    match lit {
        ScalarLit::Z(n) => Ok(n.clone()),
        _ => Err(SilenceReason::UnsupportedCoeffRing {
            domain: CoeffDomain::Z,
            detail: "non-integer scalar literal in Z safe_scheme".to_owned(),
        }),
    }
}

pub(super) fn poly_z_to_q(p: &Poly<BigInt>) -> Poly<Rat> {
    let mut out = Poly::zero(p.num_vars(), Rat::zero());
    for (m, c) in p.terms() {
        out.add_term(m.clone(), Rat::from_int(c.clone()));
    }
    out
}

fn poly_q_to_int(p: &Poly<Rat>) -> Option<Poly<BigInt>> {
    let mut out = Poly::zero(p.num_vars(), BigInt::zero());
    for (m, c) in p.terms() {
        if !c.den().is_one() {
            return None;
        }
        out.add_term(m.clone(), c.num().clone());
    }
    Some(out)
}

/// $\mathbb{Z}[x]$ イデアル所属判定（SNF 定数整数補因子 → 整数係数 $\mathbb{Q}$-GB 持上げ → UFD/範囲外分岐）。
pub(super) fn z_ideal_membership(
    target: &Poly<BigInt>,
    gens: &[Poly<BigInt>],
    q_gb: Option<&GroebnerBasis>,
    vars: &VarOrder,
    limits: &ShigureLimits,
) -> Result<Option<Vec<Poly<BigInt>>>, SilenceReason> {
    let n = vars.len();
    if target.is_zero() {
        return Ok(Some(vec![Poly::zero(n, BigInt::zero()); gens.len()]));
    }
    if gens.is_empty() {
        return Ok(None);
    }

    // Step 1: 定数整数線形結合 target = sum_u c_u * g_u を SnfFactorizationZ で検証付き探索。
    let mut monos: BTreeSet<Monomial> = target.terms().keys().cloned().collect();
    for g in gens {
        monos.extend(g.terms().keys().cloned());
    }
    let mono_list: Vec<Monomial> = monos.into_iter().collect();
    let k = gens.len();
    let mut mat = vec![vec![BigInt::zero(); k]; mono_list.len()];
    let mut rhs = vec![BigInt::zero(); mono_list.len()];
    for (r_idx, m) in mono_list.iter().enumerate() {
        if let Some(tc) = target.terms().get(m) {
            rhs[r_idx] = tc.clone();
        }
        for (c_idx, g) in gens.iter().enumerate() {
            if let Some(gc) = g.terms().get(m) {
                mat[r_idx][c_idx] = gc.clone();
            }
        }
    }
    let snf = SnfFactorizationZ::compute_with_limits(&mat, k, limits).map_err(map_algebra_err)?;
    if !snf.umv_verified || !snf.unimodular_verified || !snf.divisibility_verified {
        return Err(SilenceReason::FiniteEnumerationOutOfScope {
            detail: "SNF Z factorization verification failed in safe_scheme".to_owned(),
        });
    }
    let sol = snf.solve_rhs(&mat, &rhs).map_err(map_algebra_err)?;
    if !sol.reeval_verified {
        return Err(SilenceReason::FiniteEnumerationOutOfScope {
            detail: "SNF Z solve_rhs reevaluation failed in safe_scheme".to_owned(),
        });
    }
    if sol.solvable {
        let coeffs = sol.particular.expect("solvable particular");
        let poly_coeffs: Vec<Poly<BigInt>> =
            coeffs.into_iter().map(|c| Poly::constant(n, c)).collect();
        return Ok(Some(poly_coeffs));
    }

    // Step 2: Q-Groebner による所属と全補因子の整数性検査。
    let Some(gb) = q_gb else {
        return Err(SilenceReason::UnsupportedCoeffRing {
            domain: CoeffDomain::Z,
            detail: "missing Q Groebner basis for Z ideal lift".to_owned(),
        });
    };
    let target_q = poly_z_to_q(target);
    let mem = gb
        .membership_with_limits(&target_q, limits)
        .map_err(map_algebra_err)?;
    if !mem.is_member {
        return Ok(None);
    }
    let mut int_cofactors = Vec::with_capacity(gens.len());
    let mut all_integer = true;
    for cq in &mem.cofactors {
        if let Some(cz) = poly_q_to_int(cq) {
            int_cofactors.push(cz);
        } else {
            all_integer = false;
            break;
        }
    }
    if all_integer {
        let mut recon = Poly::zero(n, BigInt::zero());
        for (cz, gz) in int_cofactors.iter().zip(gens) {
            if !cz.is_zero() && !gz.is_zero() {
                let term = cz
                    .checked_mul_bounded(gz, limits, "safe_scheme_z_lift_verify")
                    .map_err(map_algebra_err)?;
                recon = recon.add(&term);
                limits
                    .check_poly(&recon, "safe_scheme_z_lift_verify")
                    .map_err(map_algebra_err)?;
            }
        }
        if recon == *target {
            return Ok(Some(int_cofactors));
        }
        return Err(SilenceReason::FiniteEnumerationOutOfScope {
            detail: "Z ideal lift reevaluation mismatch".to_owned(),
        });
    }

    // Step 3: 単項 Z イデアル (|G| == 1) なら一意商より非所属、複数生成元は Z Strong Gröbner 基底で厳密判定。
    if gens.len() == 1 {
        return Ok(None);
    }

    let strong_gb = StrongGroebnerBasisZ::compute_with_limits(
        gens,
        vars.clone(),
        MonomialOrder::Grevlex,
        limits,
    )
    .map_err(map_algebra_err)?;
    let z_mem = strong_gb
        .membership_with_limits(target, limits)
        .map_err(map_algebra_err)?;
    if !z_mem.verified {
        return Err(SilenceReason::FiniteEnumerationOutOfScope {
            detail: "Z Strong Groebner cofactor verification failed in safe_scheme".to_owned(),
        });
    }
    if z_mem.is_member {
        Ok(Some(z_mem.cofactors))
    } else {
        Ok(None)
    }
}

pub(super) fn solve_safe_scheme_z(
    spec: &SafeSchemeTaskSpec,
    clauses: &mut Vec<MathClause>,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<SafeSchemeOutcomeDetail, SilenceReason> {
    let (vars, bindings) = build_vars_and_bindings(spec)?;
    let limits = crate::limits::active_limits();
    let laws: Vec<Poly<BigInt>> = spec
        .laws
        .iter()
        .map(|l| Poly::from_expr_z(&l.poly, &bindings).map_err(map_algebra_err))
        .collect::<Result<_, _>>()?;
    let ops: Vec<OpRepls<BigInt>> = spec
        .operations
        .iter()
        .map(|op| {
            let repls = spec
                .vars
                .iter()
                .map(|v| Poly::from_expr_z(&op.updates[v], &bindings).map_err(map_algebra_err))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(OpRepls {
                name: op.name.clone(),
                repls,
            })
        })
        .collect::<Result<_, SilenceReason>>()?;

    for l in &laws {
        limits
            .check_poly(l, "safe_scheme_z_law_input")
            .map_err(map_algebra_err)?;
    }
    for op in &ops {
        for r in &op.repls {
            limits
                .check_poly(r, "safe_scheme_z_op_input")
                .map_err(map_algebra_err)?;
        }
    }

    let mut init_vecs = Vec::with_capacity(spec.initial_states.len());
    for st in &spec.initial_states {
        let vec = spec
            .vars
            .iter()
            .map(|v| scalar_lit_to_z(&st.values[v]))
            .collect::<Result<Vec<_>, _>>()?;
        init_vecs.push((st.id.clone(), vec));
    }
    let mut dual_vecs = Vec::with_capacity(spec.dual_states.len());
    for st in &spec.dual_states {
        let mut a = Vec::with_capacity(spec.vars.len());
        let mut b = Vec::with_capacity(spec.vars.len());
        for v in &spec.vars {
            let (cl, el) = &st.values[v];
            a.push(scalar_lit_to_z(cl)?);
            b.push(scalar_lit_to_z(el)?);
        }
        dual_vecs.push((st.id.clone(), a, b));
    }

    let mut gens: Vec<GenEntry<BigInt>> = Vec::new();
    for (idx, (l_spec, l_poly)) in spec.laws.iter().zip(&laws).enumerate() {
        if !l_poly.is_zero() {
            if gens.len() >= limits.max_safe_scheme_generators {
                let detail = format!(
                    "safe_scheme generators {} exceed max_safe_scheme_generators ({})",
                    gens.len() + 1,
                    limits.max_safe_scheme_generators
                );
                checks.push(ApplicabilityCheck::failed(
                    "safe_scheme_bounds",
                    MathClause::AatCh24Thm24Dot4,
                    &detail,
                ));
                return Err(SilenceReason::ResourceLimitExceeded {
                    limit_name: "max_safe_scheme_generators".to_owned(),
                    limit: limits.max_safe_scheme_generators as u64,
                    observed: (gens.len() + 1) as u64,
                    detail,
                });
            }
            gens.push(GenEntry {
                poly: l_poly.clone(),
                word: Vec::new(),
                law_name: l_spec.name.clone(),
                base_law_idx: idx,
            });
        }
    }

    let mut frontier: Vec<usize> = (0..gens.len()).collect();
    let mut stage = 0usize;
    let final_q_gb = loop {
        crate::control::check_cancelled("safe_scheme_z_loop").map_err(map_algebra_err)?;
        let gen_z: Vec<Poly<BigInt>> = gens.iter().map(|g| g.poly.clone()).collect();
        let gen_q: Vec<Poly<Rat>> = gen_z.iter().map(poly_z_to_q).collect();
        let q_gb = GroebnerBasis::compute_with_limits(
            &gen_q,
            vars.clone(),
            MonomialOrder::Grevlex,
            &limits,
        )
        .map_err(map_algebra_err)?;
        if ops.is_empty() || frontier.is_empty() {
            break q_gb;
        }
        let mut added: Vec<GenEntry<BigInt>> = Vec::new();
        for &g_idx in &frontier {
            for op in &ops {
                let pulled = gens[g_idx]
                    .poly
                    .substitute(&op.repls)
                    .map_err(map_algebra_err)?;
                limits
                    .check_poly(&pulled, "safe_scheme_z_pullback")
                    .map_err(map_algebra_err)?;
                if z_ideal_membership(&pulled, &gen_z, Some(&q_gb), &vars, &limits)?.is_none() {
                    if added.iter().any(|e| e.poly == pulled) {
                        continue;
                    }
                    let next_word_len = stage + 1;
                    if next_word_len > limits.max_safe_scheme_word_length {
                        let detail = format!(
                            "safe_scheme word length {next_word_len} exceeds max_safe_scheme_word_length ({})",
                            limits.max_safe_scheme_word_length
                        );
                        checks.push(ApplicabilityCheck::failed(
                            "safe_scheme_bounds",
                            MathClause::AatCh24Thm24Dot4,
                            &detail,
                        ));
                        return Err(SilenceReason::ResourceLimitExceeded {
                            limit_name: "max_safe_scheme_word_length".to_owned(),
                            limit: limits.max_safe_scheme_word_length as u64,
                            observed: next_word_len as u64,
                            detail,
                        });
                    }
                    let next_total_gens = gens.len() + added.len() + 1;
                    if next_total_gens > limits.max_safe_scheme_generators {
                        let detail = format!(
                            "safe_scheme generators {next_total_gens} exceed max_safe_scheme_generators ({})",
                            limits.max_safe_scheme_generators
                        );
                        checks.push(ApplicabilityCheck::failed(
                            "safe_scheme_bounds",
                            MathClause::AatCh24Thm24Dot4,
                            &detail,
                        ));
                        return Err(SilenceReason::ResourceLimitExceeded {
                            limit_name: "max_safe_scheme_generators".to_owned(),
                            limit: limits.max_safe_scheme_generators as u64,
                            observed: next_total_gens as u64,
                            detail,
                        });
                    }
                    let mut word = gens[g_idx].word.clone();
                    word.push(op.name.clone());
                    added.push(GenEntry {
                        poly: pulled,
                        word,
                        law_name: gens[g_idx].law_name.clone(),
                        base_law_idx: gens[g_idx].base_law_idx,
                    });
                }
            }
        }
        if added.is_empty() {
            break q_gb;
        }
        let start = gens.len();
        gens.extend(added);
        frontier = (start..gens.len()).collect();
        stage += 1;
    };

    checks.push(ApplicabilityCheck::passed(
        "safe_scheme_bounds",
        MathClause::AatCh24Thm24Dot4,
    ));
    let _ = clauses;

    let final_gen_z: Vec<Poly<BigInt>> = gens.iter().map(|g| g.poly.clone()).collect();
    let mut closure_identities = Vec::new();
    for (g_idx, g) in gens.iter().enumerate() {
        for op in &ops {
            let pulled = g.poly.substitute(&op.repls).map_err(map_algebra_err)?;
            limits
                .check_poly(&pulled, "safe_scheme_z_closure")
                .map_err(map_algebra_err)?;
            let cofactors =
                z_ideal_membership(&pulled, &final_gen_z, Some(&final_q_gb), &vars, &limits)?
                    .ok_or_else(|| SilenceReason::FiniteEnumerationOutOfScope {
                        detail: format!(
                            "internal error: Z generator {g_idx} pullback not in stabilized ideal"
                        ),
                    })?;
            closure_identities.push(verify_and_build_closure_identity(
                &op.name, g_idx, &pulled, &cofactors, &gens, &vars, &limits,
            )?);
        }
    }

    let one_z = Poly::one(vars.len(), BigInt::zero());
    let empty_witness = if !final_gen_z.is_empty()
        && let Some(cofactors) =
            z_ideal_membership(&one_z, &final_gen_z, Some(&final_q_gb), &vars, &limits)?
    {
        let mut recon = Poly::zero(vars.len(), BigInt::zero());
        for (c, g) in cofactors.iter().zip(&final_gen_z) {
            if !c.is_zero() && !g.is_zero() {
                let term = c
                    .checked_mul_bounded(g, &limits, "safe_scheme_z_empty_verify")
                    .map_err(map_algebra_err)?;
                recon = recon.add(&term);
                limits
                    .check_poly(&recon, "safe_scheme_z_empty_verify")
                    .map_err(map_algebra_err)?;
            }
        }
        let order = MonomialOrder::Grevlex;
        Some(EmptyWitness {
            generators: final_gen_z
                .iter()
                .map(|p| p.display(&vars, order))
                .collect(),
            cofactors: cofactors.iter().map(|p| p.display(&vars, order)).collect(),
            verified: recon == one_z,
        })
    } else {
        None
    };
    let scheme_is_empty = empty_witness.is_some();

    let initial_state_results =
        evaluate_initial_states(spec, init_vecs, &laws, &ops, &gens, &limits)?;
    let dual_state_results = evaluate_dual_states(spec, dual_vecs, &laws, &ops, &gens, &limits)?;

    let all_closures_ok = closure_identities.iter().all(|c| c.verified);
    let all_init_ok = initial_state_results.iter().all(|r| r.verified);
    let all_dual_ok = dual_state_results.iter().all(|r| r.verified);
    let empty_ok = empty_witness.as_ref().is_none_or(|w| w.verified);
    let matched = all_closures_ok && all_init_ok && all_dual_ok && empty_ok;

    let order = MonomialOrder::Grevlex;
    Ok(SafeSchemeOutcomeDetail {
        stabilizing_word_length: stage,
        ideal_generators: final_gen_z
            .iter()
            .map(|g| g.display(&vars, order))
            .collect(),
        groebner_basis: final_gen_z
            .iter()
            .map(|g| g.display(&vars, order))
            .collect(),
        non_reduced_preserved: true,
        scheme_is_empty,
        empty_witness,
        closure_identities,
        initial_state_results,
        dual_state_results,
        reevaluation: ReevalCheck {
            checked: true,
            matched,
            detail: format!(
                "independently verified {} integer closure identity(ies) and {} state probe(s)",
                spec.operations.len() * gens.len(),
                spec.initial_states.len() + spec.dual_states.len()
            ),
        },
        control_location_count: None,
        control_transition_count: None,
        control_location_ideals: Default::default(),
    })
}
