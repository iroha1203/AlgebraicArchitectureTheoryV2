//! 第24章 `safe_scheme` 体係数（$\mathbb{Q}$・$\mathbb{F}_p$）バックエンド。

use super::safe_scheme::map_algebra_err;
use super::safe_scheme_eval::{
    GenEntry, OpRepls, build_vars_and_bindings, evaluate_dual_states, evaluate_initial_states,
    verify_and_build_closure_identity,
};
use crate::algebra::MonomialOrder;
use crate::algebra::groebner::GroebnerBasis;
use crate::algebra::poly::{Poly, VarOrder};
use crate::algebra::scalar::{FpElem, Rat};
use crate::algebra::syzygy::{FieldCoeff, FieldTracked, compute_tracked_gb, divide_field};
use crate::ir::provenance::MathClause;
use crate::ir::result::safe_scheme::SafeSchemeOutcomeDetail;
use crate::ir::result::{ApplicabilityCheck, EmptyWitness, ReevalCheck, SilenceReason};
use crate::ir::safe_scheme::SafeSchemeTaskSpec;
use crate::ir::term::{CoeffDomain, ScalarLit};
use crate::limits::ShigureLimits;
use crate::limits::ShigureLimitsExt;
use num_bigint::{BigInt, BigUint};

pub(super) trait FieldIdealBackend<C: FieldCoeff>: Sized {
    type Basis;
    fn build_basis(
        &self,
        polys: &[Poly<C>],
        vars: &VarOrder,
        limits: &ShigureLimits,
    ) -> Result<Self::Basis, SilenceReason>;
    fn membership_cofactors(
        &self,
        basis: &Self::Basis,
        target: &Poly<C>,
        gens_len: usize,
        vars: &VarOrder,
        limits: &ShigureLimits,
    ) -> Result<Option<Vec<Poly<C>>>, SilenceReason>;
    fn basis_displays(&self, basis: &Self::Basis, vars: &VarOrder) -> Vec<String>;
    fn empty_witness(
        &self,
        basis: &Self::Basis,
        gens: &[Poly<C>],
        vars: &VarOrder,
        limits: &ShigureLimits,
    ) -> Result<Option<EmptyWitness>, SilenceReason>;
}

pub(super) struct QBackend;
pub(super) struct FpBackend {
    pub(super) zero_fp: FpElem,
}

impl FieldIdealBackend<Rat> for QBackend {
    type Basis = GroebnerBasis;

    fn build_basis(
        &self,
        polys: &[Poly<Rat>],
        vars: &VarOrder,
        limits: &ShigureLimits,
    ) -> Result<GroebnerBasis, SilenceReason> {
        GroebnerBasis::compute_with_limits(polys, vars.clone(), MonomialOrder::Grevlex, limits)
            .map_err(map_algebra_err)
    }

    fn membership_cofactors(
        &self,
        basis: &GroebnerBasis,
        target: &Poly<Rat>,
        _gens_len: usize,
        _vars: &VarOrder,
        limits: &ShigureLimits,
    ) -> Result<Option<Vec<Poly<Rat>>>, SilenceReason> {
        let res = basis
            .membership_with_limits(target, limits)
            .map_err(map_algebra_err)?;
        if !res.is_member {
            return Ok(None);
        }
        if !res.verified {
            return Err(SilenceReason::FiniteEnumerationOutOfScope {
                detail: "Groebner membership witness verification failed".to_owned(),
            });
        }
        Ok(Some(res.cofactors))
    }

    fn basis_displays(&self, basis: &GroebnerBasis, vars: &VarOrder) -> Vec<String> {
        basis
            .basis_polys()
            .into_iter()
            .map(|p| p.display(vars, MonomialOrder::Grevlex))
            .collect()
    }

    fn empty_witness(
        &self,
        basis: &GroebnerBasis,
        _gens: &[Poly<Rat>],
        _vars: &VarOrder,
        limits: &ShigureLimits,
    ) -> Result<Option<EmptyWitness>, SilenceReason> {
        basis
            .empty_witness_with_limits(limits)
            .map_err(map_algebra_err)
    }
}

impl FieldIdealBackend<FpElem> for FpBackend {
    type Basis = Vec<FieldTracked<FpElem>>;

    fn build_basis(
        &self,
        polys: &[Poly<FpElem>],
        vars: &VarOrder,
        limits: &ShigureLimits,
    ) -> Result<Vec<FieldTracked<FpElem>>, SilenceReason> {
        let mut syz_limits = limits.clone();
        syz_limits.max_syzygy_pairs = limits.max_syzygy_pairs.min(limits.max_buchberger_pairs);
        compute_tracked_gb(
            polys,
            vars.len(),
            &self.zero_fp,
            MonomialOrder::Grevlex,
            &syz_limits,
        )
        .map_err(map_algebra_err)
    }

    fn membership_cofactors(
        &self,
        basis: &Vec<FieldTracked<FpElem>>,
        target: &Poly<FpElem>,
        gens_len: usize,
        vars: &VarOrder,
        limits: &ShigureLimits,
    ) -> Result<Option<Vec<Poly<FpElem>>>, SilenceReason> {
        let n = vars.len();
        if target.is_zero() {
            return Ok(Some(vec![Poly::zero(n, self.zero_fp.clone()); gens_len]));
        }
        let (rem, q_row) =
            divide_field(target, basis, &self.zero_fp, MonomialOrder::Grevlex, limits)
                .map_err(map_algebra_err)?;
        if !rem.is_zero() {
            return Ok(None);
        }
        let mut cofactors = vec![Poly::zero(n, self.zero_fp.clone()); gens_len];
        for (q_a, g_a) in q_row.iter().zip(basis) {
            if q_a.is_zero() {
                continue;
            }
            for (dst, a_aj) in cofactors.iter_mut().zip(&g_a.cofactors) {
                if !a_aj.is_zero() {
                    let prod = q_a
                        .checked_mul_bounded(a_aj, limits, "safe_scheme_fp_cofactor")
                        .map_err(map_algebra_err)?;
                    *dst = dst.add(&prod);
                    limits
                        .check_poly(dst, "safe_scheme_fp_cofactor")
                        .map_err(map_algebra_err)?;
                }
            }
        }
        Ok(Some(cofactors))
    }

    fn basis_displays(&self, basis: &Vec<FieldTracked<FpElem>>, vars: &VarOrder) -> Vec<String> {
        basis
            .iter()
            .map(|t| t.poly.display(vars, MonomialOrder::Grevlex))
            .collect()
    }

    fn empty_witness(
        &self,
        basis: &Vec<FieldTracked<FpElem>>,
        gens: &[Poly<FpElem>],
        vars: &VarOrder,
        limits: &ShigureLimits,
    ) -> Result<Option<EmptyWitness>, SilenceReason> {
        if gens.is_empty() {
            return Ok(None);
        }
        let one = Poly::one(vars.len(), self.zero_fp.clone());
        let Some(cofactors) = self.membership_cofactors(basis, &one, gens.len(), vars, limits)?
        else {
            return Ok(None);
        };
        let mut acc = Poly::zero(vars.len(), self.zero_fp.clone());
        for (c, g) in cofactors.iter().zip(gens) {
            if !c.is_zero() && !g.is_zero() {
                let term = c
                    .checked_mul_bounded(g, limits, "safe_scheme_fp_empty_verify")
                    .map_err(map_algebra_err)?;
                acc = acc.add(&term);
                limits
                    .check_poly(&acc, "safe_scheme_fp_empty_verify")
                    .map_err(map_algebra_err)?;
            }
        }
        let order = MonomialOrder::Grevlex;
        Ok(Some(EmptyWitness {
            generators: gens.iter().map(|p| p.display(vars, order)).collect(),
            cofactors: cofactors.iter().map(|p| p.display(vars, order)).collect(),
            verified: acc == one,
        }))
    }
}

pub(super) fn scalar_lit_to_rat(lit: &ScalarLit) -> Result<Rat, SilenceReason> {
    match lit {
        ScalarLit::Z(n) => Ok(Rat::from_int(n.clone())),
        ScalarLit::Q { num, den } => {
            Rat::new(num.clone(), den.clone()).ok_or_else(|| SilenceReason::UnsupportedCoeffRing {
                domain: CoeffDomain::Q,
                detail: "invalid rational denominator".to_owned(),
            })
        }
        ScalarLit::Fp { .. } => Err(SilenceReason::UnsupportedCoeffRing {
            domain: CoeffDomain::Q,
            detail: "unexpected Fp literal in Q safe_scheme".to_owned(),
        }),
    }
}

pub(super) fn scalar_lit_to_fp(lit: &ScalarLit, p: &BigUint) -> Result<FpElem, SilenceReason> {
    let val = match lit {
        ScalarLit::Z(n) => n.clone(),
        ScalarLit::Fp { value, modulus } if modulus == p => BigInt::from(value.clone()),
        _ => {
            return Err(SilenceReason::UnsupportedCoeffRing {
                domain: CoeffDomain::Fp(p.clone()),
                detail: "scalar literal incompatible with Fp modulus".to_owned(),
            });
        }
    };
    FpElem::try_new(val, p.clone()).map_err(|e| {
        SilenceReason::from_algebra_with(e, |_| SilenceReason::UnsupportedCoeffRing {
            domain: CoeffDomain::Fp(p.clone()),
            detail: "scalar literal incompatible with Fp modulus".to_owned(),
        })
    })
}

pub(super) fn solve_safe_scheme_q(
    spec: &SafeSchemeTaskSpec,
    clauses: &mut Vec<MathClause>,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<SafeSchemeOutcomeDetail, SilenceReason> {
    let (vars, bindings) = build_vars_and_bindings(spec)?;
    let limits = crate::limits::active_limits();
    let laws: Vec<Poly<Rat>> = spec
        .laws
        .iter()
        .map(|l| Poly::from_expr_q(&l.poly, &bindings).map_err(map_algebra_err))
        .collect::<Result<_, _>>()?;
    let ops: Vec<OpRepls<Rat>> = spec
        .operations
        .iter()
        .map(|op| {
            let repls = spec
                .vars
                .iter()
                .map(|v| Poly::from_expr_q(&op.updates[v], &bindings).map_err(map_algebra_err))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(OpRepls {
                name: op.name.clone(),
                repls,
            })
        })
        .collect::<Result<_, SilenceReason>>()?;
    let mut init_vecs = Vec::with_capacity(spec.initial_states.len());
    for st in &spec.initial_states {
        let vec = spec
            .vars
            .iter()
            .map(|v| scalar_lit_to_rat(&st.values[v]))
            .collect::<Result<Vec<_>, _>>()?;
        init_vecs.push((st.id.clone(), vec));
    }
    let mut dual_vecs = Vec::with_capacity(spec.dual_states.len());
    for st in &spec.dual_states {
        let mut a = Vec::with_capacity(spec.vars.len());
        let mut b = Vec::with_capacity(spec.vars.len());
        for v in &spec.vars {
            let (cl, el) = &st.values[v];
            a.push(scalar_lit_to_rat(cl)?);
            b.push(scalar_lit_to_rat(el)?);
        }
        dual_vecs.push((st.id.clone(), a, b));
    }
    solve_field_generic(
        spec, &QBackend, &vars, laws, ops, init_vecs, dual_vecs, &limits, clauses, checks,
    )
}

pub(super) fn solve_safe_scheme_fp(
    spec: &SafeSchemeTaskSpec,
    modulus: &BigUint,
    clauses: &mut Vec<MathClause>,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<SafeSchemeOutcomeDetail, SilenceReason> {
    let (vars, bindings) = build_vars_and_bindings(spec)?;
    let limits = crate::limits::active_limits();
    let zero_fp = FpElem::try_zero(modulus.clone()).map_err(|e| {
        SilenceReason::from_algebra_with(e, |_| SilenceReason::UnsupportedCoeffRing {
            domain: CoeffDomain::Fp(modulus.clone()),
            detail: format!("modulus `{modulus}` is not prime"),
        })
    })?;
    let laws: Vec<Poly<FpElem>> = spec
        .laws
        .iter()
        .map(|l| Poly::from_expr_fp(&l.poly, &bindings, modulus).map_err(map_algebra_err))
        .collect::<Result<_, _>>()?;
    let ops: Vec<OpRepls<FpElem>> = spec
        .operations
        .iter()
        .map(|op| {
            let repls = spec
                .vars
                .iter()
                .map(|v| {
                    Poly::from_expr_fp(&op.updates[v], &bindings, modulus).map_err(map_algebra_err)
                })
                .collect::<Result<Vec<_>, _>>()?;
            Ok(OpRepls {
                name: op.name.clone(),
                repls,
            })
        })
        .collect::<Result<_, SilenceReason>>()?;
    let mut init_vecs = Vec::with_capacity(spec.initial_states.len());
    for st in &spec.initial_states {
        let vec = spec
            .vars
            .iter()
            .map(|v| scalar_lit_to_fp(&st.values[v], modulus))
            .collect::<Result<Vec<_>, _>>()?;
        init_vecs.push((st.id.clone(), vec));
    }
    let mut dual_vecs = Vec::with_capacity(spec.dual_states.len());
    for st in &spec.dual_states {
        let mut a = Vec::with_capacity(spec.vars.len());
        let mut b = Vec::with_capacity(spec.vars.len());
        for v in &spec.vars {
            let (cl, el) = &st.values[v];
            a.push(scalar_lit_to_fp(cl, modulus)?);
            b.push(scalar_lit_to_fp(el, modulus)?);
        }
        dual_vecs.push((st.id.clone(), a, b));
    }
    solve_field_generic(
        spec,
        &FpBackend { zero_fp },
        &vars,
        laws,
        ops,
        init_vecs,
        dual_vecs,
        &limits,
        clauses,
        checks,
    )
}

pub(super) fn monic_field<C: FieldCoeff>(p: &Poly<C>) -> Poly<C> {
    let Some((_, lc)) = p.leading_term(MonomialOrder::Grevlex) else {
        return p.clone();
    };
    let Some(inv) = lc.coeff_inv() else {
        return p.clone();
    };
    p.scale(&inv)
}

#[allow(clippy::too_many_arguments)]
fn solve_field_generic<C: FieldCoeff, B: FieldIdealBackend<C>>(
    spec: &SafeSchemeTaskSpec,
    backend: &B,
    vars: &VarOrder,
    laws: Vec<Poly<C>>,
    ops: Vec<OpRepls<C>>,
    init_vecs: Vec<(String, Vec<C>)>,
    dual_vecs: Vec<(String, Vec<C>, Vec<C>)>,
    limits: &ShigureLimits,
    _clauses: &mut Vec<MathClause>,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<SafeSchemeOutcomeDetail, SilenceReason> {
    for l in &laws {
        limits
            .check_poly(l, "safe_scheme_law_input")
            .map_err(map_algebra_err)?;
    }
    for op in &ops {
        for r in &op.repls {
            limits
                .check_poly(r, "safe_scheme_op_input")
                .map_err(map_algebra_err)?;
        }
    }

    let mut gens: Vec<GenEntry<C>> = Vec::new();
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
    let final_basis = loop {
        crate::control::check_cancelled("safe_scheme_loop").map_err(map_algebra_err)?;
        let polys: Vec<Poly<C>> = gens.iter().map(|g| g.poly.clone()).collect();
        let basis = backend.build_basis(&polys, vars, limits)?;
        if ops.is_empty() || frontier.is_empty() {
            break basis;
        }
        let mut added: Vec<GenEntry<C>> = Vec::new();
        for &g_idx in &frontier {
            for op in &ops {
                let pulled = gens[g_idx]
                    .poly
                    .substitute(&op.repls)
                    .map_err(map_algebra_err)?;
                limits
                    .check_poly(&pulled, "safe_scheme_pullback")
                    .map_err(map_algebra_err)?;
                if backend
                    .membership_cofactors(&basis, &pulled, gens.len(), vars, limits)?
                    .is_none()
                {
                    let monic = monic_field(&pulled);
                    if added.iter().any(|e| monic_field(&e.poly) == monic) {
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
            break basis;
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

    let mut closure_identities = Vec::new();
    for (g_idx, g) in gens.iter().enumerate() {
        for op in &ops {
            let pulled = g.poly.substitute(&op.repls).map_err(map_algebra_err)?;
            limits
                .check_poly(&pulled, "safe_scheme_closure")
                .map_err(map_algebra_err)?;
            let cofactors = backend
                .membership_cofactors(&final_basis, &pulled, gens.len(), vars, limits)?
                .ok_or_else(|| SilenceReason::FiniteEnumerationOutOfScope {
                    detail: format!(
                        "internal error: generator {g_idx} pullback not in stabilized ideal"
                    ),
                })?;
            closure_identities.push(verify_and_build_closure_identity(
                &op.name, g_idx, &pulled, &cofactors, &gens, vars, limits,
            )?);
        }
    }

    let gen_polys: Vec<Poly<C>> = gens.iter().map(|g| g.poly.clone()).collect();
    let empty_witness = backend.empty_witness(&final_basis, &gen_polys, vars, limits)?;
    let scheme_is_empty = empty_witness.is_some();

    let initial_state_results =
        evaluate_initial_states(spec, init_vecs, &laws, &ops, &gens, limits)?;
    let dual_state_results = evaluate_dual_states(spec, dual_vecs, &laws, &ops, &gens, limits)?;

    let all_closures_ok = closure_identities.iter().all(|c| c.verified);
    let all_init_ok = initial_state_results.iter().all(|r| r.verified);
    let all_dual_ok = dual_state_results.iter().all(|r| r.verified);
    let empty_ok = empty_witness.as_ref().is_none_or(|w| w.verified);
    let matched = all_closures_ok && all_init_ok && all_dual_ok && empty_ok;

    let order = MonomialOrder::Grevlex;
    Ok(SafeSchemeOutcomeDetail {
        stabilizing_word_length: stage,
        ideal_generators: gens.iter().map(|g| g.poly.display(vars, order)).collect(),
        groebner_basis: backend.basis_displays(&final_basis, vars),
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
                "independently verified {} closure identity(ies) and {} state probe(s) without radical reduction",
                spec.operations.len() * gens.len(),
                spec.initial_states.len() + spec.dual_states.len()
            ),
        },
        control_location_count: None,
        control_transition_count: None,
        control_location_ideals: Default::default(),
    })
}
