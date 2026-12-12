//! 第24章 `safe_scheme` 共通バックエンドトレイト・体係数（$\mathbb{Q}$・$\mathbb{F}_p$）統一実装・単一位置引き戻し飽和ループ。

use super::safe_scheme::{
    GenEntry, OpRepls, build_vars_and_bindings, evaluate_dual_states, evaluate_initial_states,
    map_algebra_err, verify_and_build_closure_identity,
};
use crate::algebra::MonomialOrder;
use crate::algebra::groebner_field::GroebnerBasisField;
use crate::algebra::poly::{Poly, VarOrder};
use crate::algebra::scalar::{FpElem, Rat, RingCoeff};
use crate::algebra::syzygy::FieldCoeff;
use crate::ir::provenance::MathClause;
use crate::ir::result::safe_scheme::SafeSchemeOutcomeDetail;
use crate::ir::result::{ApplicabilityCheck, EmptyWitness, ReevalCheck, SilenceReason};
use crate::ir::safe_scheme::SafeSchemeTaskSpec;
use crate::ir::term::{CoeffDomain, ScalarLit};
use crate::limits::{ShigureLimits, ShigureLimitsExt};
use num_bigint::BigUint;

/// `Q` / `Fp` / `Z` および単一位置・有限制御位置付き `safe_scheme` で共有するイデアル計算バックエンド。
pub(super) trait SafeSchemeBackend<C: RingCoeff>: Sized {
    type Basis;
    fn build_basis(
        &self,
        polys: &[Poly<C>],
        vars: &VarOrder,
        limits: &ShigureLimits,
    ) -> Result<Option<Self::Basis>, SilenceReason>;
    fn membership_cofactors(
        &self,
        basis: Option<&Self::Basis>,
        gens: &[Poly<C>],
        target: &Poly<C>,
        vars: &VarOrder,
        limits: &ShigureLimits,
    ) -> Result<Option<Vec<Poly<C>>>, SilenceReason>;
    fn basis_displays(
        &self,
        basis: Option<&Self::Basis>,
        gens: &[Poly<C>],
        vars: &VarOrder,
    ) -> Vec<String>;
    fn empty_witness(
        &self,
        basis: Option<&Self::Basis>,
        gens: &[Poly<C>],
        vars: &VarOrder,
        limits: &ShigureLimits,
    ) -> Result<Option<EmptyWitness>, SilenceReason>;
    fn normalize_dedup_key(&self, p: &Poly<C>) -> Poly<C>;
}

/// `Q` と `Fp(p)` を一元的に担う `GroebnerBasisField<F>` バックエンド。
pub(super) struct FieldGroebnerBackend<F: FieldCoeff> {
    pub(super) zero: F,
}

impl<F: FieldCoeff> SafeSchemeBackend<F> for FieldGroebnerBackend<F> {
    type Basis = GroebnerBasisField<F>;

    fn build_basis(
        &self,
        polys: &[Poly<F>],
        vars: &VarOrder,
        limits: &ShigureLimits,
    ) -> Result<Option<GroebnerBasisField<F>>, SilenceReason> {
        if polys.is_empty() {
            return Ok(None);
        }
        GroebnerBasisField::compute_with_limits(
            polys,
            vars.clone(),
            MonomialOrder::Grevlex,
            self.zero.clone(),
            limits,
        )
        .map(Some)
        .map_err(map_algebra_err)
    }

    fn membership_cofactors(
        &self,
        basis: Option<&GroebnerBasisField<F>>,
        gens: &[Poly<F>],
        target: &Poly<F>,
        vars: &VarOrder,
        limits: &ShigureLimits,
    ) -> Result<Option<Vec<Poly<F>>>, SilenceReason> {
        if target.is_zero() {
            return Ok(Some(vec![
                Poly::zero(vars.len(), self.zero.clone());
                gens.len()
            ]));
        }
        let Some(gb) = basis else {
            return Ok(None);
        };
        let res = gb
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

    fn basis_displays(
        &self,
        basis: Option<&GroebnerBasisField<F>>,
        _gens: &[Poly<F>],
        vars: &VarOrder,
    ) -> Vec<String> {
        basis
            .into_iter()
            .flat_map(|gb| {
                gb.basis_polys()
                    .iter()
                    .map(|p| p.display(vars, MonomialOrder::Grevlex))
            })
            .collect()
    }

    fn empty_witness(
        &self,
        basis: Option<&GroebnerBasisField<F>>,
        gens: &[Poly<F>],
        _vars: &VarOrder,
        limits: &ShigureLimits,
    ) -> Result<Option<EmptyWitness>, SilenceReason> {
        let Some(gb) = basis else {
            return Ok(None);
        };
        if gens.is_empty() {
            return Ok(None);
        }
        gb.empty_witness_with_limits(limits)
            .map_err(map_algebra_err)
    }

    fn normalize_dedup_key(&self, p: &Poly<F>) -> Poly<F> {
        monic_field(p)
    }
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

pub(super) fn scalar_lit_to_rat(lit: &ScalarLit) -> Result<Rat, SilenceReason> {
    Rat::from_scalar_lit_in_domain(lit, &CoeffDomain::Q).map_err(|err| match err {
        crate::algebra::poly::AlgebraError::DomainMismatch { .. } => {
            SilenceReason::UnsupportedCoeffRing {
                domain: CoeffDomain::Q,
                detail: "unexpected Fp literal in Q safe_scheme".to_owned(),
            }
        }
        crate::algebra::poly::AlgebraError::OutOfScope { detail } => {
            SilenceReason::UnsupportedCoeffRing {
                domain: CoeffDomain::Q,
                detail,
            }
        }
        other => map_algebra_err(other),
    })
}

pub(super) fn scalar_lit_to_fp(lit: &ScalarLit, p: &BigUint) -> Result<FpElem, SilenceReason> {
    let domain = CoeffDomain::Fp(p.clone());
    FpElem::from_scalar_lit_in_domain(lit, &domain).map_err(|e| {
        SilenceReason::from_algebra_with(e, |_| SilenceReason::UnsupportedCoeffRing {
            domain: domain.clone(),
            detail: "scalar literal incompatible with Fp modulus".to_owned(),
        })
    })
}

pub(super) fn solve_safe_scheme_q(
    spec: &SafeSchemeTaskSpec,
    _clauses: &mut Vec<MathClause>,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<SafeSchemeOutcomeDetail, SilenceReason> {
    let (vars, bindings) = build_vars_and_bindings(spec)?;
    let limits = crate::control::active_limits_rc();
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
    solve_single_location_generic(
        SingleLocationSolveCtx {
            spec,
            backend: &FieldGroebnerBackend { zero: Rat::zero() },
            vars: &vars,
            laws,
            ops,
            init_vecs,
            dual_vecs,
            limits: &limits,
            domain_label: "",
        },
        checks,
    )
}

pub(super) fn solve_safe_scheme_fp(
    spec: &SafeSchemeTaskSpec,
    modulus: &BigUint,
    _clauses: &mut Vec<MathClause>,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<SafeSchemeOutcomeDetail, SilenceReason> {
    let (vars, bindings) = build_vars_and_bindings(spec)?;
    let limits = crate::control::active_limits_rc();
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
    solve_single_location_generic(
        SingleLocationSolveCtx {
            spec,
            backend: &FieldGroebnerBackend { zero: zero_fp },
            vars: &vars,
            laws,
            ops,
            init_vecs,
            dual_vecs,
            limits: &limits,
            domain_label: "",
        },
        checks,
    )
}

pub(super) struct SingleLocationSolveCtx<'a, C: RingCoeff, B: SafeSchemeBackend<C>> {
    pub(super) spec: &'a SafeSchemeTaskSpec,
    pub(super) backend: &'a B,
    pub(super) vars: &'a VarOrder,
    pub(super) laws: Vec<Poly<C>>,
    pub(super) ops: Vec<OpRepls<C>>,
    pub(super) init_vecs: Vec<(String, Vec<C>)>,
    pub(super) dual_vecs: Vec<(String, Vec<C>, Vec<C>)>,
    pub(super) limits: &'a ShigureLimits,
    pub(super) domain_label: &'a str,
}

pub(super) fn solve_single_location_generic<C: RingCoeff, B: SafeSchemeBackend<C>>(
    ctx: SingleLocationSolveCtx<'_, C, B>,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<SafeSchemeOutcomeDetail, SilenceReason> {
    let SingleLocationSolveCtx {
        spec,
        backend,
        vars,
        laws,
        ops,
        init_vecs,
        dual_vecs,
        limits,
        domain_label,
    } = ctx;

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
                    .membership_cofactors(basis.as_ref(), &polys, &pulled, vars, limits)?
                    .is_none()
                {
                    let key = backend.normalize_dedup_key(&pulled);
                    if added
                        .iter()
                        .any(|e| backend.normalize_dedup_key(&e.poly) == key)
                    {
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

    let gen_polys: Vec<Poly<C>> = gens.iter().map(|g| g.poly.clone()).collect();
    let mut closure_identities = Vec::new();
    for (g_idx, g) in gens.iter().enumerate() {
        for op in &ops {
            let pulled = g.poly.substitute(&op.repls).map_err(map_algebra_err)?;
            limits
                .check_poly(&pulled, "safe_scheme_closure")
                .map_err(map_algebra_err)?;
            let cofactors = backend
                .membership_cofactors(final_basis.as_ref(), &gen_polys, &pulled, vars, limits)?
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

    let empty_witness = backend.empty_witness(final_basis.as_ref(), &gen_polys, vars, limits)?;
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
    let detail_msg = if domain_label.is_empty() {
        format!(
            "independently verified {} closure identity(ies) and {} state probe(s) without radical reduction",
            spec.operations.len() * gens.len(),
            spec.initial_states.len() + spec.dual_states.len()
        )
    } else {
        format!(
            "independently verified {} {domain_label} closure identity(ies) and {} state probe(s)",
            spec.operations.len() * gens.len(),
            spec.initial_states.len() + spec.dual_states.len()
        )
    };

    Ok(SafeSchemeOutcomeDetail {
        stabilizing_word_length: stage,
        ideal_generators: gens.iter().map(|g| g.poly.display(vars, order)).collect(),
        groebner_basis: backend.basis_displays(final_basis.as_ref(), &gen_polys, vars),
        non_reduced_preserved: true,
        scheme_is_empty,
        empty_witness,
        closure_identities,
        initial_state_results,
        dual_state_results,
        reevaluation: ReevalCheck {
            checked: true,
            matched,
            detail: detail_msg,
        },
        control_location_count: None,
        control_transition_count: None,
        control_location_ideals: Default::default(),
    })
}
