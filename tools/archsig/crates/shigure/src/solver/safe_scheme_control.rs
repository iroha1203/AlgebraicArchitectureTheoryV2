//! AAT 第24章 補題24.2(1)・問題24.8：有限制御位置直積上の多項式引き戻し昇鎖・最大安全スキーム計算核。

use super::safe_scheme::map_algebra_err;
use super::safe_scheme_control_eval::{
    CompiledControlTransition, ControlClosureIdentityInput, ControlDomainOps, ControlGenEntry,
    FpDomainOps, QDomainOps, ZDomainOps, evaluate_control_dual_states,
    evaluate_control_initial_states, pullback_across_transition, verify_control_closure_identity,
};
use super::safe_scheme_field::{FieldGroebnerBackend, SafeSchemeBackend};
use super::safe_scheme_z::ZSafeSchemeBackend;
use crate::algebra::MonomialOrder;
use crate::algebra::poly::Poly;
use crate::algebra::poly_expr::ExprBindings;
use crate::algebra::scalar::{FpElem, Rat, RingCoeff};
use crate::ir::provenance::MathClause;
use crate::ir::result::safe_scheme::SafeSchemeOutcomeDetail;
use crate::ir::result::{ApplicabilityCheck, ReevalCheck, SilenceReason};
use crate::ir::safe_scheme::SafeSchemeTaskSpec;
use crate::ir::term::CoeffDomain;
use crate::limits::{ShigureLimits, ShigureLimitsExt};
use std::collections::BTreeMap;

pub(super) fn solve_safe_scheme_control(
    spec: &SafeSchemeTaskSpec,
    clauses: &mut Vec<MathClause>,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<SafeSchemeOutcomeDetail, SilenceReason> {
    let limits = crate::control::active_limits_rc();
    if spec.control_locations.len() > limits.max_enum_points {
        let detail = format!(
            "control locations {} exceed max_enum_points ({})",
            spec.control_locations.len(),
            limits.max_enum_points
        );
        checks.push(ApplicabilityCheck::failed(
            "finite_control_piecewise_polynomial_operations",
            MathClause::AatCh24Prob24Dot8,
            &detail,
        ));
        return Err(SilenceReason::ResourceLimitExceeded {
            limit_name: "max_enum_points".to_owned(),
            limit: limits.max_enum_points as u64,
            observed: spec.control_locations.len() as u64,
            detail,
        });
    }
    let _ = clauses;

    match &spec.coeff_domain {
        CoeffDomain::Q => solve_control_generic(
            spec,
            &QDomainOps,
            &FieldGroebnerBackend { zero: Rat::zero() },
            &limits,
            checks,
        ),
        CoeffDomain::Fp(modulus) => {
            let zero_fp = FpElem::try_zero(modulus.clone()).map_err(|e| {
                SilenceReason::from_algebra_with(e, |_| SilenceReason::UnsupportedCoeffRing {
                    domain: CoeffDomain::Fp(modulus.clone()),
                    detail: format!("modulus `{modulus}` is not prime"),
                })
            })?;
            solve_control_generic(
                spec,
                &FpDomainOps {
                    modulus: modulus.clone(),
                    zero_fp: zero_fp.clone(),
                },
                &FieldGroebnerBackend { zero: zero_fp },
                &limits,
                checks,
            )
        }
        CoeffDomain::Z => solve_control_generic(
            spec,
            &ZDomainOps,
            &ZSafeSchemeBackend {
                display_raw_generators: false,
            },
            &limits,
            checks,
        ),
    }
}

fn solve_control_generic<C: RingCoeff, D: ControlDomainOps<C>, B: SafeSchemeBackend<C>>(
    spec: &SafeSchemeTaskSpec,
    dom: &D,
    backend: &B,
    limits: &ShigureLimits,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<SafeSchemeOutcomeDetail, SilenceReason> {
    let (state_vars, state_bindings) =
        ExprBindings::from_slices(&spec.vars, &[], &[]).map_err(map_algebra_err)?;
    let state_n = spec.vars.len();

    let mut loc_index = BTreeMap::new();
    for (idx, loc) in spec.control_locations.iter().enumerate() {
        loc_index.insert(loc.id.clone(), idx);
    }

    let mut loc_laws: Vec<Vec<Poly<C>>> = Vec::with_capacity(spec.control_locations.len());
    let mut gens_by_loc: Vec<Vec<ControlGenEntry<C>>> =
        vec![Vec::new(); spec.control_locations.len()];
    let mut total_gens = 0usize;

    for (loc_idx, loc) in spec.control_locations.iter().enumerate() {
        let mut parsed = Vec::with_capacity(loc.laws.len());
        for (law_idx, l_spec) in loc.laws.iter().enumerate() {
            let lp = dom.parse_expr(&l_spec.poly, &state_bindings)?;
            limits
                .check_poly(&lp, "safe_scheme_control_law_input")
                .map_err(map_algebra_err)?;
            if !lp.is_zero() {
                total_gens += 1;
                if total_gens > limits.max_safe_scheme_generators {
                    return Err(generator_limit_err(total_gens, limits, checks));
                }
                gens_by_loc[loc_idx].push(ControlGenEntry {
                    poly: lp.clone(),
                    word: Vec::new(),
                    law_name: l_spec.name.clone(),
                    base_law_idx: law_idx,
                    base_loc_idx: loc_idx,
                });
            }
            parsed.push(lp);
        }
        loc_laws.push(parsed);
    }

    let mut transitions = Vec::with_capacity(spec.control_transitions.len());
    let mut incoming_by_loc: Vec<Vec<usize>> = vec![Vec::new(); spec.control_locations.len()];
    for (t_idx, tr) in spec.control_transitions.iter().enumerate() {
        let (ext_vars, ext_bindings) =
            ExprBindings::from_slices(&spec.vars, &tr.arg_vars, &[]).map_err(map_algebra_err)?;
        let mut repls = Vec::with_capacity(state_n);
        for v in &spec.vars {
            let rp = dom.parse_expr(&tr.updates[v], &ext_bindings)?;
            limits
                .check_poly(&rp, "safe_scheme_control_op_input")
                .map_err(map_algebra_err)?;
            repls.push(rp);
        }
        let from_idx = loc_index[&tr.from_location];
        let to_idx = loc_index[&tr.to_location];
        incoming_by_loc[to_idx].push(t_idx);
        transitions.push(CompiledControlTransition {
            name: tr.name.clone(),
            from_idx,
            to_idx,
            from_id: tr.from_location.clone(),
            to_id: tr.to_location.clone(),
            arg_vars: tr.arg_vars.clone(),
            ext_vars,
            repls,
        });
    }

    let num_locs = spec.control_locations.len();
    let mut bases: Vec<Option<B::Basis>> = (0..num_locs).map(|_| None).collect();
    let mut dirty = vec![true; num_locs];
    let mut frontier: Vec<Vec<usize>> = gens_by_loc
        .iter()
        .map(|gs| (0..gs.len()).collect())
        .collect();
    let mut stage = 0usize;

    loop {
        crate::control::check_cancelled("safe_scheme_control_loop").map_err(map_algebra_err)?;
        for loc_idx in 0..num_locs {
            if dirty[loc_idx] {
                let polys: Vec<Poly<C>> = gens_by_loc[loc_idx]
                    .iter()
                    .map(|g| g.poly.clone())
                    .collect();
                bases[loc_idx] = backend.build_basis(&polys, &state_vars, limits)?;
                dirty[loc_idx] = false;
            }
        }
        if transitions.is_empty() || frontier.iter().all(Vec::is_empty) {
            break;
        }

        let mut added_by_loc: Vec<Vec<ControlGenEntry<C>>> = vec![Vec::new(); num_locs];
        let mut next_total = total_gens;
        for to_loc in 0..num_locs {
            for &g_idx in &frontier[to_loc] {
                let g_entry = &gens_by_loc[to_loc][g_idx];
                for &t_idx in &incoming_by_loc[to_loc] {
                    let tr = &transitions[t_idx];
                    let from_loc = tr.from_idx;
                    let (_pulled, slices) =
                        pullback_across_transition(&g_entry.poly, tr, state_n, limits)?;
                    let from_polys: Vec<Poly<C>> = gens_by_loc[from_loc]
                        .iter()
                        .map(|g| g.poly.clone())
                        .collect();
                    for (_arg_exp, slice_poly) in slices {
                        if backend
                            .membership_cofactors(
                                bases[from_loc].as_ref(),
                                &from_polys,
                                &slice_poly,
                                &state_vars,
                                limits,
                            )?
                            .is_some()
                        {
                            continue;
                        }
                        let norm = backend.normalize_dedup_key(&slice_poly);
                        if added_by_loc[from_loc]
                            .iter()
                            .any(|e| backend.normalize_dedup_key(&e.poly) == norm)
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
                        next_total += 1;
                        if next_total > limits.max_safe_scheme_generators {
                            return Err(generator_limit_err(next_total, limits, checks));
                        }
                        let mut word = Vec::with_capacity(1 + g_entry.word.len());
                        word.push(t_idx);
                        word.extend_from_slice(&g_entry.word);
                        added_by_loc[from_loc].push(ControlGenEntry {
                            poly: slice_poly,
                            word,
                            law_name: g_entry.law_name.clone(),
                            base_law_idx: g_entry.base_law_idx,
                            base_loc_idx: g_entry.base_loc_idx,
                        });
                    }
                }
            }
        }

        if added_by_loc.iter().all(Vec::is_empty) {
            break;
        }
        total_gens = next_total;
        for loc_idx in 0..num_locs {
            let added = std::mem::take(&mut added_by_loc[loc_idx]);
            if added.is_empty() {
                frontier[loc_idx].clear();
            } else {
                let start = gens_by_loc[loc_idx].len();
                gens_by_loc[loc_idx].extend(added);
                frontier[loc_idx] = (start..gens_by_loc[loc_idx].len()).collect();
                dirty[loc_idx] = true;
            }
        }
        stage += 1;
    }

    checks.push(ApplicabilityCheck::passed(
        "safe_scheme_bounds",
        MathClause::AatCh24Thm24Dot4,
    ));

    // 全制御位置・全遷移に対する引き戻し閉包恒等式の独立再展開検算。
    let mut closure_identities = Vec::new();
    for tr in &transitions {
        let from_polys: Vec<Poly<C>> = gens_by_loc[tr.from_idx]
            .iter()
            .map(|g| g.poly.clone())
            .collect();
        for (g_idx, g_entry) in gens_by_loc[tr.to_idx].iter().enumerate() {
            let (pulled_ext, slices) =
                pullback_across_transition(&g_entry.poly, tr, state_n, limits)?;
            let mut slice_cofactors = Vec::with_capacity(slices.len());
            for (arg_exp, slice_poly) in slices {
                let cofs = backend
                    .membership_cofactors(
                        bases[tr.from_idx].as_ref(),
                        &from_polys,
                        &slice_poly,
                        &state_vars,
                        limits,
                    )?
                    .ok_or_else(|| SilenceReason::FiniteEnumerationOutOfScope {
                        detail: format!(
                            "internal error: generator {g_idx} pullback along `{}` not in stabilized ideal at `{}`",
                            tr.name, tr.from_id
                        ),
                    })?;
                slice_cofactors.push((arg_exp, cofs));
            }
            closure_identities.push(verify_control_closure_identity(
                tr,
                ControlClosureIdentityInput {
                    gen_idx: g_idx,
                    gen_poly: &g_entry.poly,
                    pulled_ext: &pulled_ext,
                    slices_with_cofactors: &slice_cofactors,
                    basis_gens: &from_polys,
                    state_vars: &state_vars,
                    limits,
                },
            )?);
        }
    }

    let order = MonomialOrder::Grevlex;
    let mut control_location_ideals = BTreeMap::new();
    let mut flat_gens = Vec::new();
    let mut flat_basis = Vec::new();
    let mut any_empty_witness = None;
    let mut all_empty = !spec.control_locations.is_empty();
    let mut empty_verified = true;

    for (loc_idx, loc) in spec.control_locations.iter().enumerate() {
        let loc_polys: Vec<Poly<C>> = gens_by_loc[loc_idx]
            .iter()
            .map(|g| g.poly.clone())
            .collect();
        let disp: Vec<String> = loc_polys
            .iter()
            .map(|p| p.display(&state_vars, order))
            .collect();
        for d in &disp {
            flat_gens.push(format!("{}: {d}", loc.id));
        }
        control_location_ideals.insert(loc.id.clone(), disp);
        for b_str in backend.basis_displays(bases[loc_idx].as_ref(), &loc_polys, &state_vars) {
            flat_basis.push(format!("{}: {b_str}", loc.id));
        }
        let ew = backend.empty_witness(bases[loc_idx].as_ref(), &loc_polys, &state_vars, limits)?;
        if let Some(w) = ew {
            empty_verified &= w.verified;
            if any_empty_witness.is_none() {
                any_empty_witness = Some(w);
            }
        } else {
            all_empty = false;
        }
    }

    let initial_state_results = evaluate_control_initial_states(
        spec,
        &loc_index,
        &loc_laws,
        &transitions,
        &gens_by_loc,
        dom,
        limits,
    )?;
    let dual_state_results = evaluate_control_dual_states(
        spec,
        &loc_index,
        &loc_laws,
        &transitions,
        &gens_by_loc,
        dom,
        limits,
    )?;

    let matched = closure_identities.iter().all(|c| c.verified)
        && initial_state_results.iter().all(|r| r.verified)
        && dual_state_results.iter().all(|r| r.verified)
        && empty_verified;
    let closure_count = closure_identities.len();

    Ok(SafeSchemeOutcomeDetail {
        stabilizing_word_length: stage,
        ideal_generators: flat_gens,
        groebner_basis: flat_basis,
        non_reduced_preserved: true,
        scheme_is_empty: all_empty,
        empty_witness: if all_empty { any_empty_witness } else { None },
        closure_identities,
        initial_state_results,
        dual_state_results,
        reevaluation: ReevalCheck {
            checked: true,
            matched,
            detail: format!(
                "independently verified {closure_count} control closure identity(ies) across {num_locs} location(s) and {} transition(s)",
                transitions.len()
            ),
        },
        control_location_count: Some(num_locs),
        control_transition_count: Some(transitions.len()),
        control_location_ideals,
    })
}

fn generator_limit_err(
    observed: usize,
    limits: &ShigureLimits,
    checks: &mut Vec<ApplicabilityCheck>,
) -> SilenceReason {
    let detail = format!(
        "safe_scheme generators {observed} exceed max_safe_scheme_generators ({})",
        limits.max_safe_scheme_generators
    );
    checks.push(ApplicabilityCheck::failed(
        "safe_scheme_bounds",
        MathClause::AatCh24Thm24Dot4,
        &detail,
    ));
    SilenceReason::ResourceLimitExceeded {
        limit_name: "max_safe_scheme_generators".to_owned(),
        limit: limits.max_safe_scheme_generators as u64,
        observed: observed as u64,
        detail,
    }
}
