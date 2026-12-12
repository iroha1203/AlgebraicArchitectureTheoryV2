//! 商環上の ideal 所属判定（G-141 D5 の有限層別、AC5(a)、$\mathbb{Q}$・$\mathbb{F}_p$ 共通化）。
//!
//! 状態変数 `y` とパラメータ変数 `c` の多項式環 `K[c, y]` において、
//! 状態 ideal への所属条件を ambient 多項式零へ暗黙に強めず、
//! 先頭 `y` 係数の零化／可逆分岐によって局所閉層 `⋃ (V(eqs) ∩ D(invs))` を計算する。

use crate::algebra::MonomialOrder;
use crate::algebra::groebner_field::{GroebnerBasisField, rabinowitsch_solve_field_with_limits};
use crate::algebra::poly::{AlgebraError, Monomial, Poly, VarOrder};
use crate::algebra::scalar::{FpElem, Rat};
use crate::algebra::syzygy::FieldCoeff;
use crate::ir::result::SilenceReason;
use crate::limits::{ShigureLimits, ShigureLimitsExt};
use std::collections::BTreeMap;

/// 層別分岐の安全上限および単一枝上の `y` 方向 Gröbner 補完における S-pair 処理上限。
pub use crate::limits::{DEFAULT_MAX_QUOTIENT_BRANCHES, DEFAULT_MAX_QUOTIENT_Y_PAIRS};

/// 体 `F` の商環上で ideal 所属が成立する局所閉層 `V(equations) ∩ D(invertibles)`（G-141 D5）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuotientStratumField<F: FieldCoeff> {
    pub equations: Vec<Poly<F>>,
    pub invertibles: Vec<Poly<F>>,
}

/// $\mathbb{Q}$ 上の商環所属層。
pub type QuotientStratum = QuotientStratumField<Rat>;

/// $\mathbb{F}_p$ 上の商環所属層。
pub type QuotientStratumFp = QuotientStratumField<FpElem>;

/// 状態単項式ごとのパラメータ多項式係数 `sum_alpha c_alpha(c) * y^alpha`。
type StatePoly<F> = BTreeMap<Monomial, Poly<F>>;

/// $\mathbb{Q}$ 上の商環 ideal 所属判定（G-141 D5 有限層別、AC5(a)）。
///
/// 変数順序は先頭 `state_count` 個が状態変数 `y`、残りが `param_vars` の変数 `c` であるとする。
pub fn quotient_membership_locus(
    target: &Poly<Rat>,
    source_ideal: &[Poly<Rat>],
    state_count: usize,
    param_vars: &VarOrder,
) -> Result<Vec<QuotientStratum>, SilenceReason> {
    let limits = crate::control::active_limits_rc();
    quotient_membership_locus_field_with_limits(
        target,
        source_ideal,
        state_count,
        param_vars,
        &Rat::zero(),
        &limits,
    )
}

/// 体 `F: FieldCoeff`（`Q`・`F_p`）上の商環所属ローカス `⋃ (V(eqs) ∩ D(invs))` を厳密計算する。
pub fn quotient_membership_locus_field_with_limits<F: FieldCoeff>(
    target: &Poly<F>,
    source_ideal: &[Poly<F>],
    state_count: usize,
    param_vars: &VarOrder,
    zero_coeff: &F,
    limits: &ShigureLimits,
) -> Result<Vec<QuotientStratumField<F>>, SilenceReason> {
    let total_vars = state_count + param_vars.len();
    if target.num_vars() != total_vars || source_ideal.iter().any(|g| g.num_vars() != total_vars) {
        return Err(SilenceReason::QuotientIdealOutOfScope {
            detail: "variable count mismatch between state/parameter ring and quotient polynomials"
                .to_owned(),
        });
    }

    let mut strata = Vec::new();
    let mut visited_branches = 0usize;
    let target_y = split_to_state_poly(target, state_count, param_vars.len(), zero_coeff);
    let gens_y: Vec<StatePoly<F>> = source_ideal
        .iter()
        .map(|g| split_to_state_poly(g, state_count, param_vars.len(), zero_coeff))
        .collect();

    let mut ctx = StratifyCtx {
        param_vars,
        zero_coeff,
        limits,
        out: &mut strata,
        visited: &mut visited_branches,
    };
    stratify_quotient_branch(&target_y, &gens_y, vec![], vec![], &mut ctx)?;
    Ok(strata)
}

struct StratifyCtx<'a, F: FieldCoeff> {
    param_vars: &'a VarOrder,
    zero_coeff: &'a F,
    limits: &'a ShigureLimits,
    out: &'a mut Vec<QuotientStratumField<F>>,
    visited: &'a mut usize,
}

fn split_to_state_poly<F: FieldCoeff>(
    poly: &Poly<F>,
    state_count: usize,
    param_count: usize,
    zero_coeff: &F,
) -> StatePoly<F> {
    let mut out: StatePoly<F> = BTreeMap::new();
    for (mono, coeff) in poly.terms() {
        let y_mono = Monomial::from_exps(mono.exps()[..state_count].to_vec());
        let c_mono = Monomial::from_exps(mono.exps()[state_count..].to_vec());
        let entry = out
            .entry(y_mono)
            .or_insert_with(|| Poly::zero(param_count, zero_coeff.clone()));
        entry.add_term(c_mono, coeff.clone());
    }
    out.retain(|_, c| !c.is_zero());
    out
}

fn reduce_state_poly<F: FieldCoeff>(
    sp: &StatePoly<F>,
    param_gb: &GroebnerBasisField<F>,
    limits: &ShigureLimits,
) -> Result<StatePoly<F>, AlgebraError> {
    let mut out = BTreeMap::new();
    for (y_mono, c_poly) in sp {
        let red = param_gb.normal_form_with_limits(c_poly, limits)?;
        if !red.is_zero() {
            out.insert(y_mono.clone(), red);
        }
    }
    Ok(out)
}

fn leading_state_term<F: FieldCoeff>(sp: &StatePoly<F>) -> Option<(&Monomial, &Poly<F>)> {
    sp.iter()
        .max_by(|(m1, _), (m2, _)| m1.cmp_order(m2, MonomialOrder::Grevlex))
}

fn state_poly_scale<F: FieldCoeff>(
    sp: &StatePoly<F>,
    factor: &Poly<F>,
    limits: &ShigureLimits,
) -> Result<StatePoly<F>, AlgebraError> {
    if factor.is_zero() {
        return Ok(BTreeMap::new());
    }
    let mut out = BTreeMap::new();
    for (m, c) in sp {
        let prod = c.checked_mul_bounded(factor, limits, "quotient state_poly_scale")?;
        if !prod.is_zero() {
            out.insert(m.clone(), prod);
            limits.check_poly_terms(out.len(), "quotient state_poly_scale")?;
        }
    }
    Ok(out)
}

fn state_poly_sub_mul<F: FieldCoeff>(
    lhs: &StatePoly<F>,
    rhs: &StatePoly<F>,
    y_shift: &Monomial,
    c_factor: &Poly<F>,
    ctx: &StratifyCtx<'_, F>,
) -> Result<StatePoly<F>, AlgebraError> {
    let mut out = lhs.clone();
    if c_factor.is_zero() {
        return Ok(out);
    }
    let param_count = ctx.param_vars.len();
    for (m, c) in rhs {
        let shifted = m
            .checked_mul(y_shift)
            .ok_or_else(|| AlgebraError::OutOfScope {
                detail: "state monomial exponent addition overflowed u32".to_owned(),
            })?;
        let sub_val = c.checked_mul_bounded(c_factor, ctx.limits, "quotient state_poly_sub_mul")?;
        let entry = out
            .entry(shifted)
            .or_insert_with(|| Poly::zero(param_count, ctx.zero_coeff.clone()));
        *entry = entry.checked_sub_bounded(&sub_val, ctx.limits, "quotient state_poly_sub_mul")?;
        ctx.limits
            .check_poly_terms(out.len(), "quotient state_poly_sub_mul")?;
    }
    out.retain(|_, c| !c.is_zero());
    Ok(out)
}

/// 現在の枝上で多項式 `p(c)` が零になり得るか（`V(eqs, p) ∩ D(invs)` が非空か）を判定する。
fn can_vanish_on_branch<F: FieldCoeff>(
    p: &Poly<F>,
    eqs: &[Poly<F>],
    invs: &[Poly<F>],
    ctx: &StratifyCtx<'_, F>,
) -> Result<bool, AlgebraError> {
    if p.is_constant() {
        return Ok(p.is_zero());
    }
    let mut with_p = eqs.to_vec();
    with_p.push(p.clone());
    let rab = rabinowitsch_solve_field_with_limits(
        &with_p,
        invs,
        ctx.param_vars,
        ctx.zero_coeff.clone(),
        ctx.limits,
    )?;
    Ok(!rab.is_empty_over_closure)
}

fn map_out_of_scope(e: AlgebraError) -> SilenceReason {
    SilenceReason::from_algebra_with(e, |err| SilenceReason::QuotientIdealOutOfScope {
        detail: err.to_string(),
    })
}

fn stratify_quotient_branch<F: FieldCoeff>(
    target: &StatePoly<F>,
    gens: &[StatePoly<F>],
    eqs: Vec<Poly<F>>,
    invs: Vec<Poly<F>>,
    ctx: &mut StratifyCtx<'_, F>,
) -> Result<(), SilenceReason> {
    crate::control::check_cancelled_silence("quotient_stratify")?;
    *ctx.visited += 1;
    let max_branches = ctx.limits.max_quotient_branches;
    if *ctx.visited > max_branches {
        return Err(SilenceReason::ResourceLimitExceeded {
            limit_name: "max_quotient_branches".to_owned(),
            limit: max_branches as u64,
            observed: *ctx.visited as u64,
            detail: format!(
                "parametric quotient stratification exceeded branch limit ({max_branches})"
            ),
        });
    }

    let rab = rabinowitsch_solve_field_with_limits(
        &eqs,
        &invs,
        ctx.param_vars,
        ctx.zero_coeff.clone(),
        ctx.limits,
    )
    .map_err(map_out_of_scope)?;
    if rab.is_empty_over_closure {
        return Ok(());
    }
    let clean_eqs = rab.parameter_equations;
    let param_gb = GroebnerBasisField::compute_with_limits(
        &clean_eqs,
        ctx.param_vars.clone(),
        MonomialOrder::Grevlex,
        ctx.zero_coeff.clone(),
        ctx.limits,
    )
    .map_err(map_out_of_scope)?;

    let red_target = reduce_state_poly(target, &param_gb, ctx.limits).map_err(map_out_of_scope)?;
    let mut red_gens: Vec<StatePoly<F>> = Vec::new();
    for g in gens {
        let rg = reduce_state_poly(g, &param_gb, ctx.limits).map_err(map_out_of_scope)?;
        if !rg.is_empty() {
            red_gens.push(rg);
        }
    }

    if red_target.is_empty() {
        ctx.out.push(QuotientStratumField {
            equations: clean_eqs,
            invertibles: invs,
        });
        return Ok(());
    }

    if red_gens.is_empty() {
        let mut final_eqs = clean_eqs;
        final_eqs.extend(red_target.into_values());
        let final_rab = rabinowitsch_solve_field_with_limits(
            &final_eqs,
            &invs,
            ctx.param_vars,
            ctx.zero_coeff.clone(),
            ctx.limits,
        )
        .map_err(map_out_of_scope)?;
        if !final_rab.is_empty_over_closure {
            ctx.out.push(QuotientStratumField {
                equations: final_rab.parameter_equations,
                invertibles: invs,
            });
        }
        return Ok(());
    }

    // 先頭 y 係数がこの枝上で消え得る生成元があれば、閉枝 V(lc) と開枝 D(lc) に分岐する。
    for g in &red_gens {
        if let Some((_, lc)) = leading_state_term(g)
            && can_vanish_on_branch(lc, &clean_eqs, &invs, ctx).map_err(map_out_of_scope)?
        {
            let mut closed_eqs = clean_eqs.clone();
            closed_eqs.push(lc.clone());
            stratify_quotient_branch(&red_target, &red_gens, closed_eqs, invs.clone(), ctx)?;
            let mut open_invs = invs;
            if !open_invs.contains(lc) {
                open_invs.push(lc.clone());
            }
            return stratify_quotient_branch(&red_target, &red_gens, clean_eqs, open_invs, ctx);
        }
    }

    // 全生成元の先頭 y 係数がこの枝上で可逆。y 方向の S 多項式補完を行う。
    let mut pairs: Vec<(usize, usize)> = Vec::new();
    for i in 0..red_gens.len() {
        for j in (i + 1)..red_gens.len() {
            pairs.push((i, j));
        }
    }
    let mut pair_steps = 0usize;
    let max_y_pairs = ctx.limits.max_quotient_y_pairs;
    while let Some((i, j)) = pairs.pop() {
        crate::control::check_cancelled_silence("quotient_stratify")?;
        pair_steps += 1;
        if pair_steps > max_y_pairs {
            return Err(SilenceReason::ResourceLimitExceeded {
                limit_name: "max_quotient_y_pairs".to_owned(),
                limit: max_y_pairs as u64,
                observed: pair_steps as u64,
                detail: format!(
                    "parametric y-Groebner completion exceeded pair limit ({max_y_pairs})"
                ),
            });
        }
        let Some((lm_i, lc_i)) = leading_state_term(&red_gens[i]) else {
            continue;
        };
        let Some((lm_j, lc_j)) = leading_state_term(&red_gens[j]) else {
            continue;
        };
        if lm_i.gcd_is_one(lm_j) {
            continue;
        }
        let lcm = lm_i.lcm(lm_j);
        let shift_i = lcm.div_exact(lm_i).expect("lcm divisible by lm_i");
        let shift_j = lcm.div_exact(lm_j).expect("lcm divisible by lm_j");
        let s_lhs = state_poly_sub_mul(&BTreeMap::new(), &red_gens[i], &shift_i, &lc_j.neg(), ctx)
            .map_err(map_out_of_scope)?;
        let s_raw = state_poly_sub_mul(&s_lhs, &red_gens[j], &shift_j, lc_i, ctx)
            .map_err(map_out_of_scope)?;
        let s_red = pseudo_reduce_state_poly(&s_raw, &red_gens, &param_gb, ctx)
            .map_err(map_out_of_scope)?;
        if !s_red.is_empty() {
            if let Some((_, new_lc_ref)) = leading_state_term(&s_red) {
                let new_lc = new_lc_ref.clone();
                if can_vanish_on_branch(&new_lc, &clean_eqs, &invs, ctx)
                    .map_err(map_out_of_scope)?
                {
                    red_gens.push(s_red);
                    let mut closed_eqs = clean_eqs.clone();
                    closed_eqs.push(new_lc.clone());
                    stratify_quotient_branch(
                        &red_target,
                        &red_gens,
                        closed_eqs,
                        invs.clone(),
                        ctx,
                    )?;
                    let mut open_invs = invs;
                    if !open_invs.contains(&new_lc) {
                        open_invs.push(new_lc);
                    }
                    return stratify_quotient_branch(
                        &red_target,
                        &red_gens,
                        clean_eqs,
                        open_invs,
                        ctx,
                    );
                }
            }
            let new_idx = red_gens.len();
            for prev in 0..new_idx {
                pairs.push((prev, new_idx));
            }
            red_gens.push(s_red);
        }
    }

    // 完成した y-Gröbner 基底で target を疑似簡約し、残った全 y 単項式係数を 0 に等置する。
    let rem = pseudo_reduce_state_poly(&red_target, &red_gens, &param_gb, ctx)
        .map_err(map_out_of_scope)?;
    let mut final_eqs = clean_eqs;
    final_eqs.extend(rem.into_values());
    let final_rab = rabinowitsch_solve_field_with_limits(
        &final_eqs,
        &invs,
        ctx.param_vars,
        ctx.zero_coeff.clone(),
        ctx.limits,
    )
    .map_err(map_out_of_scope)?;
    if !final_rab.is_empty_over_closure {
        ctx.out.push(QuotientStratumField {
            equations: final_rab.parameter_equations,
            invertibles: invs,
        });
    }
    Ok(())
}

fn pseudo_reduce_state_poly<F: FieldCoeff>(
    target: &StatePoly<F>,
    basis: &[StatePoly<F>],
    param_gb: &GroebnerBasisField<F>,
    ctx: &StratifyCtx<'_, F>,
) -> Result<StatePoly<F>, AlgebraError> {
    let mut cur = reduce_state_poly(target, param_gb, ctx.limits)?;
    let mut rem = BTreeMap::new();
    let mut steps = 0usize;
    while let Some((lm_cur, lc_cur)) = leading_state_term(&cur) {
        steps += 1;
        if steps & 31 == 0 {
            crate::control::check_cancelled("quotient_pseudo_reduce")?;
        }
        let lm_cur = lm_cur.clone();
        let lc_cur = lc_cur.clone();
        let mut divided = false;
        for g in basis {
            if let Some((lm_g, lc_g)) = leading_state_term(g)
                && let Some(shift) = lm_cur.div_exact(lm_g)
            {
                let scaled = state_poly_scale(&cur, lc_g, ctx.limits)?;
                let next = state_poly_sub_mul(&scaled, g, &shift, &lc_cur, ctx)?;
                cur = reduce_state_poly(&next, param_gb, ctx.limits)?;
                // 不変条件 `u * target ≡ cur + rem (mod basis)` を保つため、
                // `cur` を `lc_g` 倍したときは退避済みの `rem` も同じ単元 `lc_g` 倍する。
                if !rem.is_empty() {
                    let scaled_rem = state_poly_scale(&rem, lc_g, ctx.limits)?;
                    rem = reduce_state_poly(&scaled_rem, param_gb, ctx.limits)?;
                }
                divided = true;
                break;
            }
        }
        if !divided {
            cur.remove(&lm_cur);
            rem.insert(lm_cur, lc_cur);
        }
    }
    Ok(rem)
}
