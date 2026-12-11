//! 第24章 問題 24.8：有限制御区分多項式操作の多項式引き戻し展開・初期状態／双対プローブ評価・引数抽出。

use super::safe_scheme::{eval_dual_poly, map_algebra_err};
use super::safe_scheme_field::{scalar_lit_to_fp, scalar_lit_to_rat};
use super::safe_scheme_z::scalar_lit_to_z;
use crate::algebra::MonomialOrder;
use crate::algebra::poly::{Monomial, Poly, VarOrder};
use crate::algebra::poly_expr::ExprBindings;
use crate::algebra::scalar::{FpElem, Rat, RingCoeff};
use crate::ir::result::SilenceReason;
use crate::ir::result::safe_scheme::{
    SafeSchemeClosureIdentity, SafeSchemeDualStateResult, SafeSchemeStateResult,
};
use crate::ir::safe_scheme::SafeSchemeTaskSpec;
use crate::ir::term::{PolyExpr, ScalarLit};
use crate::limits::{ShigureLimits, ShigureLimitsExt};
use num_bigint::{BigInt, BigUint};
use num_traits::Zero;
use std::collections::BTreeMap;

pub(super) struct PeelCandidates<C> {
    pub(super) values: Vec<C>,
    pub(super) truncated_by_limit: bool,
}

/// 有限制御判定核が利用する係数環演算の共通トレイト。
pub(super) trait ControlDomainOps<C: RingCoeff> {
    fn zero_coeff(&self) -> C;
    fn parse_expr(
        &self,
        expr: &PolyExpr,
        bindings: &ExprBindings,
    ) -> Result<Poly<C>, SilenceReason>;
    fn lit_to_coeff(&self, lit: &ScalarLit) -> Result<C, SilenceReason>;
    fn peel_candidates(&self, deg: u64, max_enum_points: usize) -> PeelCandidates<C>;
}

pub(super) struct QDomainOps;
pub(super) struct ZDomainOps;
pub(super) struct FpDomainOps {
    pub(super) modulus: BigUint,
    pub(super) zero_fp: FpElem,
}

fn alternating_small_ints(deg: u64, limit: usize) -> Vec<i64> {
    let want = usize::try_from(deg.saturating_add(1))
        .unwrap_or(limit)
        .min(limit)
        .max(1);
    let mut out = Vec::with_capacity(want.min(limit));
    out.push(0);
    let mut k = 1i64;
    while out.len() < want {
        out.push(k);
        if out.len() < want {
            out.push(-k);
        }
        k += 1;
    }
    out
}

impl ControlDomainOps<Rat> for QDomainOps {
    fn zero_coeff(&self) -> Rat {
        Rat::zero()
    }

    fn parse_expr(
        &self,
        expr: &PolyExpr,
        bindings: &ExprBindings,
    ) -> Result<Poly<Rat>, SilenceReason> {
        Poly::from_expr_q(expr, bindings).map_err(map_algebra_err)
    }

    fn lit_to_coeff(&self, lit: &ScalarLit) -> Result<Rat, SilenceReason> {
        scalar_lit_to_rat(lit)
    }

    fn peel_candidates(&self, deg: u64, max_enum_points: usize) -> PeelCandidates<Rat> {
        let cap = max_enum_points.max(1);
        let values = alternating_small_ints(deg, cap)
            .into_iter()
            .map(|n| Rat::from_int(BigInt::from(n)))
            .collect();
        let truncated_by_limit = deg.saturating_add(1) > u64::try_from(cap).unwrap_or(u64::MAX);
        PeelCandidates {
            values,
            truncated_by_limit,
        }
    }
}

impl ControlDomainOps<BigInt> for ZDomainOps {
    fn zero_coeff(&self) -> BigInt {
        BigInt::zero()
    }

    fn parse_expr(
        &self,
        expr: &PolyExpr,
        bindings: &ExprBindings,
    ) -> Result<Poly<BigInt>, SilenceReason> {
        Poly::from_expr_z(expr, bindings).map_err(map_algebra_err)
    }

    fn lit_to_coeff(&self, lit: &ScalarLit) -> Result<BigInt, SilenceReason> {
        scalar_lit_to_z(lit)
    }

    fn peel_candidates(&self, deg: u64, max_enum_points: usize) -> PeelCandidates<BigInt> {
        let cap = max_enum_points.max(1);
        let values = alternating_small_ints(deg, cap)
            .into_iter()
            .map(BigInt::from)
            .collect();
        let truncated_by_limit = deg.saturating_add(1) > u64::try_from(cap).unwrap_or(u64::MAX);
        PeelCandidates {
            values,
            truncated_by_limit,
        }
    }
}

impl ControlDomainOps<FpElem> for FpDomainOps {
    fn zero_coeff(&self) -> FpElem {
        self.zero_fp.clone()
    }

    fn parse_expr(
        &self,
        expr: &PolyExpr,
        bindings: &ExprBindings,
    ) -> Result<Poly<FpElem>, SilenceReason> {
        Poly::from_expr_fp(expr, bindings, &self.modulus).map_err(map_algebra_err)
    }

    fn lit_to_coeff(&self, lit: &ScalarLit) -> Result<FpElem, SilenceReason> {
        scalar_lit_to_fp(lit, &self.modulus)
    }

    fn peel_candidates(&self, deg: u64, max_enum_points: usize) -> PeelCandidates<FpElem> {
        let limit = max_enum_points.max(1);
        let deg_need = usize::try_from(deg.saturating_add(1)).unwrap_or(usize::MAX);
        let mod_need = usize::try_from(&self.modulus).unwrap_or(usize::MAX);
        let want = deg_need.min(mod_need);
        let (top, truncated_by_limit) = if want <= limit {
            (want, false)
        } else {
            (limit, true)
        };
        let values = (0..top)
            .map(|v| FpElem::from_checked_prime(BigInt::from(v), self.modulus.clone()))
            .collect();
        PeelCandidates {
            values,
            truncated_by_limit,
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct ControlGenEntry<C: RingCoeff> {
    pub(super) poly: Poly<C>,
    /// 基点制御位置から違反先までの **実行順** 遷移インデックス列 `[e_1, ..., e_l]`。
    pub(super) word: Vec<usize>,
    pub(super) law_name: String,
    pub(super) base_law_idx: usize,
    pub(super) base_loc_idx: usize,
}

#[derive(Clone, Debug)]
pub(super) struct CompiledControlTransition<C: RingCoeff> {
    pub(super) name: String,
    pub(super) from_idx: usize,
    pub(super) to_idx: usize,
    pub(super) from_id: String,
    pub(super) to_id: String,
    pub(super) arg_vars: Vec<String>,
    pub(super) ext_vars: VarOrder,
    /// `state_vars.len() + arg_vars.len()` 変数の更新式（最初の `N` 変数分）。
    pub(super) repls: Vec<Poly<C>>,
}

/// 状態空間 $R[x]$ の多項式を末尾へ `extra_args` 個のゼロ指数を補って $R[x, u_e]$ へ埋め込む。
pub(super) fn embed_state_poly_with_args<C: RingCoeff>(
    poly: &Poly<C>,
    extra_args: usize,
) -> Poly<C> {
    if extra_args == 0 {
        return poly.clone();
    }
    let state_n = poly.num_vars();
    let mut out = Poly::zero(state_n + extra_args, poly.zero_coeff().clone());
    for (mono, coeff) in poly.terms() {
        let mut exps = mono.exps().to_vec();
        exps.resize(state_n + extra_args, 0);
        out.add_term(Monomial::from_exps(exps), coeff.clone());
    }
    out
}

/// 引き戻し多項式 $h(x, u_e) \in R[x, u_e]$ を引数単項式 $u_e^\gamma$ ごとに分解する。
pub(super) fn split_by_arg_monomials<C: RingCoeff>(
    pulled: &Poly<C>,
    state_n: usize,
) -> Vec<(Vec<u32>, Poly<C>)> {
    let mut buckets: BTreeMap<Vec<u32>, Poly<C>> = BTreeMap::new();
    for (mono, coeff) in pulled.terms() {
        let exps = mono.exps();
        let state_exps = exps[..state_n].to_vec();
        let arg_exps = exps[state_n..].to_vec();
        buckets
            .entry(arg_exps)
            .or_insert_with(|| Poly::zero(state_n, pulled.zero_coeff().clone()))
            .add_term(Monomial::from_exps(state_exps), coeff.clone());
    }
    buckets.into_iter().filter(|(_, p)| !p.is_zero()).collect()
}

pub(super) type ArgSlice<C> = (Vec<u32>, Poly<C>);
pub(super) type PullbackResult<C> = (Poly<C>, Vec<ArgSlice<C>>);

/// $R[x]$ の生成元 $g \in \text{gens}[c']$ を遷移 $e: c \to c'$ 沿いに引き戻す（戻り値は $(h(x, u_e), \{(u_e^\gamma, h_\gamma(x))\})$）。
pub(super) fn pullback_across_transition<C: RingCoeff>(
    poly: &Poly<C>,
    tr: &CompiledControlTransition<C>,
    state_n: usize,
    limits: &ShigureLimits,
) -> Result<PullbackResult<C>, SilenceReason> {
    let pulled = poly.substitute(&tr.repls).map_err(map_algebra_err)?;
    limits
        .check_poly(&pulled, "safe_scheme_control_pullback")
        .map_err(map_algebra_err)?;
    let slices = split_by_arg_monomials(&pulled, state_n);
    Ok((pulled, slices))
}

/// `verify_control_closure_identity` への入力束。
pub(super) struct ControlClosureIdentityInput<'a, C: RingCoeff> {
    pub(super) gen_idx: usize,
    pub(super) gen_poly: &'a Poly<C>,
    pub(super) pulled_ext: &'a Poly<C>,
    pub(super) slices_with_cofactors: &'a [(Vec<u32>, Vec<Poly<C>>)],
    pub(super) basis_gens: &'a [Poly<C>],
    pub(super) state_vars: &'a VarOrder,
    pub(super) limits: &'a ShigureLimits,
}

/// 各 $\gamma$ に得られた $R[x]$ 上の補因子族 $a_{\gamma, j}(x)$ を $p_j(x, u_e) = \sum_\gamma a_{\gamma, j}(x) u_e^\gamma$ へ再統合し、検算済み `SafeSchemeClosureIdentity` を構成する。
pub(super) fn verify_control_closure_identity<C: RingCoeff>(
    tr: &CompiledControlTransition<C>,
    input: ControlClosureIdentityInput<'_, C>,
) -> Result<SafeSchemeClosureIdentity, SilenceReason> {
    let ControlClosureIdentityInput {
        gen_idx,
        gen_poly,
        pulled_ext,
        slices_with_cofactors,
        basis_gens,
        state_vars,
        limits,
    } = input;
    let state_n = state_vars.len();
    let k = tr.arg_vars.len();
    let zero_c = gen_poly.zero_coeff().clone();
    let mut cofactors_ext = vec![Poly::zero(state_n + k, zero_c.clone()); basis_gens.len()];

    for (arg_exps, cofs) in slices_with_cofactors {
        for (j, cof_x) in cofs.iter().enumerate() {
            if cof_x.is_zero() {
                continue;
            }
            for (m, c) in cof_x.terms() {
                let mut exps = m.exps().to_vec();
                exps.extend_from_slice(arg_exps);
                cofactors_ext[j].add_term(Monomial::from_exps(exps), c.clone());
            }
        }
    }

    let mut recon = Poly::zero(state_n + k, zero_c);
    for (pj, uj) in cofactors_ext.iter().zip(basis_gens) {
        if !pj.is_zero() && !uj.is_zero() {
            limits
                .check_poly(pj, "safe_scheme_control_closure_cof")
                .map_err(map_algebra_err)?;
            let uj_ext = embed_state_poly_with_args(uj, k);
            let term = pj
                .checked_mul_bounded(&uj_ext, limits, "safe_scheme_control_closure_verify")
                .map_err(map_algebra_err)?;
            recon = recon.add(&term);
            limits
                .check_poly(&recon, "safe_scheme_control_closure_verify")
                .map_err(map_algebra_err)?;
        }
    }
    let order = MonomialOrder::Grevlex;
    Ok(SafeSchemeClosureIdentity {
        op_name: tr.name.clone(),
        from_location: Some(tr.from_id.clone()),
        to_location: Some(tr.to_id.clone()),
        generator_idx: gen_idx,
        generator_poly: gen_poly.display(state_vars, order),
        pulled_back_poly: pulled_ext.display(&tr.ext_vars, order),
        cofactors: cofactors_ext
            .iter()
            .map(|p| p.display(&tr.ext_vars, order))
            .collect(),
        basis_generators: basis_gens
            .iter()
            .map(|u| u.display(state_vars, order))
            .collect(),
        verified: recon == *pulled_ext,
    })
}

fn compare_counterexample_key<C: RingCoeff>(
    a: &ControlGenEntry<C>,
    b: &ControlGenEntry<C>,
    transitions: &[CompiledControlTransition<C>],
) -> std::cmp::Ordering {
    a.word
        .len()
        .cmp(&b.word.len())
        .then_with(|| {
            let na: Vec<&str> = a
                .word
                .iter()
                .map(|&i| transitions[i].name.as_str())
                .collect();
            let nb: Vec<&str> = b
                .word
                .iter()
                .map(|&i| transitions[i].name.as_str())
                .collect();
            na.cmp(&nb)
        })
        .then_with(|| a.law_name.cmp(&b.law_name))
}

fn max_degree_of_var<C: RingCoeff>(p: &Poly<C>, var_idx: usize) -> u64 {
    p.terms()
        .keys()
        .map(|m| u64::from(m.exps()[var_idx]))
        .max()
        .unwrap_or(0)
}

fn peel_nonzero_witness<C: RingCoeff, D: ControlDomainOps<C>>(
    poly_c: Poly<C>,
    poly_e: Option<Poly<C>>,
    total_args: usize,
    dom: &D,
    limits: &ShigureLimits,
) -> Result<Option<Vec<C>>, SilenceReason> {
    let mut eval_budget = limits
        .max_enum_points
        .max(1)
        .saturating_mul(total_args.max(1));
    let mut acc = Vec::with_capacity(total_args);
    peel_witness_rec(
        &PeelWitnessCtx {
            total_args,
            dom,
            limits,
        },
        0,
        &poly_c,
        poly_e.as_ref(),
        &mut eval_budget,
        &mut acc,
    )
}

struct PeelWitnessCtx<'a, D> {
    total_args: usize,
    dom: &'a D,
    limits: &'a ShigureLimits,
}

fn peel_witness_rec<C: RingCoeff, D: ControlDomainOps<C>>(
    ctx: &PeelWitnessCtx<'_, D>,
    v_idx: usize,
    poly_c: &Poly<C>,
    poly_e: Option<&Poly<C>>,
    eval_budget: &mut usize,
    acc: &mut Vec<C>,
) -> Result<Option<Vec<C>>, SilenceReason> {
    if v_idx == ctx.total_args {
        let nonzero = !poly_c.is_zero() || poly_e.is_some_and(|e| !e.is_zero());
        return Ok(nonzero.then(|| acc.clone()));
    }
    let deg =
        max_degree_of_var(poly_c, v_idx).max(poly_e.map_or(0, |pe| max_degree_of_var(pe, v_idx)));
    if deg == 0 {
        acc.push(ctx.dom.zero_coeff());
        let res = peel_witness_rec(ctx, v_idx + 1, poly_c, poly_e, eval_budget, acc);
        acc.pop();
        return res;
    }

    let cand_set = ctx.dom.peel_candidates(deg, ctx.limits.max_enum_points);
    let mut pending_limit_err: Option<SilenceReason> = None;
    for cand in cand_set.values {
        if *eval_budget == 0 {
            return Err(SilenceReason::ResourceLimitExceeded {
                limit_name: "max_enum_points".to_owned(),
                limit: ctx.limits.max_enum_points as u64,
                observed: ctx.limits.max_enum_points.saturating_add(1) as u64,
                detail: format!(
                    "counterexample argument witness search exceeded backtracking probe budget derived from max_enum_points ({})",
                    ctx.limits.max_enum_points
                ),
            });
        }
        *eval_budget -= 1;

        let bind = BTreeMap::from([(v_idx, cand.clone())]);
        let next_c = poly_c.try_partial_eval(&bind).map_err(map_algebra_err)?;
        ctx.limits
            .check_poly(&next_c, "safe_scheme_control_peel")
            .map_err(map_algebra_err)?;
        let next_e = match poly_e {
            Some(pe) => {
                let ne = pe.try_partial_eval(&bind).map_err(map_algebra_err)?;
                ctx.limits
                    .check_poly(&ne, "safe_scheme_control_peel_eps")
                    .map_err(map_algebra_err)?;
                Some(ne)
            }
            None => None,
        };
        if next_c.is_zero() && next_e.as_ref().is_none_or(Poly::is_zero) {
            continue;
        }
        acc.push(cand);
        let sub = peel_witness_rec(ctx, v_idx + 1, &next_c, next_e.as_ref(), eval_budget, acc);
        acc.pop();
        match sub {
            Ok(Some(found)) => return Ok(Some(found)),
            Ok(None) => {}
            Err(e @ SilenceReason::ResourceLimitExceeded { .. }) => {
                if pending_limit_err.is_none() {
                    pending_limit_err = Some(e);
                }
            }
            Err(e) => return Err(e),
        }
    }
    if let Some(err) = pending_limit_err {
        return Err(err);
    }
    if cand_set.truncated_by_limit {
        return Err(SilenceReason::ResourceLimitExceeded {
            limit_name: "max_enum_points".to_owned(),
            limit: ctx.limits.max_enum_points as u64,
            observed: deg.saturating_add(1),
            detail: format!(
                "counterexample argument witness search requires up to {} points, truncated by max_enum_points ({})",
                deg.saturating_add(1),
                ctx.limits.max_enum_points
            ),
        });
    }
    Ok(None)
}

/// 有限制御付きの通常初期状態評価・最短反例パス／引数抽出・順方向再評価検算。
pub(super) fn evaluate_control_initial_states<C: RingCoeff, D: ControlDomainOps<C>>(
    spec: &SafeSchemeTaskSpec,
    loc_index: &BTreeMap<String, usize>,
    loc_laws: &[Vec<Poly<C>>],
    transitions: &[CompiledControlTransition<C>],
    gens_by_loc: &[Vec<ControlGenEntry<C>>],
    dom: &D,
    limits: &ShigureLimits,
) -> Result<Vec<SafeSchemeStateResult>, SilenceReason> {
    let mut results = Vec::with_capacity(spec.initial_states.len());
    for st in &spec.initial_states {
        let init_loc_id = st.control_location.as_deref().expect("validated init loc");
        let init_loc = loc_index[init_loc_id];
        let x0: Vec<C> = spec
            .vars
            .iter()
            .map(|v| dom.lit_to_coeff(&st.values[v]))
            .collect::<Result<Vec<_>, _>>()?;

        let mut init_ok = true;
        for l in &loc_laws[init_loc] {
            if !l.eval_at(&x0).map_err(map_algebra_err)?.coeff_is_zero() {
                init_ok = false;
                break;
            }
        }

        let mut failing: Vec<(&ControlGenEntry<C>, C)> = Vec::new();
        for g in &gens_by_loc[init_loc] {
            let val = g.poly.eval_at(&x0).map_err(map_algebra_err)?;
            if !val.coeff_is_zero() {
                failing.push((g, val));
            }
        }
        if failing.is_empty() {
            results.push(SafeSchemeStateResult {
                id: st.id.clone(),
                initial_control_location: Some(init_loc_id.to_owned()),
                safe_for_all_words: true,
                initial_laws_satisfied: init_ok,
                counterexample_word: None,
                counterexample_args: None,
                violating_law: None,
                reached_control_location: None,
                reached_state: None,
                residual_value: None,
                verified: init_ok,
            });
            continue;
        }
        failing.sort_by(|(a, _), (b, _)| compare_counterexample_key(a, b, transitions));
        let worst = failing[0].0;
        let word_names: Vec<String> = worst
            .word
            .iter()
            .map(|&ti| transitions[ti].name.clone())
            .collect();

        let step_offsets: Vec<(usize, usize)> = {
            let mut off = 0usize;
            worst
                .word
                .iter()
                .map(|&ti| {
                    let k = transitions[ti].arg_vars.len();
                    let span = (off, k);
                    off += k;
                    span
                })
                .collect()
        };
        let total_args: usize = step_offsets.iter().map(|&(_, k)| k).sum();
        let zero_c = dom.zero_coeff();
        let mut sym_state: Vec<Poly<C>> = x0
            .iter()
            .map(|v| Poly::constant(total_args, v.clone()))
            .collect();
        let mut cur_loc = init_loc;
        let mut path_valid = true;
        for (step_idx, &ti) in worst.word.iter().enumerate() {
            let tr = &transitions[ti];
            if cur_loc != tr.from_idx {
                path_valid = false;
                break;
            }
            let (off, k) = step_offsets[step_idx];
            let mut repls = sym_state.clone();
            for j in 0..k {
                repls.push(Poly::var(total_args, off + j, zero_c.clone()));
            }
            let mut next = Vec::with_capacity(tr.repls.len());
            for upd in &tr.repls {
                let p = upd.substitute(&repls).map_err(map_algebra_err)?;
                limits
                    .check_poly(&p, "safe_scheme_control_sym_fwd")
                    .map_err(map_algebra_err)?;
                next.push(p);
            }
            sym_state = next;
            cur_loc = tr.to_idx;
        }
        let target_law = &loc_laws[worst.base_loc_idx][worst.base_law_idx];
        let res_poly = target_law.substitute(&sym_state).map_err(map_algebra_err)?;
        limits
            .check_poly(&res_poly, "safe_scheme_control_sym_res")
            .map_err(map_algebra_err)?;

        let peeled = if path_valid && cur_loc == worst.base_loc_idx && !res_poly.is_zero() {
            peel_nonzero_witness(res_poly.clone(), None, total_args, dom, limits)?
        } else {
            None
        };

        let mut args_by_step = None;
        let arg_vals = if let Some(av) = peeled {
            av
        } else {
            return Err(SilenceReason::FiniteEnumerationOutOfScope {
                detail: format!(
                    "pullback polynomial on `{}` is nonzero in the coordinate ring, but vanishes on all concrete argument points in `{}`",
                    st.id, spec.control_locations[worst.base_loc_idx].id
                ),
            });
        };
        let (reached_map, residual_str, verified) = {
            let mut step_arg_maps = Vec::with_capacity(worst.word.len());
            let mut cur_x = x0;
            for (step_idx, &ti) in worst.word.iter().enumerate() {
                let tr = &transitions[ti];
                let (off, k) = step_offsets[step_idx];
                let mut m = BTreeMap::new();
                let mut eval_vec = cur_x.clone();
                for (j, aname) in tr.arg_vars.iter().enumerate() {
                    let av = arg_vals[off + j].clone();
                    m.insert(aname.clone(), av.to_string());
                    eval_vec.push(av);
                }
                step_arg_maps.push(m);
                let mut next_x = Vec::with_capacity(tr.repls.len());
                for upd in &tr.repls {
                    let nv = upd.eval_at(&eval_vec).map_err(map_algebra_err)?;
                    limits
                        .check_coeff(&nv, "safe_scheme_control_step")
                        .map_err(map_algebra_err)?;
                    next_x.push(nv);
                }
                let _ = k;
                cur_x = next_x;
            }
            let step_val = target_law.eval_at(&cur_x).map_err(map_algebra_err)?;
            let mut reached = BTreeMap::new();
            for (v_name, val) in spec.vars.iter().zip(&cur_x) {
                reached.insert(v_name.clone(), val.to_string());
            }
            if total_args > 0 {
                args_by_step = Some(step_arg_maps);
            }
            (
                Some(reached),
                Some(step_val.to_string()),
                path_valid && cur_loc == worst.base_loc_idx && !step_val.coeff_is_zero(),
            )
        };

        results.push(SafeSchemeStateResult {
            id: st.id.clone(),
            initial_control_location: Some(init_loc_id.to_owned()),
            safe_for_all_words: false,
            initial_laws_satisfied: init_ok,
            counterexample_word: Some(word_names),
            counterexample_args: args_by_step,
            violating_law: Some(worst.law_name.clone()),
            reached_control_location: Some(spec.control_locations[worst.base_loc_idx].id.clone()),
            reached_state: reached_map,
            residual_value: residual_str,
            verified,
        });
    }
    Ok(results)
}

fn eval_dual_poly_symbolic<C: RingCoeff>(
    expr: &Poly<C>,
    a_state: &[Poly<C>],
    b_state: &[Poly<C>],
    arg_polys: &[Poly<C>],
    limits: &ShigureLimits,
) -> Result<(Poly<C>, Poly<C>), SilenceReason> {
    let mut repls_c = Vec::with_capacity(a_state.len() + arg_polys.len());
    repls_c.extend_from_slice(a_state);
    repls_c.extend_from_slice(arg_polys);
    let c0 = expr.substitute(&repls_c).map_err(map_algebra_err)?;
    limits
        .check_poly(&c0, "safe_scheme_control_dual_c0")
        .map_err(map_algebra_err)?;
    let num_args = a_state.first().map_or(arg_polys.len(), Poly::num_vars);
    let mut c1 = Poly::zero(num_args, expr.zero_coeff().clone());
    for (r, br) in b_state.iter().enumerate() {
        if br.is_zero() {
            continue;
        }
        let dp = expr.partial_derivative(r).map_err(map_algebra_err)?;
        let dp_sub = dp.substitute(&repls_c).map_err(map_algebra_err)?;
        let term = br
            .checked_mul_bounded(&dp_sub, limits, "safe_scheme_control_dual_c1")
            .map_err(map_algebra_err)?;
        c1 = c1.add(&term);
        limits
            .check_poly(&c1, "safe_scheme_control_dual_c1")
            .map_err(map_algebra_err)?;
    }
    Ok((c0, c1))
}

/// 有限制御付きの双対数接プローブ評価。
pub(super) fn evaluate_control_dual_states<C: RingCoeff, D: ControlDomainOps<C>>(
    spec: &SafeSchemeTaskSpec,
    loc_index: &BTreeMap<String, usize>,
    loc_laws: &[Vec<Poly<C>>],
    transitions: &[CompiledControlTransition<C>],
    gens_by_loc: &[Vec<ControlGenEntry<C>>],
    dom: &D,
    limits: &ShigureLimits,
) -> Result<Vec<SafeSchemeDualStateResult>, SilenceReason> {
    let mut results = Vec::with_capacity(spec.dual_states.len());
    for st in &spec.dual_states {
        let init_loc_id = st.control_location.as_deref().expect("validated dual loc");
        let init_loc = loc_index[init_loc_id];
        let mut a0 = Vec::with_capacity(spec.vars.len());
        let mut b0 = Vec::with_capacity(spec.vars.len());
        for v in &spec.vars {
            let (cl, el) = &st.values[v];
            a0.push(dom.lit_to_coeff(cl)?);
            b0.push(dom.lit_to_coeff(el)?);
        }

        let mut init_ok = true;
        for l in &loc_laws[init_loc] {
            let (c, e) = eval_dual_poly(l, &a0, &b0, limits)?;
            if !c.coeff_is_zero() || !e.coeff_is_zero() {
                init_ok = false;
                break;
            }
        }

        let mut failing: Vec<(&ControlGenEntry<C>, (C, C))> = Vec::new();
        for g in &gens_by_loc[init_loc] {
            let pair = eval_dual_poly(&g.poly, &a0, &b0, limits)?;
            if !pair.0.coeff_is_zero() || !pair.1.coeff_is_zero() {
                failing.push((g, pair));
            }
        }
        if failing.is_empty() {
            results.push(SafeSchemeDualStateResult {
                id: st.id.clone(),
                initial_control_location: Some(init_loc_id.to_owned()),
                safe_for_all_words: true,
                initial_laws_satisfied: init_ok,
                counterexample_word: None,
                counterexample_args: None,
                violating_law: None,
                reached_control_location: None,
                reached_state: None,
                residual_const: None,
                residual_eps: None,
                verified: init_ok,
            });
            continue;
        }
        failing.sort_by(|(a, _), (b, _)| compare_counterexample_key(a, b, transitions));
        let worst = failing[0].0;
        let word_names: Vec<String> = worst
            .word
            .iter()
            .map(|&ti| transitions[ti].name.clone())
            .collect();
        let step_offsets: Vec<(usize, usize)> = {
            let mut off = 0usize;
            worst
                .word
                .iter()
                .map(|&ti| {
                    let k = transitions[ti].arg_vars.len();
                    let span = (off, k);
                    off += k;
                    span
                })
                .collect()
        };
        let total_args: usize = step_offsets.iter().map(|&(_, k)| k).sum();
        let zero_c = dom.zero_coeff();
        let mut sym_a: Vec<Poly<C>> = a0
            .iter()
            .map(|v| Poly::constant(total_args, v.clone()))
            .collect();
        let mut sym_b: Vec<Poly<C>> = b0
            .iter()
            .map(|v| Poly::constant(total_args, v.clone()))
            .collect();
        let mut cur_loc = init_loc;
        let mut path_valid = true;
        for (step_idx, &ti) in worst.word.iter().enumerate() {
            let tr = &transitions[ti];
            if cur_loc != tr.from_idx {
                path_valid = false;
                break;
            }
            let (off, k) = step_offsets[step_idx];
            let arg_polys: Vec<Poly<C>> = (0..k)
                .map(|j| Poly::var(total_args, off + j, zero_c.clone()))
                .collect();
            let mut next_a = Vec::with_capacity(tr.repls.len());
            let mut next_b = Vec::with_capacity(tr.repls.len());
            for upd in &tr.repls {
                let (na, nb) = eval_dual_poly_symbolic(upd, &sym_a, &sym_b, &arg_polys, limits)?;
                next_a.push(na);
                next_b.push(nb);
            }
            sym_a = next_a;
            sym_b = next_b;
            cur_loc = tr.to_idx;
        }
        let target_law = &loc_laws[worst.base_loc_idx][worst.base_law_idx];
        let (res_c, res_e) = eval_dual_poly_symbolic(target_law, &sym_a, &sym_b, &[], limits)?;
        let peeled = if path_valid
            && cur_loc == worst.base_loc_idx
            && (!res_c.is_zero() || !res_e.is_zero())
        {
            peel_nonzero_witness(res_c.clone(), Some(res_e.clone()), total_args, dom, limits)?
        } else {
            None
        };

        let mut args_by_step = None;
        let arg_vals = if let Some(av) = peeled {
            av
        } else {
            return Err(SilenceReason::FiniteEnumerationOutOfScope {
                detail: format!(
                    "dual-probe pullback polynomial on `{}` is nonzero in the coordinate ring, but vanishes on all concrete argument points in `{}`",
                    st.id, spec.control_locations[worst.base_loc_idx].id
                ),
            });
        };
        let (reached_map, res_c_str, res_e_str, verified) = {
            let mut step_arg_maps = Vec::with_capacity(worst.word.len());
            let mut cur_a = a0;
            let mut cur_b = b0;
            for (step_idx, &ti) in worst.word.iter().enumerate() {
                let tr = &transitions[ti];
                let (off, _k) = step_offsets[step_idx];
                let mut m = BTreeMap::new();
                let mut concrete_args = Vec::with_capacity(tr.arg_vars.len());
                for (j, aname) in tr.arg_vars.iter().enumerate() {
                    let av = arg_vals[off + j].clone();
                    m.insert(aname.clone(), av.to_string());
                    concrete_args.push(av);
                }
                step_arg_maps.push(m);
                let mut a_in = cur_a.clone();
                a_in.extend_from_slice(&concrete_args);
                let mut b_in = cur_b.clone();
                b_in.extend(vec![zero_c.clone(); concrete_args.len()]);
                let mut next_a = Vec::with_capacity(tr.repls.len());
                let mut next_b = Vec::with_capacity(tr.repls.len());
                for upd in &tr.repls {
                    let (na, nb) = eval_dual_poly(upd, &a_in, &b_in, limits)?;
                    next_a.push(na);
                    next_b.push(nb);
                }
                cur_a = next_a;
                cur_b = next_b;
            }
            let (step_c, step_e) = eval_dual_poly(target_law, &cur_a, &cur_b, limits)?;
            let mut reached = BTreeMap::new();
            for (v_name, (va, vb)) in spec.vars.iter().zip(cur_a.iter().zip(&cur_b)) {
                reached.insert(v_name.clone(), (va.to_string(), vb.to_string()));
            }
            if total_args > 0 {
                args_by_step = Some(step_arg_maps);
            }
            (
                Some(reached),
                Some(step_c.to_string()),
                Some(step_e.to_string()),
                path_valid
                    && cur_loc == worst.base_loc_idx
                    && (!step_c.coeff_is_zero() || !step_e.coeff_is_zero()),
            )
        };

        results.push(SafeSchemeDualStateResult {
            id: st.id.clone(),
            initial_control_location: Some(init_loc_id.to_owned()),
            safe_for_all_words: false,
            initial_laws_satisfied: init_ok,
            counterexample_word: Some(word_names),
            counterexample_args: args_by_step,
            violating_law: Some(worst.law_name.clone()),
            reached_control_location: Some(spec.control_locations[worst.base_loc_idx].id.clone()),
            reached_state: reached_map,
            residual_const: res_c_str,
            residual_eps: res_e_str,
            verified,
        });
    }
    Ok(results)
}
