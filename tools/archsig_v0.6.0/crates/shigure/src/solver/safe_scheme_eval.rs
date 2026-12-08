//! 第24章 `safe_scheme` 共通状態評価・双対環 $R[\epsilon]/(\epsilon^2)$ 評価・恒等式検算ヘルパ。

use super::safe_scheme::map_algebra_err;
use crate::limits::ShigureLimitsExt;
use crate::algebra::MonomialOrder;
use crate::algebra::poly::{Poly, VarOrder};
use crate::algebra::poly_expr::ExprBindings;
use crate::algebra::scalar::RingCoeff;
use crate::ir::result::SilenceReason;
use crate::ir::result::safe_scheme::{
    SafeSchemeClosureIdentity, SafeSchemeDualStateResult, SafeSchemeStateResult,
};
use crate::ir::safe_scheme::SafeSchemeTaskSpec;
use crate::limits::ShigureLimits;
use std::collections::{BTreeMap, HashMap};

/// 段階構成中に追跡される生成元 $g = \rho_i \circ f_w$。
#[derive(Clone, Debug)]
pub(super) struct GenEntry<C: RingCoeff> {
    pub(super) poly: Poly<C>,
    pub(super) word: Vec<String>,
    pub(super) law_name: String,
    pub(super) base_law_idx: usize,
}

/// 状態空間への引き戻し表現を揃えた操作組。
#[derive(Clone, Debug)]
pub(super) struct OpRepls<C: RingCoeff> {
    pub(super) name: String,
    pub(super) repls: Vec<Poly<C>>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct CounterexampleKey<'a> {
    word_len: usize,
    word: &'a [String],
    law_name: &'a str,
}

pub(super) fn build_vars_and_bindings(
    spec: &SafeSchemeTaskSpec,
) -> Result<(VarOrder, ExprBindings), SilenceReason> {
    ExprBindings::from_slices(&spec.vars, &[], &[]).map_err(map_algebra_err)
}

/// 全域式展開に基づく所属恒等式 $f_j^*(g) = \sum_u p_{j,g,u} u$ の独立再展開検算。
pub(super) fn verify_and_build_closure_identity<C: RingCoeff>(
    op_name: &str,
    gen_idx: usize,
    pulled: &Poly<C>,
    cofactors: &[Poly<C>],
    gens: &[GenEntry<C>],
    vars: &VarOrder,
    limits: &ShigureLimits,
) -> Result<SafeSchemeClosureIdentity, SilenceReason> {
    let gen_poly = &gens[gen_idx].poly;
    let order = MonomialOrder::Grevlex;
    let zero_c = gen_poly.zero_coeff().clone();
    let mut recon = Poly::zero(vars.len(), zero_c);
    for (p, u) in cofactors.iter().zip(gens) {
        if !p.is_zero() && !u.poly.is_zero() {
            let term = p
                .checked_mul_bounded(&u.poly, limits, "safe_scheme_closure_verify")
                .map_err(map_algebra_err)?;
            recon = recon.add(&term);
            limits
                .check_poly(&recon, "safe_scheme_closure_verify")
                .map_err(map_algebra_err)?;
        }
    }
    let verified = recon == *pulled;
    Ok(SafeSchemeClosureIdentity {
        op_name: op_name.to_owned(),
        from_location: None,
        to_location: None,
        generator_idx: gen_idx,
        generator_poly: gen_poly.display(vars, order),
        pulled_back_poly: pulled.display(vars, order),
        cofactors: cofactors.iter().map(|c| c.display(vars, order)).collect(),
        basis_generators: gens.iter().map(|g| g.poly.display(vars, order)).collect(),
        verified,
    })
}

/// 双対数環 $R[\epsilon]/(\epsilon^2)$ 上の点 $a + b\epsilon$ での多項式評価。
/// $p(a + b\epsilon) = p(a) + \epsilon \sum_{r=0}^{N-1} b_r \frac{\partial p}{\partial x_r}(a)$。
pub(super) fn eval_dual_poly<C: RingCoeff>(
    p: &Poly<C>,
    a: &[C],
    b: &[C],
    limits: &ShigureLimits,
) -> Result<(C, C), SilenceReason> {
    let c0 = p.eval_at(a).map_err(map_algebra_err)?;
    limits
        .check_coeff(&c0, "safe_scheme_dual_eval")
        .map_err(map_algebra_err)?;
    let mut c1 = p.zero_coeff().clone();
    for (r, br) in b.iter().enumerate() {
        if br.coeff_is_zero() {
            continue;
        }
        let dp = p.partial_derivative(r).map_err(map_algebra_err)?;
        let dp_val = dp.eval_at(a).map_err(map_algebra_err)?;
        c1 = c1.add_ref(&br.mul_ref(&dp_val));
        limits
            .check_coeff(&c1, "safe_scheme_dual_eps_eval")
            .map_err(map_algebra_err)?;
    }
    Ok((c0, c1))
}

/// 通常の初期状態に対する $x_0 \in W_\infty$ 判定と最短違反語抽出（右から左への合成 $f_{j_1}\circ\cdots\circ f_{j_\ell}$）。
pub(super) fn evaluate_initial_states<C: RingCoeff>(
    spec: &SafeSchemeTaskSpec,
    initial_vecs: Vec<(String, Vec<C>)>,
    laws: &[Poly<C>],
    ops: &[OpRepls<C>],
    gens: &[GenEntry<C>],
    limits: &ShigureLimits,
) -> Result<Vec<SafeSchemeStateResult>, SilenceReason> {
    let op_map: HashMap<&str, &OpRepls<C>> = ops.iter().map(|o| (o.name.as_str(), o)).collect();
    let mut results = Vec::with_capacity(initial_vecs.len());
    for (id, x0) in initial_vecs {
        let mut init_ok = true;
        for l in laws {
            if !l.eval_at(&x0).map_err(map_algebra_err)?.coeff_is_zero() {
                init_ok = false;
                break;
            }
        }
        let mut failing: Vec<(&GenEntry<C>, C)> = Vec::new();
        for g in gens {
            let val = g.poly.eval_at(&x0).map_err(map_algebra_err)?;
            if !val.coeff_is_zero() {
                failing.push((g, val));
            }
        }
        if failing.is_empty() {
            results.push(SafeSchemeStateResult {
                id,
                initial_control_location: None,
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
        failing.sort_by(|(a, _), (b, _)| {
            CounterexampleKey {
                word_len: a.word.len(),
                word: &a.word,
                law_name: &a.law_name,
            }
            .cmp(&CounterexampleKey {
                word_len: b.word.len(),
                word: &b.word,
                law_name: &b.law_name,
            })
        });
        let (worst, direct_val) = &failing[0];
        let mut cur = x0;
        for op_name in worst.word.iter().rev() {
            let op = op_map[op_name.as_str()];
            let mut next = Vec::with_capacity(op.repls.len());
            for expr in &op.repls {
                let v = expr.eval_at(&cur).map_err(map_algebra_err)?;
                limits
                    .check_coeff(&v, "safe_scheme_step_state")
                    .map_err(map_algebra_err)?;
                next.push(v);
            }
            cur = next;
        }
        let step_val = laws[worst.base_law_idx]
            .eval_at(&cur)
            .map_err(map_algebra_err)?;
        let verified = step_val == *direct_val && !step_val.coeff_is_zero();
        let mut reached = BTreeMap::new();
        for (v_name, val) in spec.vars.iter().zip(&cur) {
            reached.insert(v_name.clone(), val.to_string());
        }
        results.push(SafeSchemeStateResult {
            id,
            initial_control_location: None,
            safe_for_all_words: false,
            initial_laws_satisfied: init_ok,
            counterexample_word: Some(worst.word.clone()),
            counterexample_args: None,
            violating_law: Some(worst.law_name.clone()),
            reached_control_location: None,
            reached_state: Some(reached),
            residual_value: Some(step_val.to_string()),
            verified,
        });
    }
    Ok(results)
}

/// 双対数試験点 $a + b\epsilon \in (R[\epsilon]/(\epsilon^2))^N$ に対する全語安全性判定と違反語検算。
pub(super) fn evaluate_dual_states<C: RingCoeff>(
    spec: &SafeSchemeTaskSpec,
    dual_vecs: Vec<(String, Vec<C>, Vec<C>)>,
    laws: &[Poly<C>],
    ops: &[OpRepls<C>],
    gens: &[GenEntry<C>],
    limits: &ShigureLimits,
) -> Result<Vec<SafeSchemeDualStateResult>, SilenceReason> {
    let op_map: HashMap<&str, &OpRepls<C>> = ops.iter().map(|o| (o.name.as_str(), o)).collect();
    let mut results = Vec::with_capacity(dual_vecs.len());
    for (id, a0, b0) in dual_vecs {
        let mut init_ok = true;
        for l in laws {
            let (c, e) = eval_dual_poly(l, &a0, &b0, limits)?;
            if !c.coeff_is_zero() || !e.coeff_is_zero() {
                init_ok = false;
                break;
            }
        }
        let mut failing: Vec<(&GenEntry<C>, (C, C))> = Vec::new();
        for g in gens {
            let pair = eval_dual_poly(&g.poly, &a0, &b0, limits)?;
            if !pair.0.coeff_is_zero() || !pair.1.coeff_is_zero() {
                failing.push((g, pair));
            }
        }
        if failing.is_empty() {
            results.push(SafeSchemeDualStateResult {
                id,
                initial_control_location: None,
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
        failing.sort_by(|(a, _), (b, _)| {
            CounterexampleKey {
                word_len: a.word.len(),
                word: &a.word,
                law_name: &a.law_name,
            }
            .cmp(&CounterexampleKey {
                word_len: b.word.len(),
                word: &b.word,
                law_name: &b.law_name,
            })
        });
        let (worst, (dir_c, dir_e)) = &failing[0];
        let mut cur_a = a0;
        let mut cur_b = b0;
        for op_name in worst.word.iter().rev() {
            let op = op_map[op_name.as_str()];
            let mut next_a = Vec::with_capacity(op.repls.len());
            let mut next_b = Vec::with_capacity(op.repls.len());
            for expr in &op.repls {
                let (va, vb) = eval_dual_poly(expr, &cur_a, &cur_b, limits)?;
                next_a.push(va);
                next_b.push(vb);
            }
            cur_a = next_a;
            cur_b = next_b;
        }
        let (step_c, step_e) = eval_dual_poly(&laws[worst.base_law_idx], &cur_a, &cur_b, limits)?;
        let verified = step_c == *dir_c
            && step_e == *dir_e
            && (!step_c.coeff_is_zero() || !step_e.coeff_is_zero());
        let mut reached = BTreeMap::new();
        for (v_name, (va, vb)) in spec.vars.iter().zip(cur_a.iter().zip(&cur_b)) {
            reached.insert(v_name.clone(), (va.to_string(), vb.to_string()));
        }
        results.push(SafeSchemeDualStateResult {
            id,
            initial_control_location: None,
            safe_for_all_words: false,
            initial_laws_satisfied: init_ok,
            counterexample_word: Some(worst.word.clone()),
            counterexample_args: None,
            violating_law: Some(worst.law_name.clone()),
            reached_control_location: None,
            reached_state: Some(reached),
            residual_const: Some(step_c.to_string()),
            residual_eps: Some(step_e.to_string()),
            verified,
        });
    }
    Ok(results)
}
