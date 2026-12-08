//! 第II部 第4章 §4.2 定理 4.3：複製余代数の直交冪等元エンコーディングおよび大域空性判定。

use crate::algebra::groebner::rabinowitsch_solve_with_limits;
use crate::algebra::groebner_field::rabinowitsch_solve_field_with_limits;
use crate::algebra::poly::{AlgebraError, Poly, VarOrder};
use crate::algebra::scalar::{FpElem, Rat, RingCoeff};
use crate::ir::result::EmptyWitness;
use crate::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use crate::limits::ShigureLimits;
use num_bigint::{BigInt, BigUint};
use std::collections::BTreeSet;

/// 有限離散選択（第4章 定理 4.3 式 (4.1)）の直交冪等指示変数仕様。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IdempotentChoiceSpec {
    pub choice_name: String,
    pub indicator_vars: Vec<String>,
}

/// 複製余代数直交冪等系と数値制約を統合した大域空性判定の結果。
#[derive(Clone, Debug)]
pub struct CoalgebraEmptyOutcome {
    pub is_empty: bool,
    pub empty_witness: Option<EmptyWitness>,
}

fn one_lit_for(domain: &CoeffDomain) -> ScalarLit {
    match domain {
        CoeffDomain::Z => ScalarLit::Z(BigInt::from(1)),
        CoeffDomain::Q => ScalarLit::Q {
            num: BigInt::from(1),
            den: BigInt::from(1),
        },
        CoeffDomain::Fp(m) => ScalarLit::Fp {
            value: BigUint::from(1u32),
            modulus: m.clone(),
        },
    }
}

/// 第4章 定理 4.3 式 (4.1) の直交冪等元多項式制約を生成する:
/// `a_i^2 - a_i = 0`, `a_i * a_j = 0 (i < j)`, `sum_i a_i - 1 = 0`。
pub fn build_idempotent_constraints_polyexpr(
    spec: &IdempotentChoiceSpec,
    domain: &CoeffDomain,
) -> Vec<PolyExpr> {
    let vars = &spec.indicator_vars;
    if vars.is_empty() {
        return vec![PolyExpr::Const(one_lit_for(domain))];
    }
    let one = PolyExpr::Const(one_lit_for(domain));
    let mut eqs = Vec::with_capacity(vars.len() + (vars.len() * vars.len()) / 2 + 1);
    let mut sum_expr = PolyExpr::param(&vars[0]);
    for v in &vars[1..] {
        sum_expr = PolyExpr::Add(Box::new(sum_expr), Box::new(PolyExpr::param(v)));
    }
    eqs.push(PolyExpr::Sub(Box::new(sum_expr), Box::new(one)));
    for (i, vi) in vars.iter().enumerate() {
        let pi = PolyExpr::param(vi);
        eqs.push(PolyExpr::Sub(
            Box::new(PolyExpr::Mul(Box::new(pi.clone()), Box::new(pi.clone()))),
            Box::new(pi.clone()),
        ));
        for vj in &vars[(i + 1)..] {
            eqs.push(PolyExpr::Mul(
                Box::new(pi.clone()),
                Box::new(PolyExpr::param(vj)),
            ));
        }
    }
    eqs
}

/// 第4章 定理 4.3 式 (4.1) の多項式族 `Poly<C>` を直接生成する（変数添字列ごと）。
pub fn build_idempotent_polys<C: RingCoeff>(
    indicator_groups: &[Vec<usize>],
    total_vars: usize,
    zero_coeff: &C,
    limits: &ShigureLimits,
) -> Result<Vec<Poly<C>>, AlgebraError> {
    let one_p = Poly::one(total_vars, zero_coeff.clone());
    let mut eqs = Vec::new();
    for group in indicator_groups {
        if group.is_empty() {
            eqs.push(one_p.clone());
            continue;
        }
        let mut sum_p = Poly::zero(total_vars, zero_coeff.clone());
        for (i, &idx) in group.iter().enumerate() {
            let vi = Poly::var(total_vars, idx, zero_coeff.clone());
            sum_p = sum_p.checked_add_bounded(&vi, limits, "coalgebra_idem_sum")?;
            let sq = vi.checked_mul_bounded(&vi, limits, "coalgebra_idem_sq")?;
            eqs.push(sq.sub(&vi));
            for &jdx in &group[(i + 1)..] {
                let vj = Poly::var(total_vars, jdx, zero_coeff.clone());
                eqs.push(vi.checked_mul_bounded(&vj, limits, "coalgebra_idem_orth")?);
            }
        }
        eqs.push(sum_p.sub(&one_p));
    }
    Ok(eqs)
}

/// 離散分岐の式群を `sum_i a_i * branch_polys[i]` として単一多項式へ線形化する。
pub fn linearize_branch_polyexpr(
    indicators: &[String],
    branch_polys: &[PolyExpr],
    zero_lit: &ScalarLit,
) -> PolyExpr {
    let mut acc: Option<PolyExpr> = None;
    for (ind, br) in indicators.iter().zip(branch_polys) {
        let term = PolyExpr::Mul(Box::new(PolyExpr::param(ind)), Box::new(br.clone()));
        acc = Some(match acc {
            None => term,
            Some(prev) => PolyExpr::Add(Box::new(prev), Box::new(term)),
        });
    }
    acc.unwrap_or_else(|| PolyExpr::Const(zero_lit.clone()))
}

/// 冪等割当 `vals` が整域上の式 (4.1) を満たすかを検証し、唯一の active インデックス `i*`（`vals[i*] == 1`）を返す。
pub fn verify_idempotent_point<C: RingCoeff>(vals: &[C]) -> Option<usize> {
    if vals.is_empty() {
        return None;
    }
    let mut active: Option<usize> = None;
    let mut sum = vals[0].zero_like();
    for (idx, v) in vals.iter().enumerate() {
        if v.coeff_is_one() {
            if active.is_some() {
                return None;
            }
            active = Some(idx);
        } else if !v.coeff_is_zero() {
            return None;
        }
        let sq = v.mul_ref(v);
        if sq != *v {
            return None;
        }
        sum = sum.add_ref(v);
    }
    for i in 0..vals.len() {
        for j in (i + 1)..vals.len() {
            if !vals[i].mul_ref(&vals[j]).coeff_is_zero() {
                return None;
            }
        }
    }
    if sum.coeff_is_one() { active } else { None }
}

/// 重複を省いた整合検査付きの変数順序へ、全冪等元方程式と制約を統合し、`Q` 上で `1 in I_full` かを判定する。
pub fn check_coalgebra_global_emptiness_q(
    all_eqs: &[Poly<Rat>],
    all_invs: &[Poly<Rat>],
    indicator_groups: &[Vec<usize>],
    vars: &VarOrder,
    limits: &ShigureLimits,
) -> Result<CoalgebraEmptyOutcome, AlgebraError> {
    let idem = build_idempotent_polys(indicator_groups, vars.len(), &Rat::from_int(0), limits)?;
    let mut full_eqs = Vec::with_capacity(all_eqs.len() + idem.len());
    full_eqs.extend(all_eqs.iter().cloned());
    full_eqs.extend(idem);
    let rab = rabinowitsch_solve_with_limits(&full_eqs, all_invs, vars, limits)?;
    Ok(CoalgebraEmptyOutcome {
        is_empty: rab.is_empty_over_closure,
        empty_witness: rab.empty_witness,
    })
}

/// `F_p` 上で複製余代数直交冪等系と数値制約を統合し、`1 in I_full` かを判定する。
pub fn check_coalgebra_global_emptiness_fp(
    all_eqs: &[Poly<FpElem>],
    all_invs: &[Poly<FpElem>],
    indicator_groups: &[Vec<usize>],
    vars: &VarOrder,
    zero_fp: &FpElem,
    limits: &ShigureLimits,
) -> Result<CoalgebraEmptyOutcome, AlgebraError> {
    let idem = build_idempotent_polys(indicator_groups, vars.len(), zero_fp, limits)?;
    let mut full_eqs = Vec::with_capacity(all_eqs.len() + idem.len());
    full_eqs.extend(all_eqs.iter().cloned());
    full_eqs.extend(idem);
    let rab =
        rabinowitsch_solve_field_with_limits(&full_eqs, all_invs, vars, zero_fp.clone(), limits)?;
    Ok(CoalgebraEmptyOutcome {
        is_empty: rab.is_empty_over_closure,
        empty_witness: rab.empty_witness,
    })
}

/// 直交冪等指示変数名の重複衝突を回避してユニーク名を生成する。
pub fn unique_indicator_names(
    existing_vars: &BTreeSet<String>,
    choice_idx: usize,
    arity: usize,
) -> Vec<String> {
    let mut names = Vec::with_capacity(arity);
    for j in 0..arity {
        let mut cand = format!("__idem_{choice_idx}_{j}");
        while existing_vars.contains(&cand) || names.contains(&cand) {
            cand.push('_');
        }
        names.push(cand);
    }
    names
}

#[cfg(test)]
mod issue7041_tests {
    use super::*;

    #[test]
    fn empty_choice_polyexpr_and_poly_both_emit_unsatisfiable_one_eq_zero() {
        let limits = ShigureLimits::default();
        let zero = Rat::from_int(BigInt::from(0));
        let empty_spec = IdempotentChoiceSpec {
            choice_name: "empty".to_owned(),
            indicator_vars: Vec::new(),
        };
        let pe_eqs = build_idempotent_constraints_polyexpr(&empty_spec, &CoeffDomain::Q);
        assert_eq!(
            pe_eqs,
            vec![PolyExpr::Const(ScalarLit::Q {
                num: BigInt::from(1),
                den: BigInt::from(1),
            })]
        );
        let p_eqs = build_idempotent_polys(&[Vec::new()], 0, &zero, &limits).unwrap();
        assert_eq!(p_eqs, vec![Poly::one(0, zero)]);
    }
}
