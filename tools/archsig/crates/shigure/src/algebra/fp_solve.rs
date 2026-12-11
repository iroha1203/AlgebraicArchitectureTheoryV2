//! 有限体 `F_p` 上の商環イデアル所属層別・RREF／Frobenius GCD／Lex 消去による代数求解核。

use crate::algebra::MonomialOrder;
use crate::algebra::artin::{AffineSolutionField, solve_affine_field};
use crate::algebra::groebner_field::{GroebnerBasisField, rabinowitsch_solve_field_with_limits};
use crate::algebra::linear::solve_fp_enumeration;
use crate::algebra::poly::{AlgebraError, Poly, VarOrder};
use crate::algebra::quotient::quotient_membership_locus_field_with_limits;
use crate::algebra::scalar::{FpElem, RingCoeff};
use crate::ir::result::{EmptyWitness, SilenceReason};
use crate::limits::ShigureLimits;
use num_bigint::{BigInt, BigUint};
use std::collections::BTreeMap;

pub use crate::algebra::quotient::QuotientStratumFp;

/// `solve_fp_algebraic` の確定判定結果。
#[derive(Clone, Debug)]
pub enum FpAlgebraicOutcome {
    Solutions(Vec<Vec<FpElem>>),
    Empty { witness: Option<EmptyWitness> },
}

/// 0 パラメータの `F_p` 多生成元イデアル所属を体係数 Gröbner 基底で厳密判定する。
pub fn decide_fp_ideal_membership(
    target: &Poly<FpElem>,
    source_ideal: &[Poly<FpElem>],
    vars: &VarOrder,
    zero_fp: &FpElem,
    limits: &ShigureLimits,
) -> Result<bool, SilenceReason> {
    let gb = GroebnerBasisField::compute_with_limits(
        source_ideal,
        vars.clone(),
        MonomialOrder::Grevlex,
        zero_fp.clone(),
        limits,
    )
    .map_err(map_fp_alg_err)?;
    let mem = gb
        .membership_with_limits(target, limits)
        .map_err(map_fp_alg_err)?;
    if !mem.verified {
        return Err(SilenceReason::QuotientIdealOutOfScope {
            detail: "Fp Groebner cofactor verification failed".to_owned(),
        });
    }
    Ok(mem.is_member)
}

/// パラメトリック `F_p` 商環所属ローカス `⋃ (V(eqs) ∩ D(invs))` を厳密計算する。
pub fn quotient_membership_locus_fp(
    target: &Poly<FpElem>,
    source_ideal: &[Poly<FpElem>],
    state_count: usize,
    param_vars: &VarOrder,
    zero_fp: &FpElem,
    limits: &ShigureLimits,
) -> Result<Vec<QuotientStratumFp>, SilenceReason> {
    quotient_membership_locus_field_with_limits(
        target,
        source_ideal,
        state_count,
        param_vars,
        zero_fp,
        limits,
    )
}

/// 全点列挙に頼らず `F_p` 上の多項式系 `V(eqs) ∩ D(invs)` を Gröbner / RREF / Frobenius GCD で解く。
pub fn solve_fp_algebraic(
    equations: &[Poly<FpElem>],
    invertibles: &[Poly<FpElem>],
    vars: &VarOrder,
    modulus: &BigUint,
    max_solutions: usize,
    limits: &ShigureLimits,
) -> Result<FpAlgebraicOutcome, SilenceReason> {
    let n = vars.len();
    let zero_fp = FpElem::try_zero(modulus.clone()).map_err(|e| {
        SilenceReason::from_algebra_with(e, |_| SilenceReason::UnsupportedCoeffRing {
            domain: crate::ir::term::CoeffDomain::Fp(modulus.clone()),
            detail: format!("modulus `{modulus}` is not prime"),
        })
    })?;

    if n == 0
        || (equations.is_empty()
            && invertibles.is_empty()
            && domain_fits_enum(modulus, n, limits.max_fp_points))
    {
        let fp_res =
            solve_fp_enumeration(equations, invertibles, n, modulus, limits.max_fp_points)?;
        return Ok(if fp_res.solutions.is_empty() {
            FpAlgebraicOutcome::Empty { witness: None }
        } else {
            FpAlgebraicOutcome::Solutions(
                fp_res
                    .solutions
                    .into_iter()
                    .take(max_solutions.max(1))
                    .collect(),
            )
        });
    }

    // 1. Rabinowitsch + 体上 Gröbner 消去で閉包空性を先に確定する（大きな素数でも即 Refuted）。
    let rab =
        rabinowitsch_solve_field_with_limits(equations, invertibles, vars, zero_fp.clone(), limits)
            .map_err(map_fp_alg_err)?;
    if rab.is_empty_over_closure {
        return Ok(FpAlgebraicOutcome::Empty {
            witness: rab.empty_witness,
        });
    }

    // 2. 消去結果が純アフィン系なら体上 RREF で大規模空間を直接求解・サンプリングする。
    if rab.parameter_equations.iter().all(Poly::is_affine)
        && let Some((mat, rhs)) = crate::algebra::try_affine_rows(&rab.parameter_equations, n)
    {
        match solve_affine_field(&mat, &rhs, n, &zero_fp).map_err(map_fp_alg_err)? {
            AffineSolutionField::Inconsistent {
                certificate,
                verified,
            } => {
                let witness = build_affine_inconsistent_witness(
                    &rab.parameter_equations,
                    &rhs,
                    &certificate,
                    verified,
                    vars,
                    &zero_fp,
                );
                return Ok(FpAlgebraicOutcome::Empty {
                    witness: Some(witness),
                });
            }
            AffineSolutionField::Consistent {
                particular,
                kernel_basis,
                verified: true,
            } => {
                if let Some(res) = solve_affine_fp_points(
                    equations,
                    invertibles,
                    &particular,
                    &kernel_basis,
                    modulus,
                    max_solutions,
                    limits,
                )? {
                    return Ok(res);
                }
            }
            AffineSolutionField::Consistent { .. } => {}
        }
    }

    // 3. 有限空間が max_fp_points 以内に収まる小領域では完全列挙にフォールバックする。
    if domain_fits_enum(modulus, n, limits.max_fp_points) {
        let fp_res =
            solve_fp_enumeration(equations, invertibles, n, modulus, limits.max_fp_points)?;
        return Ok(if fp_res.solutions.is_empty() {
            FpAlgebraicOutcome::Empty { witness: None }
        } else {
            FpAlgebraicOutcome::Solutions(
                fp_res
                    .solutions
                    .into_iter()
                    .take(max_solutions.max(1))
                    .collect(),
            )
        });
    }

    // 4. 大規模領域の非線形系: Lex 基底から Frobenius GCD + Cantor-Zassenhaus 分割で解を探索する。
    let lex_gb = GroebnerBasisField::compute_with_limits(
        &rab.parameter_equations,
        vars.clone(),
        MonomialOrder::Lex,
        zero_fp.clone(),
        limits,
    )
    .map_err(map_fp_alg_err)?;
    let mut state = TriangularFpState {
        budget: limits.max_fp_points.max(1),
        exact_complete: true,
        partial: vec![zero_fp.clone(); n],
        sols: Vec::new(),
    };
    let tri_ctx = TriangularFpCtx {
        equations,
        invertibles,
        zero_fp: &zero_fp,
        modulus,
        limits,
        max_solutions: max_solutions.max(1),
    };
    solve_triangular_fp_rec(n, lex_gb.basis_polys(), invertibles, &tri_ctx, &mut state)?;
    let mut sols = state.sols;
    let exact_complete = state.exact_complete;

    sols.retain(|pt| verify_fp_point(equations, invertibles, pt));
    if !sols.is_empty() {
        return Ok(FpAlgebraicOutcome::Solutions(sols));
    }
    if exact_complete {
        return Ok(FpAlgebraicOutcome::Empty { witness: None });
    }
    Err(SilenceReason::ResourceLimitExceeded {
        limit_name: "max_fp_points".to_owned(),
        limit: limits.max_fp_points as u64,
        observed: limits.max_fp_points.saturating_add(1) as u64,
        detail: format!(
            "Fp({modulus}) algebraic root search exceeded max_fp_points ({}) on positive-dimensional/high-degree system",
            limits.max_fp_points
        ),
    })
}

fn domain_fits_enum(modulus: &BigUint, num_vars: usize, max_points: usize) -> bool {
    let limit = BigUint::from(max_points as u64);
    let mut total = BigUint::from(1u32);
    for _ in 0..num_vars {
        total *= modulus;
        if total > limit {
            return false;
        }
    }
    true
}

fn solve_affine_fp_points(
    equations: &[Poly<FpElem>],
    invertibles: &[Poly<FpElem>],
    particular: &[FpElem],
    kernel_basis: &[Vec<FpElem>],
    modulus: &BigUint,
    max_solutions: usize,
    limits: &ShigureLimits,
) -> Result<Option<FpAlgebraicOutcome>, SilenceReason> {
    let want = max_solutions.max(1);
    let mut found = Vec::new();
    let max_probes = limits.max_fp_points.max(want);
    if kernel_basis.is_empty() {
        return Ok(Some(
            if verify_fp_point(equations, invertibles, particular) {
                FpAlgebraicOutcome::Solutions(vec![particular.to_vec()])
            } else {
                FpAlgebraicOutcome::Empty { witness: None }
            },
        ));
    }
    let one = FpElem::from_checked_prime(BigInt::from(1), modulus.clone());
    if verify_fp_point(equations, invertibles, particular) {
        found.push(particular.to_vec());
    }
    let kdim = kernel_basis.len();
    let n = particular.len();
    // 1) 単一基底軸方向および総和方向のプローブ
    let mut scalar = one.clone();
    let mut step = 0usize;
    let axis_budget = (max_probes / 2).max(kdim + 1);
    while found.len() < want && step < axis_budget && step < max_probes {
        for basis_vec in kernel_basis {
            if found.len() >= want || step >= axis_budget || step >= max_probes {
                break;
            }
            step += 1;
            let cand: Vec<FpElem> = particular
                .iter()
                .zip(basis_vec)
                .map(|(p, k)| p.add_ref(&k.mul_ref(&scalar)))
                .collect();
            if !found.contains(&cand) && verify_fp_point(equations, invertibles, &cand) {
                found.push(cand);
            }
        }
        if kdim >= 2 && found.len() < want && step < max_probes {
            step += 1;
            let mut cand = particular.to_vec();
            for basis_vec in kernel_basis {
                for (c, k) in cand.iter_mut().zip(basis_vec) {
                    *c = c.add_ref(&k.mul_ref(&scalar));
                }
            }
            if !found.contains(&cand) && verify_fp_point(equations, invertibles, &cand) {
                found.push(cand);
            }
        }
        scalar = scalar.add_ref(&one);
        if scalar.is_zero() {
            break;
        }
    }
    // 2) 多基底混合線形結合（開条件 `invertible x_0 * x_1` 等への決定的プローブ）
    let mut prng: u64 = 0x9e37_79b9_7f4a_7c15;
    while found.len() < want && step < max_probes {
        step += 1;
        let mut cand = particular.to_vec();
        for (bi, basis_vec) in kernel_basis.iter().enumerate() {
            prng = prng.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = prng
                ^ ((bi as u64)
                    .wrapping_add(1)
                    .wrapping_mul(0xbf58_476d_1ce4_e5b9));
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            let coeff =
                FpElem::from_checked_prime(BigInt::from((z ^ (z >> 31)) | 1), modulus.clone());
            for j in 0..n {
                cand[j] = cand[j].add_ref(&basis_vec[j].mul_ref(&coeff));
            }
        }
        if !found.contains(&cand) && verify_fp_point(equations, invertibles, &cand) {
            found.push(cand);
        }
    }
    if !found.is_empty() {
        return Ok(Some(FpAlgebraicOutcome::Solutions(found)));
    }
    Ok(None)
}

fn build_affine_inconsistent_witness(
    equations: &[Poly<FpElem>],
    rhs: &[FpElem],
    certificate: &[FpElem],
    verified: bool,
    vars: &VarOrder,
    zero_fp: &FpElem,
) -> EmptyWitness {
    let generators = equations
        .iter()
        .map(|p| p.display(vars, MonomialOrder::Grevlex))
        .collect();
    let mut const_sum = zero_fp.zero_like();
    for (c, r) in certificate.iter().zip(rhs.iter()) {
        const_sum = const_sum.add_ref(&c.mul_ref(r));
    }
    let scale = const_sum
        .neg_elem()
        .inv()
        .unwrap_or_else(|| zero_fp.one_like());
    let cofactors = certificate
        .iter()
        .map(|c| c.mul_ref(&scale).to_string())
        .collect();
    EmptyWitness {
        generators,
        cofactors,
        verified,
    }
}

fn verify_fp_point(
    equations: &[Poly<FpElem>],
    invertibles: &[Poly<FpElem>],
    pt: &[FpElem],
) -> bool {
    equations
        .iter()
        .all(|e| e.eval_at(pt).is_ok_and(|v| v.is_zero()))
        && invertibles
            .iter()
            .all(|g| g.eval_at(pt).is_ok_and(|v| !v.is_zero()))
}

struct TriangularFpCtx<'a> {
    equations: &'a [Poly<FpElem>],
    invertibles: &'a [Poly<FpElem>],
    zero_fp: &'a FpElem,
    modulus: &'a BigUint,
    limits: &'a ShigureLimits,
    max_solutions: usize,
}

struct TriangularFpState {
    budget: usize,
    exact_complete: bool,
    partial: Vec<FpElem>,
    sols: Vec<Vec<FpElem>>,
}

fn solve_triangular_fp_rec(
    remaining_vars: usize,
    basis: &[Poly<FpElem>],
    active_invs: &[Poly<FpElem>],
    tctx: &TriangularFpCtx<'_>,
    state: &mut TriangularFpState,
) -> Result<(), SilenceReason> {
    let zero_fp = tctx.zero_fp;
    let modulus = tctx.modulus;
    let limits = tctx.limits;
    let max_solutions = tctx.max_solutions;
    if state.sols.len() >= max_solutions {
        state.exact_complete = false;
        return Ok(());
    }
    if remaining_vars == 0 {
        if verify_fp_point(tctx.equations, tctx.invertibles, &state.partial) {
            state.sols.push(state.partial.clone());
        }
        return Ok(());
    }
    crate::control::check_cancelled("fp_triangular_solve").map_err(map_fp_alg_err)?;
    let var_idx = remaining_vars - 1;
    let mut univar_polys: Vec<Vec<FpElem>> = Vec::new();
    for p in basis {
        if let Some(u) = as_univariate_in(p, var_idx, zero_fp, limits)? {
            if u.len() > 1 {
                univar_polys.push(u);
            } else if u.len() == 1 {
                return Ok(());
            }
        }
    }
    let mut univar_invs: Vec<Vec<FpElem>> = Vec::new();
    for g in active_invs {
        if g.is_zero() {
            return Ok(());
        }
        if let Some(ug) = as_univariate_in(g, var_idx, zero_fp, limits)? {
            if ug.len() <= 1 && ug.first().is_none_or(FpElem::is_zero) {
                return Ok(());
            }
            if ug.len() > 1 {
                univar_invs.push(ug);
            }
        }
    }
    let mut candidates: Vec<FpElem> = if let Some(first) = univar_polys.first() {
        let mut combined = first.clone();
        for other in univar_polys.iter().skip(1) {
            combined = poly1_gcd(&combined, other, zero_fp);
        }
        if combined.len() <= 1 {
            return Ok(());
        }
        fp_roots_via_frobenius(&combined, zero_fp, modulus, limits)?
    } else {
        state.exact_complete = false;
        let max_scan = state.budget.clamp(1, 16);
        (0..max_scan)
            .filter_map(|i| {
                let b = BigUint::from(i as u64);
                (b < *modulus).then(|| FpElem::from_checked_prime(BigInt::from(b), modulus.clone()))
            })
            .collect()
    };
    if !univar_invs.is_empty() {
        candidates.retain(|r| {
            univar_invs.iter().all(|ug| {
                let mut acc = zero_fp.clone();
                for c in ug.iter().rev() {
                    acc = acc.mul_ref(r).add_ref(c);
                }
                !acc.is_zero()
            })
        });
    }

    for root in candidates {
        if state.sols.len() >= max_solutions {
            state.exact_complete = false;
            break;
        }
        if state.budget == 0 {
            state.exact_complete = false;
            break;
        }
        state.budget -= 1;
        state.partial[var_idx] = root.clone();
        let bind = BTreeMap::from([(var_idx, root)]);
        let mut next_basis = Vec::with_capacity(basis.len());
        let mut contradiction = false;
        for p in basis {
            let sub = p.try_partial_eval(&bind).map_err(map_fp_alg_err)?;
            if !sub.is_zero() {
                if sub.is_constant() {
                    contradiction = true;
                    break;
                }
                next_basis.push(sub);
            }
        }
        if contradiction {
            continue;
        }
        let mut next_invs = Vec::with_capacity(active_invs.len());
        let mut inv_zeroed = false;
        for g in active_invs {
            let sub_g = g.try_partial_eval(&bind).map_err(map_fp_alg_err)?;
            if sub_g.is_zero() {
                inv_zeroed = true;
                break;
            }
            if !sub_g.is_constant() {
                next_invs.push(sub_g);
            }
        }
        if inv_zeroed {
            continue;
        }
        solve_triangular_fp_rec(remaining_vars - 1, &next_basis, &next_invs, tctx, state)?;
    }
    Ok(())
}

pub(super) fn map_fp_alg_err(err: AlgebraError) -> SilenceReason {
    SilenceReason::from_algebra_with(err, |other| SilenceReason::QuotientIdealOutOfScope {
        detail: other.to_string(),
    })
}

// =========================================================================
// F_p 1 変数多項式演算と Frobenius / Cantor–Zassenhaus 根探索
// =========================================================================

pub(crate) fn as_univariate_in(
    poly: &Poly<FpElem>,
    target_var: usize,
    zero_fp: &FpElem,
    limits: &ShigureLimits,
) -> Result<Option<Vec<FpElem>>, SilenceReason> {
    let mut max_deg = 0usize;
    for m in poly.terms().keys() {
        for (idx, &e) in m.exps().iter().enumerate() {
            if idx != target_var && e > 0 {
                return Ok(None);
            }
        }
        max_deg = max_deg.max(m.exps()[target_var] as usize);
    }
    if poly.terms().is_empty() {
        return Ok(Some(Vec::new()));
    }
    if max_deg.saturating_add(1) > limits.max_poly_terms {
        return Err(SilenceReason::ResourceLimitExceeded {
            limit_name: "max_poly_terms".to_owned(),
            limit: limits.max_poly_terms as u64,
            observed: (max_deg as u64).saturating_add(1),
            detail: format!(
                "Fp univariate polynomial degree+1 ({}) exceeds max_poly_terms ({})",
                max_deg.saturating_add(1),
                limits.max_poly_terms
            ),
        });
    }
    let mut coeffs = vec![zero_fp.clone(); max_deg + 1];
    for (m, c) in poly.terms() {
        let d = m.exps()[target_var] as usize;
        coeffs[d] = coeffs[d].add_ref(c);
    }
    trim_poly1(&mut coeffs);
    Ok(Some(coeffs))
}

fn trim_poly1(p: &mut Vec<FpElem>) {
    while p.last().is_some_and(FpElem::is_zero) {
        p.pop();
    }
}

fn poly1_make_monic(mut p: Vec<FpElem>) -> Vec<FpElem> {
    trim_poly1(&mut p);
    let Some(lc) = p.last().cloned() else {
        return p;
    };
    if lc.is_one() {
        return p;
    }
    let inv = lc.inv().expect("nonzero field element");
    for c in &mut p {
        *c = c.mul_ref(&inv);
    }
    p
}

fn poly1_mul_mod(a: &[FpElem], b: &[FpElem], m: &[FpElem], zero_fp: &FpElem) -> Vec<FpElem> {
    let mut prod = vec![zero_fp.clone(); a.len() + b.len()];
    for (i, ca) in a.iter().enumerate() {
        if ca.is_zero() {
            continue;
        }
        for (j, cb) in b.iter().enumerate() {
            prod[i + j] = prod[i + j].add_ref(&ca.mul_ref(cb));
        }
    }
    poly1_rem(prod, m)
}

fn poly1_rem(mut a: Vec<FpElem>, m: &[FpElem]) -> Vec<FpElem> {
    trim_poly1(&mut a);
    let m_monic = poly1_make_monic(m.to_vec());
    let dm = m_monic.len() - 1;
    while a.len() >= m_monic.len() {
        let shift = a.len() - m_monic.len();
        let factor = a.last().expect("nonempty").clone();
        for (i, mc) in m_monic.iter().enumerate() {
            a[i + shift] = a[i + shift].sub_ref(&factor.mul_ref(mc));
        }
        while a.len() > dm && a.last().is_some_and(FpElem::is_zero) {
            a.pop();
        }
        trim_poly1(&mut a);
    }
    a
}

fn poly1_gcd(a: &[FpElem], b: &[FpElem], zero_fp: &FpElem) -> Vec<FpElem> {
    let _ = zero_fp;
    let mut x = poly1_make_monic(a.to_vec());
    let mut y = poly1_make_monic(b.to_vec());
    while !y.is_empty() {
        let r = poly1_rem(x, &y);
        x = y;
        y = r;
    }
    poly1_make_monic(x)
}

fn poly1_pow_mod(base: &[FpElem], exp: &BigUint, m: &[FpElem], zero_fp: &FpElem) -> Vec<FpElem> {
    let one = FpElem::from_checked_prime(BigInt::from(1), zero_fp.modulus().clone());
    let mut res = poly1_rem(vec![one], m);
    let mut cur = poly1_rem(base.to_vec(), m);
    let bits = exp.bits();
    for bit_idx in 0..bits {
        if exp.bit(bit_idx) {
            res = poly1_mul_mod(&res, &cur, m, zero_fp);
        }
        if bit_idx + 1 < bits {
            cur = poly1_mul_mod(&cur, &cur, m, zero_fp);
        }
    }
    res
}

fn poly1_eval(p: &[FpElem], x: &FpElem, zero_fp: &FpElem) -> FpElem {
    let mut acc = zero_fp.clone();
    for c in p.iter().rev() {
        acc = acc.mul_ref(x).add_ref(c);
    }
    acc
}

pub(crate) fn fp_roots_via_frobenius(
    g: &[FpElem],
    zero_fp: &FpElem,
    modulus: &BigUint,
    limits: &ShigureLimits,
) -> Result<Vec<FpElem>, SilenceReason> {
    let one = FpElem::from_checked_prime(BigInt::from(1), modulus.clone());
    let t_poly = vec![zero_fp.clone(), one.clone()];
    let mut tp = poly1_pow_mod(&t_poly, modulus, g, zero_fp);
    if tp.len() < 2 {
        tp.resize(2, zero_fp.clone());
    }
    tp[1] = tp[1].sub_ref(&one);
    trim_poly1(&mut tp);
    let linear_prod = poly1_gcd(g, &tp, zero_fp);
    if linear_prod.len() <= 1 {
        return Ok(Vec::new());
    }
    if *modulus == BigUint::from(2u32) {
        let r0 = zero_fp.clone();
        let r1 = one;
        let mut out = Vec::new();
        for r in [r0, r1] {
            if poly1_eval(&linear_prod, &r, zero_fp).is_zero() {
                out.push(r);
            }
        }
        return Ok(out);
    }

    let half_pm1 = (modulus - BigUint::from(1u32)) >> 1;
    let mut roots = Vec::new();
    let mut stack = vec![linear_prod];
    let mut shift = 0u64;
    let max_shift = limits.max_fp_points.max(1) as u64;
    let mut prng_state: u64 = 0x517c_c1b7_2722_0a95;
    while let Some(poly) = stack.pop() {
        let deg = poly.len().saturating_sub(1);
        if deg == 0 {
            continue;
        }
        if deg == 1 {
            // `a * t + b = 0` => `t = -b / a`
            let a = poly[1].inv().expect("nonzero lc");
            let r = poly[0].neg_elem().mul_ref(&a);
            if !roots.contains(&r) {
                roots.push(r);
            }
            continue;
        }
        let mut split_done = false;
        while shift < max_shift {
            crate::control::check_cancelled("fp_cz_split").map_err(map_fp_alg_err)?;
            let cand_val = if shift == 0 {
                0u64
            } else {
                prng_state = prng_state.wrapping_add(0x9e37_79b9_7f4a_7c15);
                let mut z = prng_state;
                z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
                z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
                z ^ (z >> 31)
            };
            let a_fp = FpElem::from_checked_prime(BigInt::from(cand_val), modulus.clone());
            shift += 1;
            if poly1_eval(&poly, &a_fp.neg_elem(), zero_fp).is_zero() {
                let lin = vec![a_fp.clone(), one.clone()];
                let q = poly1_div_exact(&poly, &lin);
                roots.push(a_fp.neg_elem());
                stack.push(q);
                split_done = true;
                break;
            }
            let base = vec![a_fp, one.clone()];
            let mut pow = poly1_pow_mod(&base, &half_pm1, &poly, zero_fp);
            if pow.is_empty() {
                pow.push(zero_fp.clone());
            }
            pow[0] = pow[0].sub_ref(&one);
            trim_poly1(&mut pow);
            let factor = poly1_gcd(&poly, &pow, zero_fp);
            let fd = factor.len().saturating_sub(1);
            if fd > 0 && fd < deg {
                let other = poly1_div_exact(&poly, &factor);
                stack.push(factor);
                stack.push(other);
                split_done = true;
                break;
            }
        }
        if !split_done {
            return Err(SilenceReason::ResourceLimitExceeded {
                limit_name: "max_fp_points".to_owned(),
                limit: max_shift,
                observed: shift,
                detail: "Cantor-Zassenhaus Fp univariate splitting exceeded shift budget"
                    .to_owned(),
            });
        }
    }
    roots.sort();
    Ok(roots)
}

fn poly1_div_exact(a: &[FpElem], d: &[FpElem]) -> Vec<FpElem> {
    let mut rem = a.to_vec();
    let d = poly1_make_monic(d.to_vec());
    let dd = d.len() - 1;
    let mut q = vec![d[0].zero_like(); rem.len().saturating_sub(dd)];
    while rem.len() >= d.len() {
        let shift = rem.len() - d.len();
        let lc = rem.last().expect("nonempty").clone();
        q[shift] = lc.clone();
        for (i, dc) in d.iter().enumerate() {
            rem[i + shift] = rem[i + shift].sub_ref(&lc.mul_ref(dc));
        }
        trim_poly1(&mut rem);
    }
    trim_poly1(&mut q);
    q
}
