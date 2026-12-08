//! 有限体 `F_p` 上の商環イデアル所属層別・RREF／Frobenius GCD／Lex 消去による代数求解核。

use crate::algebra::MonomialOrder;
use crate::algebra::artin::{AffineSolutionField, solve_affine_field};
use crate::algebra::groebner_field::{GroebnerBasisField, rabinowitsch_solve_field_with_limits};
use crate::algebra::linear::solve_fp_enumeration;
use crate::algebra::poly::{AlgebraError, Monomial, Poly, VarOrder};
use crate::algebra::scalar::{FpElem, RingCoeff};
use crate::ir::result::{EmptyWitness, SilenceReason};
use crate::limits::ShigureLimits;
use num_bigint::{BigInt, BigUint};
use std::collections::BTreeMap;

/// `F_p` 商環上のイデアル所属が成り立つ局所閉層 `V(equations) ∩ D(invertibles)`。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuotientStratumFp {
    pub equations: Vec<Poly<FpElem>>,
    pub invertibles: Vec<Poly<FpElem>>,
}

/// `solve_fp_algebraic` の確定判定結果。
#[derive(Clone, Debug)]
pub enum FpAlgebraicOutcome {
    Solutions(Vec<Vec<FpElem>>),
    Empty { witness: Option<EmptyWitness> },
}

type StatePolyFp = BTreeMap<Monomial, Poly<FpElem>>;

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
    let total_vars = state_count + param_vars.len();
    if target.num_vars() != total_vars || source_ideal.iter().any(|g| g.num_vars() != total_vars) {
        return Err(SilenceReason::QuotientIdealOutOfScope {
            detail: "variable count mismatch between state/parameter ring and Fp quotient polynomials".to_owned(),
        });
    }
    let target_y = split_to_state_poly_fp(target, state_count, param_vars.len(), zero_fp);
    let gens_y: Vec<StatePolyFp> = source_ideal
        .iter()
        .map(|g| split_to_state_poly_fp(g, state_count, param_vars.len(), zero_fp))
        .collect();
    let mut strata = Vec::new();
    let mut visited = 0usize;
    stratify_fp_branch(
        &target_y,
        &gens_y,
        Vec::new(),
        Vec::new(),
        param_vars,
        zero_fp,
        limits,
        &mut strata,
        &mut visited,
    )?;
    Ok(strata)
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
    let zero_fp = FpElem::zero(modulus.clone()).ok_or_else(|| SilenceReason::UnsupportedCoeffRing {
        domain: crate::ir::term::CoeffDomain::Fp(modulus.clone()),
        detail: format!("modulus `{modulus}` is not prime"),
    })?;

    if n == 0
        || (equations.is_empty()
            && invertibles.is_empty()
            && domain_fits_enum(modulus, n, limits.max_fp_points))
    {
        let fp_res = solve_fp_enumeration(equations, invertibles, n, modulus, limits.max_fp_points)?;
        return Ok(if fp_res.solutions.is_empty() {
            FpAlgebraicOutcome::Empty { witness: None }
        } else {
            FpAlgebraicOutcome::Solutions(fp_res.solutions.into_iter().take(max_solutions.max(1)).collect())
        });
    }

    // 1. Rabinowitsch + 体上 Gröbner 消去で閉包空性を先に確定する（大きな素数でも即 Refuted）。
    let rab = rabinowitsch_solve_field_with_limits(
        equations,
        invertibles,
        vars,
        zero_fp.clone(),
        limits,
    )
    .map_err(map_fp_alg_err)?;
    if rab.is_empty_over_closure {
        return Ok(FpAlgebraicOutcome::Empty {
            witness: rab.empty_witness,
        });
    }

    // 2. 消去結果が純アフィン系なら体上 RREF で大規模空間を直接求解・サンプリングする。
    if rab.parameter_equations.iter().all(Poly::is_affine) {
        let (mat, rhs) = extract_affine_fp(&rab.parameter_equations, n, &zero_fp);
        match solve_affine_field(&mat, &rhs, n, &zero_fp).map_err(map_fp_alg_err)? {
            AffineSolutionField::Inconsistent { .. } => {
                return Ok(FpAlgebraicOutcome::Empty { witness: None });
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
        let fp_res = solve_fp_enumeration(equations, invertibles, n, modulus, limits.max_fp_points)?;
        return Ok(if fp_res.solutions.is_empty() {
            FpAlgebraicOutcome::Empty { witness: None }
        } else {
            FpAlgebraicOutcome::Solutions(fp_res.solutions.into_iter().take(max_solutions.max(1)).collect())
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
    let mut sols = Vec::new();
    let mut partial = vec![zero_fp.clone(); n];
    let mut node_budget = limits.max_fp_points.max(1);
    let mut exact_complete = true;
    let tri_ctx = TriangularFpCtx {
        equations,
        invertibles,
        zero_fp: &zero_fp,
        modulus,
        limits,
        max_solutions: max_solutions.max(1),
    };
    solve_triangular_fp_rec(
        n,
        lex_gb.basis_polys(),
        &tri_ctx,
        &mut node_budget,
        &mut exact_complete,
        &mut partial,
        &mut sols,
    )?;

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
        return Ok(Some(if verify_fp_point(equations, invertibles, particular) {
            FpAlgebraicOutcome::Solutions(vec![particular.to_vec()])
        } else {
            FpAlgebraicOutcome::Empty { witness: None }
        }));
    }
    let one = FpElem::from_checked_prime(BigInt::from(1), modulus.clone());
    if verify_fp_point(equations, invertibles, particular) {
        found.push(particular.to_vec());
    }
    let mut scalar = FpElem::from_checked_prime(BigInt::from(1), modulus.clone());
    let mut step = 0usize;
    while found.len() < want && step < max_probes {
        for basis_vec in kernel_basis {
            if found.len() >= want || step >= max_probes {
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
        scalar = scalar.add_ref(&one);
        if scalar.is_zero() {
            break;
        }
    }
    if !found.is_empty() {
        return Ok(Some(FpAlgebraicOutcome::Solutions(found)));
    }
    Ok(None)
}

fn verify_fp_point(equations: &[Poly<FpElem>], invertibles: &[Poly<FpElem>], pt: &[FpElem]) -> bool {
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

fn solve_triangular_fp_rec(
    remaining_vars: usize,
    basis: &[Poly<FpElem>],
    tctx: &TriangularFpCtx<'_>,
    budget: &mut usize,
    exact_complete: &mut bool,
    partial: &mut Vec<FpElem>,
    sols: &mut Vec<Vec<FpElem>>,
) -> Result<(), SilenceReason> {
    let zero_fp = tctx.zero_fp;
    let modulus = tctx.modulus;
    let limits = tctx.limits;
    let max_solutions = tctx.max_solutions;
    if sols.len() >= max_solutions {
        *exact_complete = false;
        return Ok(());
    }
    if remaining_vars == 0 {
        if verify_fp_point(tctx.equations, tctx.invertibles, partial) {
            sols.push(partial.clone());
        }
        return Ok(());
    }
    crate::control::check_cancelled("fp_triangular_solve").map_err(map_fp_alg_err)?;
    let var_idx = remaining_vars - 1;
    let mut univar_polys: Vec<Vec<FpElem>> = Vec::new();
    for p in basis {
        if let Some(u) = as_univariate_in(p, var_idx, zero_fp)
            && u.len() > 1
        {
            univar_polys.push(u);
        } else if let Some(u) = as_univariate_in(p, var_idx, zero_fp)
            && u.len() == 1
        {
            return Ok(());
        }
    }
    let candidates: Vec<FpElem> = if let Some(first) = univar_polys.first() {
        let mut combined = first.clone();
        for other in univar_polys.iter().skip(1) {
            combined = poly1_gcd(&combined, other, zero_fp);
        }
        if combined.len() <= 1 {
            return Ok(());
        }
        fp_roots_via_frobenius(&combined, zero_fp, modulus, limits)?
    } else {
        *exact_complete = false;
        let max_scan = (*budget).clamp(1, 16);
        (0..max_scan)
            .filter_map(|i| {
                let b = BigUint::from(i as u64);
                (b < *modulus).then(|| FpElem::from_checked_prime(BigInt::from(b), modulus.clone()))
            })
            .collect()
    };

    for root in candidates {
        if sols.len() >= max_solutions {
            *exact_complete = false;
            break;
        }
        if *budget == 0 {
            *exact_complete = false;
            break;
        }
        *budget -= 1;
        partial[var_idx] = root.clone();
        let bind = BTreeMap::from([(var_idx, root)]);
        let mut next_basis = Vec::with_capacity(basis.len());
        let mut contradiction = false;
        for p in basis {
            let sub = p.partial_eval(&bind);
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
        solve_triangular_fp_rec(
            remaining_vars - 1,
            &next_basis,
            tctx,
            budget,
            exact_complete,
            partial,
            sols,
        )?;
    }
    Ok(())
}

fn as_univariate_in(poly: &Poly<FpElem>, target_var: usize, zero_fp: &FpElem) -> Option<Vec<FpElem>> {
    let mut coeffs = Vec::new();
    for (m, c) in poly.terms() {
        for (idx, &e) in m.exps().iter().enumerate() {
            if idx != target_var && e > 0 {
                return None;
            }
        }
        let d = m.exps()[target_var] as usize;
        if coeffs.len() <= d {
            coeffs.resize(d + 1, zero_fp.clone());
        }
        coeffs[d] = coeffs[d].add_ref(c);
    }
    trim_poly1(&mut coeffs);
    Some(coeffs)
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

fn fp_roots_via_frobenius(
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
    let max_shift = (limits.max_fp_points as u64).clamp(64, 4096);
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
            let a_fp = FpElem::from_checked_prime(BigInt::from(shift), modulus.clone());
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
                limit: limits.max_fp_points as u64,
                observed: shift,
                detail: "Cantor-Zassenhaus Fp univariate splitting exceeded shift budget".to_owned(),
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

fn extract_affine_fp(
    equations: &[Poly<FpElem>],
    num_vars: usize,
    zero_fp: &FpElem,
) -> (Vec<Vec<FpElem>>, Vec<FpElem>) {
    let mut mat = Vec::with_capacity(equations.len());
    let mut rhs = Vec::with_capacity(equations.len());
    for poly in equations {
        let mut row = vec![zero_fp.clone(); num_vars];
        let mut constant = zero_fp.clone();
        for (mono, coeff) in poly.terms() {
            if mono.is_one() {
                constant = coeff.clone();
            } else if let Some((idx, _)) = mono.exps().iter().enumerate().find(|(_, e)| **e == 1) {
                row[idx] = coeff.clone();
            }
        }
        mat.push(row);
        rhs.push(constant.neg_elem());
    }
    (mat, rhs)
}

fn split_to_state_poly_fp(
    poly: &Poly<FpElem>,
    state_count: usize,
    param_count: usize,
    zero_fp: &FpElem,
) -> StatePolyFp {
    let mut out: StatePolyFp = BTreeMap::new();
    for (mono, coeff) in poly.terms() {
        let y_mono = Monomial::from_exps(mono.exps()[..state_count].to_vec());
        let c_mono = Monomial::from_exps(mono.exps()[state_count..].to_vec());
        let entry = out
            .entry(y_mono)
            .or_insert_with(|| Poly::zero(param_count, zero_fp.clone()));
        entry.add_term(c_mono, coeff.clone());
    }
    out.retain(|_, c| !c.is_zero());
    out
}

fn reduce_state_poly_fp(
    sp: &StatePolyFp,
    param_gb: &GroebnerBasisField<FpElem>,
    limits: &ShigureLimits,
) -> Result<StatePolyFp, AlgebraError> {
    let mut out = BTreeMap::new();
    for (y_mono, c_poly) in sp {
        let red = param_gb.normal_form_with_limits(c_poly, limits)?;
        if !red.is_zero() {
            out.insert(y_mono.clone(), red);
        }
    }
    Ok(out)
}

fn leading_state_term_fp(sp: &StatePolyFp) -> Option<(&Monomial, &Poly<FpElem>)> {
    sp.iter()
        .max_by(|(m1, _), (m2, _)| m1.cmp_order(m2, MonomialOrder::Grevlex))
}

fn can_vanish_on_branch_fp(
    p: &Poly<FpElem>,
    eqs: &[Poly<FpElem>],
    invs: &[Poly<FpElem>],
    param_vars: &VarOrder,
    zero_fp: &FpElem,
    limits: &ShigureLimits,
) -> Result<bool, AlgebraError> {
    if p.is_constant() {
        return Ok(p.is_zero());
    }
    let mut with_p = eqs.to_vec();
    with_p.push(p.clone());
    let rab = rabinowitsch_solve_field_with_limits(
        &with_p,
        invs,
        param_vars,
        zero_fp.clone(),
        limits,
    )?;
    Ok(!rab.is_empty_over_closure)
}

fn pseudo_reduce_state_poly_fp(
    target: &StatePolyFp,
    basis: &[StatePolyFp],
    param_gb: &GroebnerBasisField<FpElem>,
    limits: &ShigureLimits,
) -> Result<StatePolyFp, AlgebraError> {
    let mut cur = reduce_state_poly_fp(target, param_gb, limits)?;
    let mut rem = BTreeMap::new();
    while let Some((lm_ref, lc_ref)) = leading_state_term_fp(&cur) {
        let lm_cur = lm_ref.clone();
        let lc_cur = lc_ref.clone();
        let mut divided = false;
        for g in basis {
            if let Some((lm_g, lc_g)) = leading_state_term_fp(g)
                && let Some(shift) = lm_cur.div_exact(lm_g)
            {
                let scaled = scale_state_poly_fp(&cur, lc_g, limits)?;
                let shifted_g = mul_state_poly_fp(g, &shift, &lc_cur, limits)?;
                let next = sub_state_poly_fp(&scaled, &shifted_g);
                cur = reduce_state_poly_fp(&next, param_gb, limits)?;
                if !rem.is_empty() {
                    let rem_scaled = scale_state_poly_fp(&rem, lc_g, limits)?;
                    rem = reduce_state_poly_fp(&rem_scaled, param_gb, limits)?;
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

#[allow(clippy::too_many_arguments)]
fn stratify_fp_branch(
    target: &StatePolyFp,
    gens: &[StatePolyFp],
    equations: Vec<Poly<FpElem>>,
    invertibles: Vec<Poly<FpElem>>,
    param_vars: &VarOrder,
    zero_fp: &FpElem,
    limits: &ShigureLimits,
    out: &mut Vec<QuotientStratumFp>,
    visited_branches: &mut usize,
) -> Result<(), SilenceReason> {
    crate::control::check_cancelled("fp_quotient_stratify").map_err(map_fp_alg_err)?;
    *visited_branches += 1;
    if *visited_branches > limits.max_quotient_branches {
        return Err(SilenceReason::ResourceLimitExceeded {
            limit_name: "max_quotient_branches".to_owned(),
            limit: limits.max_quotient_branches as u64,
            observed: *visited_branches as u64,
            detail: format!("Fp quotient stratification exceeded branch limit ({})", limits.max_quotient_branches),
        });
    }

    let rab = rabinowitsch_solve_field_with_limits(
        &equations,
        &invertibles,
        param_vars,
        zero_fp.clone(),
        limits,
    )
    .map_err(map_fp_alg_err)?;
    if rab.is_empty_over_closure {
        return Ok(());
    }
    let clean_eqs = rab.parameter_equations;
    let param_gb = GroebnerBasisField::compute_with_limits(
        &clean_eqs,
        param_vars.clone(),
        MonomialOrder::Grevlex,
        zero_fp.clone(),
        limits,
    )
    .map_err(map_fp_alg_err)?;

    let mut cur_gens: Vec<StatePolyFp> = Vec::with_capacity(gens.len());
    for g in gens {
        let red = reduce_state_poly_fp(g, &param_gb, limits).map_err(map_fp_alg_err)?;
        if !red.is_empty() {
            cur_gens.push(red);
        }
    }
    let cur_target = reduce_state_poly_fp(target, &param_gb, limits).map_err(map_fp_alg_err)?;

    if cur_target.is_empty() {
        out.push(QuotientStratumFp { equations: clean_eqs, invertibles });
        return Ok(());
    }
    if cur_gens.is_empty() {
        let mut full_eqs = clean_eqs;
        full_eqs.extend(cur_target.into_values());
        let final_rab = rabinowitsch_solve_field_with_limits(
            &full_eqs,
            &invertibles,
            param_vars,
            zero_fp.clone(),
            limits,
        )
        .map_err(map_fp_alg_err)?;
        if !final_rab.is_empty_over_closure {
            out.push(QuotientStratumFp { equations: final_rab.parameter_equations, invertibles });
        }
        return Ok(());
    }

    for g in &cur_gens {
        if let Some((_, lc)) = leading_state_term_fp(g)
            && can_vanish_on_branch_fp(lc, &clean_eqs, &invertibles, param_vars, zero_fp, limits)
                .map_err(map_fp_alg_err)?
        {
            let mut eq_z = clean_eqs.clone();
            eq_z.push(lc.clone());
            stratify_fp_branch(
                &cur_target,
                &cur_gens,
                eq_z,
                invertibles.clone(),
                param_vars,
                zero_fp,
                limits,
                out,
                visited_branches,
            )?;
            let mut inv_nz = invertibles;
            if !inv_nz.contains(lc) {
                inv_nz.push(lc.clone());
            }
            return stratify_fp_branch(
                &cur_target,
                &cur_gens,
                clean_eqs,
                inv_nz,
                param_vars,
                zero_fp,
                limits,
                out,
                visited_branches,
            );
        }
    }

    // 全生成元の先頭 y 係数がこの枝上で可逆。y 方向の S 多項式補完を行う。
    let mut pairs: Vec<(usize, usize)> = Vec::new();
    for i in 0..cur_gens.len() {
        for j in (i + 1)..cur_gens.len() {
            pairs.push((i, j));
        }
    }
    let mut pair_steps = 0usize;
    while let Some((i, j)) = pairs.pop() {
        pair_steps += 1;
        if pair_steps > limits.max_quotient_y_pairs {
            return Err(SilenceReason::ResourceLimitExceeded {
                limit_name: "max_quotient_y_pairs".to_owned(),
                limit: limits.max_quotient_y_pairs as u64,
                observed: pair_steps as u64,
                detail: format!(
                    "parametric Fp y-Groebner completion exceeded pair limit ({})",
                    limits.max_quotient_y_pairs
                ),
            });
        }
        let Some((lm_i, lc_i)) = leading_state_term_fp(&cur_gens[i]) else { continue; };
        let Some((lm_j, lc_j)) = leading_state_term_fp(&cur_gens[j]) else { continue; };
        if lm_i.gcd_is_one(lm_j) {
            continue;
        }
        let lcm = lm_i.lcm(lm_j);
        let shift_i = lcm.div_exact(lm_i).expect("lcm divisible by lm_i");
        let shift_j = lcm.div_exact(lm_j).expect("lcm divisible by lm_j");
        let lhs = mul_state_poly_fp(&cur_gens[i], &shift_i, lc_j, limits).map_err(map_fp_alg_err)?;
        let rhs = mul_state_poly_fp(&cur_gens[j], &shift_j, lc_i, limits).map_err(map_fp_alg_err)?;
        let s_raw = sub_state_poly_fp(&lhs, &rhs);
        let s_red = pseudo_reduce_state_poly_fp(&s_raw, &cur_gens, &param_gb, limits).map_err(map_fp_alg_err)?;
        if !s_red.is_empty() {
            if let Some((_, new_lc_ref)) = leading_state_term_fp(&s_red) {
                let new_lc = new_lc_ref.clone();
                if can_vanish_on_branch_fp(&new_lc, &clean_eqs, &invertibles, param_vars, zero_fp, limits)
                    .map_err(map_fp_alg_err)?
                {
                    cur_gens.push(s_red);
                    let mut eq_z = clean_eqs.clone();
                    eq_z.push(new_lc.clone());
                    stratify_fp_branch(
                        &cur_target,
                        &cur_gens,
                        eq_z,
                        invertibles.clone(),
                        param_vars,
                        zero_fp,
                        limits,
                        out,
                        visited_branches,
                    )?;
                    let mut inv_nz = invertibles;
                    if !inv_nz.contains(&new_lc) {
                        inv_nz.push(new_lc);
                    }
                    return stratify_fp_branch(
                        &cur_target,
                        &cur_gens,
                        clean_eqs,
                        inv_nz,
                        param_vars,
                        zero_fp,
                        limits,
                        out,
                        visited_branches,
                    );
                }
            }
            let new_idx = cur_gens.len();
            for prev in 0..new_idx {
                pairs.push((prev, new_idx));
            }
            cur_gens.push(s_red);
        }
    }

    let rem = pseudo_reduce_state_poly_fp(&cur_target, &cur_gens, &param_gb, limits).map_err(map_fp_alg_err)?;
    let mut final_eqs = clean_eqs;
    final_eqs.extend(rem.into_values());
    let final_rab = rabinowitsch_solve_field_with_limits(
        &final_eqs,
        &invertibles,
        param_vars,
        zero_fp.clone(),
        limits,
    )
    .map_err(map_fp_alg_err)?;
    if !final_rab.is_empty_over_closure {
        out.push(QuotientStratumFp { equations: final_rab.parameter_equations, invertibles });
    }
    Ok(())
}

fn scale_state_poly_fp(sp: &StatePolyFp, factor: &Poly<FpElem>, limits: &ShigureLimits) -> Result<StatePolyFp, AlgebraError> {
    let mut out = BTreeMap::new();
    for (m, c) in sp {
        let p = c.checked_mul_bounded(factor, limits, "fp_quotient_scale")?;
        if !p.is_zero() {
            out.insert(m.clone(), p);
        }
    }
    Ok(out)
}

fn mul_state_poly_fp(
    sp: &StatePolyFp,
    y_shift: &Monomial,
    c_factor: &Poly<FpElem>,
    limits: &ShigureLimits,
) -> Result<StatePolyFp, AlgebraError> {
    let mut out = BTreeMap::new();
    for (m, c) in sp {
        let prod = c.checked_mul_bounded(c_factor, limits, "fp_quotient_mul")?;
        if !prod.is_zero() {
            let nm = m.checked_mul(y_shift).ok_or_else(|| AlgebraError::OutOfScope {
                detail: "monomial exponent overflow in Fp quotient stratification".to_owned(),
            })?;
            out.insert(nm, prod);
        }
    }
    Ok(out)
}

fn sub_state_poly_fp(lhs: &StatePolyFp, rhs: &StatePolyFp) -> StatePolyFp {
    let mut out = lhs.clone();
    for (m, rc) in rhs {
        if let Some(lc) = out.get_mut(m) {
            *lc = lc.sub(rc);
        } else {
            out.insert(m.clone(), rc.neg());
        }
    }
    out.retain(|_, c| !c.is_zero());
    out
}

fn map_fp_alg_err(err: AlgebraError) -> SilenceReason {
    SilenceReason::from_algebra_with(err, |other| SilenceReason::QuotientIdealOutOfScope {
        detail: other.to_string(),
    })
}
