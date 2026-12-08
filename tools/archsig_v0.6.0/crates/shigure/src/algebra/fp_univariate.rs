//! 有限体 `F_p` 上の 1 変数多項式演算と Frobenius / Cantor–Zassenhaus 根探索。

use crate::algebra::poly::Poly;
use crate::algebra::scalar::{FpElem, RingCoeff};
use crate::ir::result::SilenceReason;
use crate::limits::ShigureLimits;
use num_bigint::{BigInt, BigUint};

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

pub(super) fn trim_poly1(p: &mut Vec<FpElem>) {
    while p.last().is_some_and(FpElem::is_zero) {
        p.pop();
    }
}

pub(super) fn poly1_make_monic(mut p: Vec<FpElem>) -> Vec<FpElem> {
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

pub(super) fn poly1_gcd(a: &[FpElem], b: &[FpElem], zero_fp: &FpElem) -> Vec<FpElem> {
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
            crate::control::check_cancelled("fp_cz_split")
                .map_err(super::fp_solve::map_fp_alg_err)?;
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
