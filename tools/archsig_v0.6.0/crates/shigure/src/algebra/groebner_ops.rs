//! Q 上の Gröbner 基底向け S-多項式・簡約・商付き除算・相互簡約サブルーチン。

use super::groebner::TrackedPoly;
use crate::algebra::MonomialOrder;
use crate::algebra::poly::{AlgebraError, Monomial, Poly};
use crate::algebra::scalar::Rat;
use crate::limits::{ShigureLimits, ShigureLimitsExt};

pub(super) fn make_monic_poly(
    mut poly: Poly<Rat>,
    order: MonomialOrder,
    limits: &ShigureLimits,
) -> Result<Poly<Rat>, AlgebraError> {
    let Some((_, lc)) = poly.leading_term(order) else {
        return Ok(poly);
    };
    if lc.is_one() {
        return Ok(poly);
    }
    let inv = lc.inv().expect("leading coefficient is nonzero");
    poly = poly.scale(&inv);
    limits.check_poly(&poly, "groebner_make_monic")?;
    Ok(poly)
}

pub(super) fn make_monic(
    mut tracked: TrackedPoly,
    order: MonomialOrder,
    limits: &ShigureLimits,
) -> Result<TrackedPoly, AlgebraError> {
    let Some((_, lc)) = tracked.poly.leading_term(order) else {
        return Ok(tracked);
    };
    if lc.is_one() {
        return Ok(tracked);
    }
    let inv = lc.inv().expect("leading coefficient is nonzero");
    tracked.poly = tracked.poly.scale(&inv);
    limits.check_poly(&tracked.poly, "groebner_make_monic")?;
    for c in &mut tracked.cofactors {
        *c = c.scale(&inv);
        limits.check_poly(c, "groebner_make_monic_cofactor")?;
    }
    Ok(tracked)
}

/// monic な正規化済み多項式ペアに対する S-多項式（逆数除算を省略する）。
pub(super) fn s_polynomial_poly(
    a: &Poly<Rat>,
    lm_a: &Monomial,
    b: &Poly<Rat>,
    lm_b: &Monomial,
    order: MonomialOrder,
    limits: &ShigureLimits,
) -> Result<Poly<Rat>, AlgebraError> {
    let lcm = lm_a.lcm(lm_b);
    let m_a = lcm.div_exact(lm_a).expect("lcm divisible by lm_a");
    let m_b = lcm.div_exact(lm_b).expect("lcm divisible by lm_b");
    let (_, lc_a) = a.leading_term(order).expect("S-poly a nonzero");
    let (_, lc_b) = b.leading_term(order).expect("S-poly b nonzero");
    let mut out = if lc_a.is_one() {
        a.checked_mul_term(&m_a, lc_a)?
    } else {
        let inv_a = lc_a.inv().expect("lc_a nonzero");
        a.checked_mul_term(&m_a, &inv_a)?
    };
    let factor_b = if lc_b.is_one() {
        lc_b.clone()
    } else {
        lc_b.inv().expect("lc_b nonzero")
    };
    out.checked_sub_mul_term_assign_bounded(b, &m_b, &factor_b, limits, "groebner_s_poly")?;
    Ok(out)
}

pub(super) fn s_polynomial_tracked(
    a: &TrackedPoly,
    lm_a: &Monomial,
    b: &TrackedPoly,
    lm_b: &Monomial,
    order: MonomialOrder,
    limits: &ShigureLimits,
) -> Result<TrackedPoly, AlgebraError> {
    let (_, lc_a) = a
        .poly
        .leading_term(order)
        .expect("S-polynomial requires nonzero polynomials");
    let (_, lc_b) = b
        .poly
        .leading_term(order)
        .expect("S-polynomial requires nonzero polynomials");
    let lcm = lm_a.lcm(lm_b);
    let m_a = lcm.div_exact(lm_a).expect("lcm divisible by lm_a");
    let m_b = lcm.div_exact(lm_b).expect("lcm divisible by lm_b");
    let inv_a = if lc_a.is_one() {
        lc_a.clone()
    } else {
        lc_a.inv().expect("lc_a nonzero")
    };
    let inv_b = if lc_b.is_one() {
        lc_b.clone()
    } else {
        lc_b.inv().expect("lc_b nonzero")
    };

    let mut poly = a.poly.checked_mul_term(&m_a, &inv_a)?;
    poly.checked_sub_mul_term_assign_bounded(&b.poly, &m_b, &inv_b, limits, "groebner_s_poly")?;
    let mut cofactors = Vec::with_capacity(a.cofactors.len());
    for (ca, cb) in a.cofactors.iter().zip(&b.cofactors) {
        let mut diff = ca.checked_mul_term(&m_a, &inv_a)?;
        diff.checked_sub_mul_term_assign_bounded(
            cb,
            &m_b,
            &inv_b,
            limits,
            "groebner_s_poly_cofactor",
        )?;
        cofactors.push(diff);
    }
    Ok(TrackedPoly { poly, cofactors })
}

pub(super) fn reduce_poly_only(
    target: &Poly<Rat>,
    basis: &[Poly<Rat>],
    basis_lms: &[Monomial],
    order: MonomialOrder,
    limits: &ShigureLimits,
) -> Result<Poly<Rat>, AlgebraError> {
    reduce_poly_only_skip(target, basis, basis_lms, None, order, limits)
}

pub(super) fn reduce_poly_only_skip(
    target: &Poly<Rat>,
    basis: &[Poly<Rat>],
    basis_lms: &[Monomial],
    skip_idx: Option<usize>,
    order: MonomialOrder,
    limits: &ShigureLimits,
) -> Result<Poly<Rat>, AlgebraError> {
    let n = target.num_vars();
    let mut p = target.clone();
    let mut rem = Poly::zero(n, Rat::zero());
    let mut red_steps = 0usize;

    while let Some((lm_p, lc_p)) = p.leading_term(order) {
        red_steps += 1;
        if red_steps & 63 == 0 {
            crate::control::check_cancelled("groebner_reduce")?;
        }
        let lm_p = lm_p.clone();
        let lc_p = lc_p.clone();
        let mut divided = false;
        for (idx, (g, lm_g)) in basis.iter().zip(basis_lms).enumerate() {
            if skip_idx == Some(idx) {
                continue;
            }
            if let Some(q_mono) = lm_p.div_exact(lm_g) {
                let lc_g = g
                    .leading_term(order)
                    .map(|(_, c)| c)
                    .expect("divisor in basis is nonzero");
                let q_coeff = if lc_g.is_one() {
                    lc_p.clone()
                } else {
                    let q = (&lc_p / lc_g).expect("divisor leading coeff nonzero");
                    limits.check_rat_bits(&q, "groebner_reduce_quotient")?;
                    q
                };
                p.checked_sub_mul_term_assign_bounded(
                    g,
                    &q_mono,
                    &q_coeff,
                    limits,
                    "groebner_reduce",
                )?;
                divided = true;
                break;
            }
        }
        if !divided {
            p.remove_term(&lm_p);
            rem.add_term(lm_p, lc_p);
            limits.check_poly(&rem, "groebner_reduce_rem")?;
        }
    }
    Ok(rem)
}

pub(super) fn reduce_tracked(
    target: &TrackedPoly,
    basis: &[TrackedPoly],
    basis_lms: &[Monomial],
    skip_idx: Option<usize>,
    order: MonomialOrder,
    limits: &ShigureLimits,
) -> Result<TrackedPoly, AlgebraError> {
    let n = target.poly.num_vars();
    let mut p = target.poly.clone();
    let mut cofactors = target.cofactors.clone();
    let mut rem = Poly::zero(n, Rat::zero());
    let mut red_steps = 0usize;

    while let Some((lm_p, lc_p)) = p.leading_term(order) {
        red_steps += 1;
        if red_steps & 63 == 0 {
            crate::control::check_cancelled("groebner_reduce")?;
        }
        let lm_p = lm_p.clone();
        let lc_p = lc_p.clone();
        let mut divided = false;
        for (idx, (g, lm_g)) in basis.iter().zip(basis_lms).enumerate() {
            if skip_idx == Some(idx) {
                continue;
            }
            if let Some(q_mono) = lm_p.div_exact(lm_g) {
                let lc_g = g
                    .poly
                    .leading_term(order)
                    .map(|(_, c)| c)
                    .expect("divisor in basis is nonzero");
                let q_coeff = if lc_g.is_one() {
                    lc_p.clone()
                } else {
                    let q = (&lc_p / lc_g).expect("divisor leading coeff nonzero");
                    limits.check_rat_bits(&q, "groebner_reduce_quotient")?;
                    q
                };
                p.checked_sub_mul_term_assign_bounded(
                    &g.poly,
                    &q_mono,
                    &q_coeff,
                    limits,
                    "groebner_reduce",
                )?;
                for (acc, gc) in cofactors.iter_mut().zip(&g.cofactors) {
                    if !gc.is_zero() {
                        acc.checked_sub_mul_term_assign_bounded(
                            gc,
                            &q_mono,
                            &q_coeff,
                            limits,
                            "groebner_reduce_cofactor",
                        )?;
                    }
                }
                divided = true;
                break;
            }
        }
        if !divided {
            p.remove_term(&lm_p);
            rem.add_term(lm_p, lc_p);
            limits.check_poly(&rem, "groebner_reduce_rem")?;
        }
    }

    Ok(TrackedPoly {
        poly: rem,
        cofactors,
    })
}

pub(super) fn divide_with_quotients(
    target: &Poly<Rat>,
    basis: &[TrackedPoly],
    order: MonomialOrder,
    limits: &ShigureLimits,
) -> Result<(Poly<Rat>, Vec<Poly<Rat>>), AlgebraError> {
    let n = target.num_vars();
    let mut p = target.clone();
    let mut rem = Poly::zero(n, Rat::zero());
    let mut quotients = vec![Poly::zero(n, Rat::zero()); basis.len()];
    let mut div_steps = 0usize;

    while let Some((lm_p, lc_p)) = p.leading_term(order) {
        div_steps += 1;
        if div_steps & 63 == 0 {
            crate::control::check_cancelled("groebner_divide")?;
        }
        let lm_p = lm_p.clone();
        let lc_p = lc_p.clone();
        let mut divided = false;
        for (idx, g) in basis.iter().enumerate() {
            if let Some((lm_g, lc_g)) = g.poly.leading_term(order)
                && let Some(q_mono) = lm_p.div_exact(lm_g)
            {
                let q_coeff = if lc_g.is_one() {
                    lc_p.clone()
                } else {
                    let q = (&lc_p / lc_g).expect("divisor leading coeff nonzero");
                    limits.check_rat_bits(&q, "groebner_divide_quotient")?;
                    q
                };
                p.checked_sub_mul_term_assign_bounded(
                    &g.poly,
                    &q_mono,
                    &q_coeff,
                    limits,
                    "groebner_divide",
                )?;
                quotients[idx].add_term(q_mono, q_coeff);
                limits.check_poly(&quotients[idx], "groebner_divide_quotients")?;
                divided = true;
                break;
            }
        }
        if !divided {
            p.remove_term(&lm_p);
            rem.add_term(lm_p, lc_p);
            limits.check_poly(&rem, "groebner_divide_rem")?;
        }
    }

    Ok((rem, quotients))
}

pub(super) fn inter_reduce_polys(
    basis: Vec<Poly<Rat>>,
    basis_lms: Vec<Monomial>,
    order: MonomialOrder,
    limits: &ShigureLimits,
) -> Result<(Vec<Poly<Rat>>, Vec<Monomial>), AlgebraError> {
    let mut minimal: Vec<(Poly<Rat>, Monomial)> = Vec::new();
    for (i, (candidate, lm_i)) in basis.into_iter().zip(&basis_lms).enumerate() {
        if candidate.is_zero() {
            continue;
        }
        let redundant = basis_lms
            .iter()
            .enumerate()
            .any(|(j, lm_j)| i != j && lm_j.divides(lm_i) && (lm_j != lm_i || j < i));
        if !redundant {
            minimal.push((make_monic_poly(candidate, order, limits)?, lm_i.clone()));
        }
    }

    let (mut polys, mut lms): (Vec<_>, Vec<_>) = minimal.into_iter().unzip();
    let len = polys.len();
    for i in 0..len {
        let reduced = reduce_poly_only_skip(&polys[i], &polys, &lms, Some(i), order, limits)?;
        let next = make_monic_poly(reduced, order, limits)?;
        if let Some((lm, _)) = next.leading_term(order) {
            lms[i] = lm.clone();
        }
        polys[i] = next;
    }

    let mut pairs: Vec<(Poly<Rat>, Monomial)> = polys
        .into_iter()
        .zip(lms)
        .filter(|(p, _)| !p.is_zero())
        .collect();
    pairs.sort_by(|a, b| a.1.cmp_order(&b.1, order));
    Ok(pairs.into_iter().unzip())
}

pub(super) fn inter_reduce_tracked(
    basis: Vec<TrackedPoly>,
    basis_lms: Vec<Monomial>,
    order: MonomialOrder,
    limits: &ShigureLimits,
) -> Result<Vec<TrackedPoly>, AlgebraError> {
    let mut minimal: Vec<(TrackedPoly, Monomial)> = Vec::new();
    for (i, (candidate, lm_i)) in basis.into_iter().zip(&basis_lms).enumerate() {
        if candidate.poly.is_zero() {
            continue;
        }
        let redundant = basis_lms
            .iter()
            .enumerate()
            .any(|(j, lm_j)| i != j && lm_j.divides(lm_i) && (lm_j != lm_i || j < i));
        if !redundant {
            minimal.push((make_monic(candidate, order, limits)?, lm_i.clone()));
        }
    }

    let (mut reduced, mut lms): (Vec<_>, Vec<_>) = minimal.into_iter().unzip();
    let len = reduced.len();
    for i in 0..len {
        let step = reduce_tracked(&reduced[i], &reduced, &lms, Some(i), order, limits)?;
        let next = make_monic(step, order, limits)?;
        if let Some((lm, _)) = next.poly.leading_term(order) {
            lms[i] = lm.clone();
        }
        reduced[i] = next;
    }

    let mut pairs: Vec<(TrackedPoly, Monomial)> = reduced
        .into_iter()
        .zip(lms)
        .filter(|(g, _)| !g.poly.is_zero())
        .collect();
    pairs.sort_by(|a, b| a.1.cmp_order(&b.1, order));
    Ok(pairs.into_iter().map(|(g, _)| g).collect())
}
