//! `Q[t]`・`Q[t][z]` 多項式演算・書式化ヘルパ（`spectral_monodromy` から分離）。

use super::spectral_monodromy::PolyT;
use crate::algebra::poly::AlgebraError;
use crate::algebra::scalar::{Rat, RingCoeff};
use crate::control::check_cancelled;
use crate::limits::{ShigureLimits, ShigureLimitsExt};

pub(super) fn t_trim(p: &mut PolyT) {
    while p.last().is_some_and(Rat::is_zero) {
        p.pop();
    }
}

pub(super) fn t_neg(p: &PolyT) -> PolyT {
    p.iter().map(Rat::neg_ref).collect()
}

pub(super) fn t_scale(p: &PolyT, s: &Rat, limits: &ShigureLimits) -> Result<PolyT, AlgebraError> {
    if s.is_zero() || p.is_empty() {
        return Ok(Vec::new());
    }
    let mut out = Vec::with_capacity(p.len());
    for c in p {
        let v = c.mul_ref(s);
        limits.check_rat_bits(&v, "poly_t scale")?;
        out.push(v);
    }
    t_trim(&mut out);
    Ok(out)
}

pub(super) fn t_add(a: &PolyT, b: &PolyT, limits: &ShigureLimits) -> Result<PolyT, AlgebraError> {
    let n = a.len().max(b.len());
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let va = a.get(i).cloned().unwrap_or_else(Rat::zero);
        let vb = b.get(i).cloned().unwrap_or_else(Rat::zero);
        let s = va.add_ref(&vb);
        limits.check_rat_bits(&s, "poly_t add")?;
        out.push(s);
    }
    t_trim(&mut out);
    Ok(out)
}

pub(super) fn t_sub(a: &PolyT, b: &PolyT, limits: &ShigureLimits) -> Result<PolyT, AlgebraError> {
    t_add(a, &t_neg(b), limits)
}

pub(super) fn t_mul(a: &PolyT, b: &PolyT, limits: &ShigureLimits) -> Result<PolyT, AlgebraError> {
    if a.is_empty() || b.is_empty() {
        return Ok(Vec::new());
    }
    let mut out = vec![Rat::zero(); a.len() + b.len() - 1];
    for (i, ca) in a.iter().enumerate() {
        if ca.is_zero() {
            continue;
        }
        for (j, cb) in b.iter().enumerate() {
            if cb.is_zero() {
                continue;
            }
            let p = ca.mul_ref(cb);
            out[i + j] = out[i + j].add_ref(&p);
            limits.check_rat_bits(&out[i + j], "poly_t mul")?;
        }
    }
    t_trim(&mut out);
    Ok(out)
}

pub(super) fn t_div_rem(
    a: &PolyT,
    b: &PolyT,
    limits: &ShigureLimits,
) -> Result<(PolyT, PolyT), AlgebraError> {
    if b.is_empty() {
        return Err(AlgebraError::OutOfScope {
            detail: "polynomial division by zero".to_owned(),
        });
    }
    let mut rem = a.clone();
    t_trim(&mut rem);
    let db = b.len() - 1;
    let lc_b_inv = b[db].inv().ok_or_else(|| AlgebraError::OutOfScope {
        detail: "leading coefficient of divisor polynomial is zero".to_owned(),
    })?;
    if rem.len() < b.len() {
        return Ok((Vec::new(), rem));
    }
    let mut quo = vec![Rat::zero(); rem.len() - b.len() + 1];
    while rem.len() >= b.len() {
        let shift = rem.len() - b.len();
        let factor = rem[rem.len() - 1].mul_ref(&lc_b_inv);
        limits.check_rat_bits(&factor, "poly_t div")?;
        quo[shift] = factor.clone();
        for (j, bj) in b.iter().enumerate() {
            let sub = factor.mul_ref(bj);
            rem[shift + j] = rem[shift + j].sub_ref(&sub);
            limits.check_rat_bits(&rem[shift + j], "poly_t rem")?;
        }
        t_trim(&mut rem);
    }
    t_trim(&mut quo);
    Ok((quo, rem))
}

pub(super) fn t_gcd(a: &PolyT, b: &PolyT, limits: &ShigureLimits) -> Result<PolyT, AlgebraError> {
    let mut x = a.clone();
    let mut y = b.clone();
    t_trim(&mut x);
    t_trim(&mut y);
    while !y.is_empty() {
        let (_, r) = t_div_rem(&x, &y, limits)?;
        x = y;
        y = r;
    }
    if let Some(lc) = x.last().cloned()
        && let Some(inv) = lc.inv()
    {
        return t_scale(&x, &inv, limits);
    }
    Ok(x)
}

fn t_deriv(p: &PolyT, limits: &ShigureLimits) -> Result<PolyT, AlgebraError> {
    if p.len() <= 1 {
        return Ok(Vec::new());
    }
    let mut out = Vec::with_capacity(p.len() - 1);
    for (i, c) in p.iter().enumerate().skip(1) {
        let v = c.mul_ref(&Rat::from_int(i as i64));
        limits.check_rat_bits(&v, "poly_t deriv")?;
        out.push(v);
    }
    t_trim(&mut out);
    Ok(out)
}

pub(super) fn t_sqfree_monic(p: &PolyT, limits: &ShigureLimits) -> Result<PolyT, AlgebraError> {
    if p.len() <= 1 {
        return Ok(p.clone());
    }
    let dp = t_deriv(p, limits)?;
    if dp.is_empty() {
        return Ok(p.clone());
    }
    let g = t_gcd(p, &dp, limits)?;
    if g.len() <= 1 {
        let lc_inv = p.last().and_then(Rat::inv).unwrap_or_else(Rat::one);
        return t_scale(p, &lc_inv, limits);
    }
    let (q, _) = t_div_rem(p, &g, limits)?;
    let lc_inv = q.last().and_then(Rat::inv).unwrap_or_else(Rat::one);
    t_scale(&q, &lc_inv, limits)
}

pub(super) fn t_eval(p: &[Rat], x: &Rat) -> Rat {
    let mut acc = Rat::zero();
    for c in p.iter().rev() {
        acc = acc.mul_ref(x).add_ref(c);
    }
    acc
}

fn rat_sqrt_exact(r: &Rat) -> Option<Rat> {
    if r.is_negative() {
        return None;
    }
    if r.is_zero() {
        return Some(Rat::zero());
    }
    let sn = r.num().sqrt();
    let sd = r.den().sqrt();
    if &(&sn * &sn) == r.num() && &(&sd * &sd) == r.den() {
        Rat::new(sn, sd)
    } else {
        None
    }
}

pub(super) fn t_sqrt_exact(
    p: &PolyT,
    limits: &ShigureLimits,
) -> Result<Option<PolyT>, AlgebraError> {
    if p.is_empty() {
        return Ok(Some(Vec::new()));
    }
    let deg = p.len() - 1;
    if !deg.is_multiple_of(2) {
        return Ok(None);
    }
    let m = deg / 2;
    let Some(sm) = rat_sqrt_exact(&p[deg]) else {
        return Ok(None);
    };
    let mut s = vec![Rat::zero(); m + 1];
    s[m] = sm.clone();
    let two_sm_inv =
        sm.mul_ref(&Rat::from_int(2))
            .inv()
            .ok_or_else(|| AlgebraError::OutOfScope {
                detail: "exact polynomial sqrt leading coefficient is zero".to_owned(),
            })?;
    for k in (0..m).rev() {
        let idx = m + k;
        let mut cross = Rat::zero();
        for j in (k + 1)..m {
            let other = idx - j;
            if other < m && other > k {
                cross = cross.add_ref(&s[j].mul_ref(&s[other]));
            }
        }
        let target = p
            .get(idx)
            .cloned()
            .unwrap_or_else(Rat::zero)
            .sub_ref(&cross);
        s[k] = target.mul_ref(&two_sm_inv);
        limits.check_rat_bits(&s[k], "poly_t sqrt")?;
    }
    let check = t_mul(&s, &s, limits)?;
    if check == *p {
        t_trim(&mut s);
        Ok(Some(s))
    } else {
        Ok(None)
    }
}

pub(super) fn z_trim(p: &mut Vec<PolyT>) {
    while p.last().is_some_and(Vec::is_empty) {
        p.pop();
    }
}

pub(super) fn z_deriv(p: &[PolyT], limits: &ShigureLimits) -> Result<Vec<PolyT>, AlgebraError> {
    if p.len() <= 1 {
        return Ok(Vec::new());
    }
    let mut out = Vec::with_capacity(p.len() - 1);
    for (i, c) in p.iter().enumerate().skip(1) {
        out.push(t_scale(c, &Rat::from_int(i as i64), limits)?);
    }
    z_trim(&mut out);
    Ok(out)
}

fn z_primitive(p: &[PolyT], limits: &ShigureLimits) -> Result<Vec<PolyT>, AlgebraError> {
    let mut trimmed = p.to_vec();
    z_trim(&mut trimmed);
    if trimmed.is_empty() {
        return Ok(Vec::new());
    }
    let mut g = Vec::new();
    for c in &trimmed {
        if !c.is_empty() {
            g = if g.is_empty() {
                t_gcd(c, c, limits)?
            } else {
                t_gcd(&g, c, limits)?
            };
        }
    }
    if g.len() <= 1 {
        return Ok(trimmed);
    }
    let mut out = Vec::with_capacity(trimmed.len());
    for c in &trimmed {
        if c.is_empty() {
            out.push(Vec::new());
        } else {
            let (q, rem) = t_div_rem(c, &g, limits)?;
            if !rem.is_empty() {
                return Ok(trimmed);
            }
            out.push(q);
        }
    }
    z_trim(&mut out);
    Ok(out)
}

fn z_pseudo_rem(
    a: &[PolyT],
    b: &[PolyT],
    limits: &ShigureLimits,
) -> Result<Vec<PolyT>, AlgebraError> {
    if b.is_empty() {
        return Err(AlgebraError::OutOfScope {
            detail: "pseudo-remainder divisor polynomial is zero".to_owned(),
        });
    }
    let mut rem = a.to_vec();
    z_trim(&mut rem);
    let lc_b = &b[b.len() - 1];
    while rem.len() >= b.len() {
        check_cancelled("poly_z_pseudo_rem")?;
        let shift = rem.len() - b.len();
        let lc_r = rem[rem.len() - 1].clone();
        for c in &mut rem {
            *c = t_mul(c, lc_b, limits)?;
        }
        for (j, bj) in b.iter().enumerate() {
            let sub = t_mul(&lc_r, bj, limits)?;
            rem[shift + j] = t_sub(&rem[shift + j], &sub, limits)?;
        }
        z_trim(&mut rem);
        rem = z_primitive(&rem, limits)?;
    }
    Ok(rem)
}

pub(super) fn z_gcd_monic(
    a: &[PolyT],
    b: &[PolyT],
    limits: &ShigureLimits,
) -> Result<Vec<PolyT>, AlgebraError> {
    let mut x = z_primitive(a, limits)?;
    let mut y = z_primitive(b, limits)?;
    while !y.is_empty() {
        let r = z_pseudo_rem(&x, &y, limits)?;
        x = y;
        y = r;
    }
    if x.is_empty() {
        return Ok(Vec::new());
    }
    let lc = &x[x.len() - 1];
    if lc.len() == 1
        && let Some(inv) = lc[0].inv()
    {
        for c in &mut x {
            *c = t_scale(c, &inv, limits)?;
        }
    }
    Ok(x)
}

pub(super) fn z_monic_div_exact(
    a: &[PolyT],
    b: &[PolyT],
    limits: &ShigureLimits,
) -> Result<Vec<PolyT>, AlgebraError> {
    if b.is_empty() || b[b.len() - 1] != vec![Rat::one()] {
        return Err(AlgebraError::OutOfScope {
            detail: "divisor polynomial in Q[t][z] is not monic in z".to_owned(),
        });
    }
    let mut rem = a.to_vec();
    z_trim(&mut rem);
    if rem.len() < b.len() {
        return Err(AlgebraError::OutOfScope {
            detail: "exact monic division remainder degree mismatch".to_owned(),
        });
    }
    let mut quo = vec![Vec::new(); rem.len() - b.len() + 1];
    while rem.len() >= b.len() {
        let shift = rem.len() - b.len();
        let factor = rem[rem.len() - 1].clone();
        quo[shift] = factor.clone();
        for (j, bj) in b.iter().enumerate() {
            let sub = t_mul(&factor, bj, limits)?;
            rem[shift + j] = t_sub(&rem[shift + j], &sub, limits)?;
        }
        z_trim(&mut rem);
    }
    if !rem.is_empty() {
        return Err(AlgebraError::OutOfScope {
            detail: "inexact polynomial division in Q[t][z]".to_owned(),
        });
    }
    z_trim(&mut quo);
    Ok(quo)
}

pub(super) fn z_eval_section(
    p: &[PolyT],
    a_t: &PolyT,
    limits: &ShigureLimits,
) -> Result<PolyT, AlgebraError> {
    let mut acc = Vec::new();
    for coeff in p.iter().rev() {
        let prod = t_mul(&acc, a_t, limits)?;
        acc = t_add(&prod, coeff, limits)?;
    }
    t_trim(&mut acc);
    Ok(acc)
}

pub(super) fn format_poly_1d(p: &[Rat], var: &str) -> String {
    let mut terms = Vec::new();
    for (deg, c) in p.iter().enumerate().rev() {
        if c.is_zero() {
            continue;
        }
        let term = match deg {
            0 => format!("{c}"),
            1 if c.is_one() => var.to_owned(),
            1 if c.is_neg_one() => format!("-{var}"),
            1 => format!("{c}*{var}"),
            _ if c.is_one() => format!("{var}^{deg}"),
            _ if c.is_neg_one() => format!("-{var}^{deg}"),
            _ => format!("{c}*{var}^{deg}"),
        };
        terms.push(term);
    }
    if terms.is_empty() {
        "0".to_owned()
    } else {
        terms.join(" + ").replace("+ -", "- ")
    }
}

pub(super) fn format_poly_2d(p: &[PolyT], zvar: &str, tvar: &str) -> String {
    let mut terms = Vec::new();
    for (deg, ct) in p.iter().enumerate().rev() {
        if ct.is_empty() {
            continue;
        }
        let cs = format_poly_1d(ct, tvar);
        let term = match deg {
            0 => cs,
            1 if ct == &[Rat::one()] => zvar.to_owned(),
            1 => format!("({cs})*{zvar}"),
            _ if ct == &[Rat::one()] => format!("{zvar}^{deg}"),
            _ => format!("({cs})*{zvar}^{deg}"),
        };
        terms.push(term);
    }
    if terms.is_empty() {
        "0".to_owned()
    } else {
        terms.join(" + ")
    }
}
