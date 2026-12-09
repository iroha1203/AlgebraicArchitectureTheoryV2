//! Smith 標準形（$\mathbb{Z}$ / $\mathbb{Q}$）の逆行列追跡補助と行ストリーミング検算。

use crate::algebra::poly::AlgebraError;
use crate::algebra::scalar::{Rat, RingCoeff};
use crate::limits::{ShigureLimits, ShigureLimitsExt};
use num_bigint::BigInt;
use num_traits::Zero;

pub(crate) fn split_pair_mut<T>(mat: &mut [Vec<T>], a: usize, b: usize) -> (&mut [T], &mut [T]) {
    debug_assert_ne!(a, b);
    if a < b {
        let (left, right) = mat.split_at_mut(b);
        (&mut left[a], &mut right[0])
    } else {
        let (left, right) = mat.split_at_mut(a);
        (&mut right[0], &mut left[b])
    }
}

pub(crate) fn swap_cols<T>(mat: &mut [Vec<T>], c1: usize, c2: usize) {
    if c1 == c2 {
        return;
    }
    for row in mat {
        row.swap(c1, c2);
    }
}

pub(crate) fn negate_col_opt(
    mat_res: &mut Result<Vec<Vec<BigInt>>, AlgebraError>,
    col: usize,
    limits: &ShigureLimits,
) {
    let Ok(mat) = mat_res.as_mut() else {
        return;
    };
    for row in mat.iter_mut() {
        if !row[col].is_zero() {
            row[col] = -std::mem::take(&mut row[col]);
            if let Err(err) = limits.check_bigint_bits(&row[col], "snf_z_u_inv_neg") {
                *mat_res = Err(err);
                return;
            }
        }
    }
}

pub(crate) fn col_add_mul_opt(
    mat_res: &mut Result<Vec<Vec<BigInt>>, AlgebraError>,
    target: usize,
    src: usize,
    factor: &BigInt,
    limits: &ShigureLimits,
) {
    if factor.is_zero() {
        return;
    }
    let Ok(mat) = mat_res.as_mut() else {
        return;
    };
    for row in mat.iter_mut() {
        if !row[src].is_zero() {
            let add = factor * &row[src];
            row[target] += add;
            if let Err(err) = limits.check_bigint_bits(&row[target], "snf_z_u_inv_add_mul") {
                *mat_res = Err(err);
                return;
            }
        }
    }
}

pub(crate) fn col_sub_opt(
    mat_res: &mut Result<Vec<Vec<BigInt>>, AlgebraError>,
    target: usize,
    src: usize,
    limits: &ShigureLimits,
) {
    let Ok(mat) = mat_res.as_mut() else {
        return;
    };
    for row in mat.iter_mut() {
        if !row[src].is_zero() {
            let s = row[src].clone();
            row[target] -= s;
            if let Err(err) = limits.check_bigint_bits(&row[target], "snf_z_u_inv_sub") {
                *mat_res = Err(err);
                return;
            }
        }
    }
}

pub(crate) fn row_add_mul_opt(
    mat_res: &mut Result<Vec<Vec<BigInt>>, AlgebraError>,
    target: usize,
    src: usize,
    factor: &BigInt,
    limits: &ShigureLimits,
) {
    if factor.is_zero() {
        return;
    }
    let Ok(mat) = mat_res.as_mut() else {
        return;
    };
    let (dst_row, src_row) = split_pair_mut(mat, target, src);
    for (dst, s) in dst_row.iter_mut().zip(src_row.iter()) {
        if !s.is_zero() {
            *dst += factor * s;
            if let Err(err) = limits.check_bigint_bits(dst, "snf_z_v_inv_add_mul") {
                *mat_res = Err(err);
                return;
            }
        }
    }
}

pub(crate) fn col_scale_q_opt(
    mat_res: &mut Result<Vec<Vec<Rat>>, AlgebraError>,
    col: usize,
    factor: &Rat,
    limits: &ShigureLimits,
) {
    let Ok(mat) = mat_res.as_mut() else {
        return;
    };
    for row in mat.iter_mut() {
        if !row[col].coeff_is_zero() {
            row[col] = row[col].mul_ref(factor);
            if let Err(err) = limits.check_rat_bits(&row[col], "snf_q_u_inv_scale") {
                *mat_res = Err(err);
                return;
            }
        }
    }
}

pub(crate) fn col_add_mul_q_opt(
    mat_res: &mut Result<Vec<Vec<Rat>>, AlgebraError>,
    target: usize,
    src: usize,
    factor: &Rat,
    limits: &ShigureLimits,
) {
    if factor.coeff_is_zero() {
        return;
    }
    let Ok(mat) = mat_res.as_mut() else {
        return;
    };
    for row in mat.iter_mut() {
        if !row[src].coeff_is_zero() {
            let add = factor.mul_ref(&row[src]);
            row[target] = row[target].add_ref(&add);
            if let Err(err) = limits.check_rat_bits(&row[target], "snf_q_u_inv_add_mul") {
                *mat_res = Err(err);
                return;
            }
        }
    }
}

pub(crate) fn row_add_mul_q_opt(
    mat_res: &mut Result<Vec<Vec<Rat>>, AlgebraError>,
    target: usize,
    src: usize,
    factor: &Rat,
    limits: &ShigureLimits,
) {
    if factor.coeff_is_zero() {
        return;
    }
    let Ok(mat) = mat_res.as_mut() else {
        return;
    };
    let (dst_row, src_row) = split_pair_mut(mat, target, src);
    for (dst, s) in dst_row.iter_mut().zip(src_row.iter()) {
        if !s.coeff_is_zero() {
            let add = factor.mul_ref(s);
            *dst = dst.add_ref(&add);
            if let Err(err) = limits.check_rat_bits(dst, "snf_q_v_inv_add_mul") {
                *mat_res = Err(err);
                return;
            }
        }
    }
}

pub(crate) fn is_identity_product_z(a: &[Vec<BigInt>], b: &[Vec<BigInt>]) -> bool {
    let n = a.len();
    if b.len() != n {
        return false;
    }
    let mut row_acc = vec![BigInt::zero(); n];
    for (i, a_row) in a.iter().enumerate() {
        for v in &mut row_acc {
            v.set_zero();
        }
        for (aik, b_row) in a_row.iter().zip(b.iter()) {
            if aik.is_zero() {
                continue;
            }
            for (dst, bkj) in row_acc.iter_mut().zip(b_row.iter()) {
                if !bkj.is_zero() {
                    *dst += aik * bkj;
                }
            }
        }
        for (j, val) in row_acc.iter().enumerate() {
            if i == j {
                if !val.coeff_is_one() {
                    return false;
                }
            } else if !val.is_zero() {
                return false;
            }
        }
    }
    true
}

pub(crate) fn is_identity_product<C: RingCoeff>(a: &[Vec<C>], b: &[Vec<C>]) -> bool {
    let n = a.len();
    if b.len() != n {
        return false;
    }
    if n == 0 {
        return true;
    }
    let zero = a[0][0].zero_like();
    let mut row_acc = vec![zero.clone(); n];
    for (i, a_row) in a.iter().enumerate() {
        for v in &mut row_acc {
            *v = zero.clone();
        }
        for (aik, b_row) in a_row.iter().zip(b.iter()) {
            if aik.coeff_is_zero() {
                continue;
            }
            for (dst, bkj) in row_acc.iter_mut().zip(b_row.iter()) {
                if !bkj.coeff_is_zero() {
                    let prod = aik.mul_ref(bkj);
                    *dst = dst.add_ref(&prod);
                }
            }
        }
        for (j, val) in row_acc.iter().enumerate() {
            if i == j {
                if !val.coeff_is_one() {
                    return false;
                }
            } else if !val.coeff_is_zero() {
                return false;
            }
        }
    }
    true
}

pub(crate) fn verify_umv_z(
    u: &[Vec<BigInt>],
    m: &[Vec<BigInt>],
    v: &[Vec<BigInt>],
    diagonals: &[BigInt],
    num_cols: usize,
    limits: &ShigureLimits,
) -> Result<bool, AlgebraError> {
    let mut um_row = vec![BigInt::zero(); num_cols];
    let mut umv_row = vec![BigInt::zero(); num_cols];
    let mut ok = true;
    for (i, u_row) in u.iter().enumerate() {
        if i & 15 == 0 {
            crate::control::check_cancelled("snf_z_umv")?;
        }
        for val in &mut um_row {
            val.set_zero();
        }
        for (uir, m_row) in u_row.iter().zip(m.iter()) {
            if uir.is_zero() {
                continue;
            }
            for (dst, mrc) in um_row.iter_mut().zip(m_row.iter()) {
                if !mrc.is_zero() {
                    *dst += uir * mrc;
                }
            }
        }
        for val in &mut umv_row {
            val.set_zero();
        }
        for (c, v_row) in um_row.iter().zip(v.iter()) {
            if c.is_zero() {
                continue;
            }
            for (dst, vcj) in umv_row.iter_mut().zip(v_row.iter()) {
                if !vcj.is_zero() {
                    *dst += c * vcj;
                }
            }
        }
        for (j, val) in umv_row.iter().enumerate() {
            limits.check_bigint_bits(val, "snf_z_umv")?;
            if i == j {
                let expected = diagonals.get(i);
                let matches = match expected {
                    Some(d) => val == d,
                    None => val.is_zero(),
                };
                if !matches {
                    ok = false;
                }
            } else if !val.is_zero() {
                ok = false;
            }
        }
    }
    Ok(ok)
}

pub(crate) fn verify_umv_q(
    u: &[Vec<Rat>],
    m: &[Vec<Rat>],
    v: &[Vec<Rat>],
    rank: usize,
    num_cols: usize,
    limits: &ShigureLimits,
) -> Result<bool, AlgebraError> {
    let mut um_row = vec![Rat::zero(); num_cols];
    let mut umv_row = vec![Rat::zero(); num_cols];
    let mut ok = true;
    for (i, u_row) in u.iter().enumerate() {
        if i & 15 == 0 {
            crate::control::check_cancelled("snf_q_umv")?;
        }
        for val in &mut um_row {
            *val = Rat::zero();
        }
        for (uir, m_row) in u_row.iter().zip(m.iter()) {
            if uir.coeff_is_zero() {
                continue;
            }
            for (dst, mrc) in um_row.iter_mut().zip(m_row.iter()) {
                if !mrc.coeff_is_zero() {
                    *dst = dst.add_ref(&uir.mul_ref(mrc));
                }
            }
        }
        for val in &mut umv_row {
            *val = Rat::zero();
        }
        for (c, v_row) in um_row.iter().zip(v.iter()) {
            if c.coeff_is_zero() {
                continue;
            }
            for (dst, vcj) in umv_row.iter_mut().zip(v_row.iter()) {
                if !vcj.coeff_is_zero() {
                    *dst = dst.add_ref(&c.mul_ref(vcj));
                }
            }
        }
        for (j, val) in umv_row.iter().enumerate() {
            limits.check_rat_bits(val, "snf_q_umv")?;
            if i == j && i < rank {
                if !val.coeff_is_one() {
                    ok = false;
                }
            } else if !val.coeff_is_zero() {
                ok = false;
            }
        }
    }
    Ok(ok)
}
