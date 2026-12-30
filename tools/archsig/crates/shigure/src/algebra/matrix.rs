//! 密行列（`Vec<Vec<C>>`）上の共通環・体演算ヘルパ（上限・協調中断検査付き）。

use crate::ShigureLimits;
use crate::algebra::artin::RrefResult;
use crate::algebra::poly::AlgebraError;
use crate::algebra::scalar::RingCoeff;
use crate::algebra::syzygy::FieldCoeff;
use crate::limits::ShigureLimitsExt;
use num_bigint::BigInt;

/// 整数ベクトル内積 `a · b` を計算する。
pub fn dot_z(a: &[BigInt], b: &[BigInt]) -> BigInt {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

/// すべて零元の `rows x cols` 密行列を生成する。
pub fn mat_zero<C: RingCoeff>(rows: usize, cols: usize, zero: &C) -> Vec<Vec<C>> {
    vec![vec![zero.zero_like(); cols]; rows]
}

/// サイズ `n x n` の単位行列を生成する。
pub fn mat_id<C: RingCoeff>(n: usize, zero: &C) -> Vec<Vec<C>> {
    let mut m = mat_zero(n, n, zero);
    for (i, row) in m.iter_mut().enumerate() {
        row[i] = zero.one_like();
    }
    m
}

/// 行列の全成分が零元か判定する。
pub fn mat_is_zero<C: RingCoeff>(m: &[Vec<C>]) -> bool {
    m.iter().all(|r| r.iter().all(C::coeff_is_zero))
}

/// `rows x cols` 行列を転置する。
pub fn mat_transpose<C: RingCoeff>(
    m: &[Vec<C>],
    rows: usize,
    cols: usize,
    zero: &C,
) -> Vec<Vec<C>> {
    let mut out = mat_zero(cols, rows, zero);
    for (r, row) in m.iter().enumerate() {
        for (c, v) in row.iter().enumerate() {
            out[c][r] = v.clone();
        }
    }
    out
}

/// 行列ベクトル積 `mat * x` を計算する（ビット長検査なしの軽量版）。
pub fn mat_vec<C: RingCoeff>(mat: &[Vec<C>], x: &[C], zero: &C) -> Vec<C> {
    mat.iter()
        .map(|row| {
            let mut acc = zero.zero_like();
            for (a, v) in row.iter().zip(x) {
                if !a.coeff_is_zero() && !v.coeff_is_zero() {
                    acc = acc.add_ref(&a.mul_ref(v));
                }
            }
            acc
        })
        .collect()
}

/// 行列ベクトル積 `mat * x` を計算し、各更新成分の係数ビット長上限と協調中断を検査する。
pub fn mat_vec_bounded<C: RingCoeff>(
    mat: &[Vec<C>],
    x: &[C],
    zero: &C,
    limits: &ShigureLimits,
    context: &str,
) -> Result<Vec<C>, AlgebraError> {
    let mut out = Vec::with_capacity(mat.len());
    for (r, row) in mat.iter().enumerate() {
        if r & 7 == 0 {
            crate::control::check_cancelled(context)?;
        }
        let mut acc = zero.zero_like();
        for (a, v) in row.iter().zip(x) {
            if !a.coeff_is_zero() && !v.coeff_is_zero() {
                acc = acc.add_ref(&a.mul_ref(v));
                limits.check_coeff(&acc, context)?;
            }
        }
        out.push(acc);
    }
    Ok(out)
}

/// 行列積 `lhs * rhs` を計算する（ビット長検査なしの軽量版）。
pub fn mat_mul<C: RingCoeff>(
    lhs: &[Vec<C>],
    rhs: &[Vec<C>],
    rhs_cols: usize,
    zero: &C,
) -> Vec<Vec<C>> {
    let m = lhs.len();
    let mut out = vec![vec![zero.zero_like(); rhs_cols]; m];
    for i in 0..m {
        for (k, aik) in lhs[i].iter().enumerate() {
            if aik.coeff_is_zero() {
                continue;
            }
            for j in 0..rhs_cols {
                let bkj = &rhs[k][j];
                if !bkj.coeff_is_zero() {
                    out[i][j] = out[i][j].add_ref(&aik.mul_ref(bkj));
                }
            }
        }
    }
    out
}

/// 行列積 `a * b` を計算し、各更新成分の係数ビット長上限と協調中断を検査する。
pub fn mat_mul_bounded<C: RingCoeff>(
    a: &[Vec<C>],
    b: &[Vec<C>],
    b_cols: usize,
    zero: &C,
    limits: &ShigureLimits,
    context: &str,
) -> Result<Vec<Vec<C>>, AlgebraError> {
    let mut out = vec![vec![zero.zero_like(); b_cols]; a.len()];
    for (r, (out_row, a_row)) in out.iter_mut().zip(a).enumerate() {
        if r & 7 == 0 {
            crate::control::check_cancelled(context)?;
        }
        for (a_val, b_row) in a_row.iter().zip(b) {
            if a_val.coeff_is_zero() {
                continue;
            }
            for (dst, b_val) in out_row.iter_mut().zip(b_row) {
                if b_val.coeff_is_zero() {
                    continue;
                }
                let prod = a_val.mul_ref(b_val);
                *dst = dst.add_ref(&prod);
                limits.check_coeff(dst, context)?;
            }
        }
    }
    Ok(out)
}

/// 行列和 `a + b` を計算し、各更新成分の係数ビット長上限を検査する。
pub fn mat_add_bounded<C: RingCoeff>(
    a: &[Vec<C>],
    b: &[Vec<C>],
    limits: &ShigureLimits,
    context: &str,
) -> Result<Vec<Vec<C>>, AlgebraError> {
    let mut out = a.to_vec();
    for (dst_r, src_r) in out.iter_mut().zip(b) {
        for (dst, src) in dst_r.iter_mut().zip(src_r) {
            *dst = dst.add_ref(src);
            limits.check_coeff(dst, context)?;
        }
    }
    Ok(out)
}

/// 行列のスカラー倍 `scalar * a` を計算し、各更新成分の係数ビット長上限を検査する。
pub fn mat_scale_bounded<C: RingCoeff>(
    scalar: &C,
    a: &[Vec<C>],
    limits: &ShigureLimits,
    context: &str,
) -> Result<Vec<Vec<C>>, AlgebraError> {
    let mut out = a.to_vec();
    for r in &mut out {
        for v in r {
            *v = v.mul_ref(scalar);
            limits.check_coeff(v, context)?;
        }
    }
    Ok(out)
}

/// 行列の表示用文字列表を返す。
pub fn fmt_mat<C: RingCoeff>(m: &[Vec<C>]) -> Vec<Vec<String>> {
    m.iter()
        .map(|row| row.iter().map(ToString::to_string).collect())
        .collect()
}

/// 正方行列 `a`（`n x n`）の逆行列を掃き出し法で計算し、`a * inv == I == inv * a` を独立検算する。
pub fn invert_square_field<C: FieldCoeff>(
    a: &[Vec<C>],
    n: usize,
    zero: &C,
    limits: &ShigureLimits,
    context: &str,
) -> Result<Option<Vec<Vec<C>>>, AlgebraError> {
    if n == 0 {
        return Ok(Some(Vec::new()));
    }
    let mut work = Vec::with_capacity(n);
    for (i, row) in a.iter().enumerate() {
        let mut ext = row.clone();
        ext.extend(vec![zero.zero_like(); n]);
        ext[n + i] = zero.one_like();
        work.push(ext);
    }
    for col in 0..n {
        if col & 7 == 0 {
            crate::control::check_cancelled(context)?;
        }
        let Some(piv) = (col..n).find(|&r| !work[r][col].coeff_is_zero()) else {
            return Ok(None);
        };
        if piv != col {
            work.swap(piv, col);
        }
        let Some(inv_piv) = work[col][col].coeff_inv() else {
            return Ok(None);
        };
        for entry in &mut work[col][col..2 * n] {
            *entry = entry.mul_ref(&inv_piv);
            limits.check_coeff(entry, context)?;
        }
        let piv_row = work[col][col..2 * n].to_vec();
        for (r, row) in work.iter_mut().enumerate() {
            if r == col {
                continue;
            }
            let factor = row[col].clone();
            if factor.coeff_is_zero() {
                continue;
            }
            for (dst, pv) in row[col..2 * n].iter_mut().zip(&piv_row) {
                let sub = factor.mul_ref(pv);
                *dst = dst.sub_ref(&sub);
                limits.check_coeff(dst, context)?;
            }
        }
    }
    let inv: Vec<Vec<C>> = work.into_iter().map(|r| r[n..2 * n].to_vec()).collect();
    let id = mat_id(n, zero);
    if mat_mul_bounded(a, &inv, n, zero, limits, context)? != id
        || mat_mul_bounded(&inv, a, n, zero, limits, context)? != id
    {
        return Ok(None);
    }
    Ok(Some(inv))
}

/// 体上 RREF 結果から右零空間の列基底行列（`num_cols x free_cols`）を構築する。
pub fn nullspace_basis_field<C: FieldCoeff>(
    rref: &RrefResult<C>,
    num_cols: usize,
    zero: &C,
    limits: &ShigureLimits,
    context: &str,
) -> Result<Vec<Vec<C>>, AlgebraError> {
    let mut free_cols = Vec::new();
    for c in 0..num_cols {
        if !rref.pivot_cols.contains(&c) {
            free_cols.push(c);
        }
    }
    let mut basis = mat_zero(num_cols, free_cols.len(), zero);
    for (k, &fc) in free_cols.iter().enumerate() {
        basis[fc][k] = zero.one_like();
        for (r_idx, &pc) in rref.pivot_cols.iter().enumerate() {
            let neg = rref.matrix[r_idx][fc].neg_ref();
            limits.check_coeff(&neg, context)?;
            basis[pc][k] = neg;
        }
    }
    Ok(basis)
}
