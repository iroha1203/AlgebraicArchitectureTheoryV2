//! 作用素と右辺を分離した Smith 標準形（$\mathbb{Z}$ / $\mathbb{Q}$）の分解保持と再評価検算
//! （AAT 第19章 補題 19.6・定理 19.7）。

use crate::algebra::artin::solve_affine_field;
use crate::algebra::cochain::mat_vec;
use crate::algebra::linear::smith_normal_form_z_with_inverses_and_limits;
use crate::algebra::poly::AlgebraError;
use crate::algebra::scalar::{Rat, RingCoeff};
use crate::algebra::syzygy::FieldCoeff;
use crate::limits::ShigureLimits;
use crate::limits::ShigureLimitsExt;
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};

/// $\mathbb{Z}$ 上の再利用可能な Smith 標準形 $U M V = D = \operatorname{diag}(d_1, \dots, d_r, 0, \dots, 0)$。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SnfFactorizationZ {
    pub rows: usize,
    pub cols: usize,
    pub u: Vec<Vec<BigInt>>,
    pub v: Vec<Vec<BigInt>>,
    pub diagonals: Vec<BigInt>,
    pub rank: usize,
    pub kernel_basis: Vec<Vec<BigInt>>,
    pub cokernel_torsion: Vec<BigInt>,
    pub cokernel_free_rank: usize,
    pub umv_verified: bool,
    pub unimodular_verified: bool,
    pub divisibility_verified: bool,
}

/// $\mathbb{Z}$ 上で新しい右辺 $b$ を SNF へ通した復元結果。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SnfRhsSolutionZ {
    pub solvable: bool,
    pub transformed_rhs: Vec<BigInt>,
    pub particular: Option<Vec<BigInt>>,
    pub kernel_basis: Vec<Vec<BigInt>>,
    pub failing_row_index: Option<usize>,
    pub divisor: Option<BigInt>,
    pub rhs_value: Option<BigInt>,
    pub reeval_verified: bool,
}

impl SnfFactorizationZ {
    /// 整数行列 `matrix` ($m \times n$) の SNF を計算し、$UMV = D$・$|\det U| = |\det V| = 1$・整除鎖を検算する。
    pub fn compute(matrix: &[Vec<BigInt>], num_cols: usize) -> Result<Self, AlgebraError> {
        let limits = crate::limits::active_limits();
        Self::compute_with_limits(matrix, num_cols, &limits)
    }

    pub fn compute_with_limits(
        matrix: &[Vec<BigInt>],
        num_cols: usize,
        limits: &ShigureLimits,
    ) -> Result<Self, AlgebraError> {
        let rows = matrix.len();
        let with_inv = smith_normal_form_z_with_inverses_and_limits(matrix, num_cols, limits)?;
        let snf = with_inv.snf;
        let rank = snf.rank;

        let umv_verified = verify_umv_z(&snf.u, matrix, &snf.v, &snf.diagonals, num_cols, limits)?;
        let unimodular_verified = match (&with_inv.u_inv, &with_inv.v_inv) {
            (Ok(ui), Ok(vi)) => {
                is_identity_product_z(&snf.u, ui) && is_identity_product_z(vi, &snf.v)
            }
            (Err(err @ AlgebraError::Cancelled { .. }), _)
            | (_, Err(err @ AlgebraError::Cancelled { .. })) => {
                return Err(err.clone());
            }
            _ => {
                let det_u = determinant_z(&snf.u, limits)?;
                let det_v = determinant_z(&snf.v, limits)?;
                det_u.abs().is_one() && det_v.abs().is_one()
            }
        };

        let divisibility_verified = snf.diagonals.iter().all(|d| d > &BigInt::zero())
            && snf.diagonals.windows(2).all(|w| (&w[1] % &w[0]).is_zero());

        let mut kernel_basis = Vec::new();
        for free_col in rank..num_cols {
            let col_vec: Vec<BigInt> = snf.v.iter().map(|r| r[free_col].clone()).collect();
            kernel_basis.push(col_vec);
        }

        let cokernel_torsion: Vec<BigInt> = snf
            .diagonals
            .iter()
            .filter(|d| *d > &BigInt::one())
            .cloned()
            .collect();
        let cokernel_free_rank = rows - rank;

        Ok(Self {
            rows,
            cols: num_cols,
            u: snf.u,
            v: snf.v,
            diagonals: snf.diagonals,
            rank,
            kernel_basis,
            cokernel_torsion,
            cokernel_free_rank,
            umv_verified,
            unimodular_verified,
            divisibility_verified,
        })
    }

    /// 既存分解を再利用して右辺 `rhs` に対する全解 $Mp = b$ を復元し、元行列で再評価検算する。
    pub fn solve_rhs(
        &self,
        original_m: &[Vec<BigInt>],
        rhs: &[BigInt],
    ) -> Result<SnfRhsSolutionZ, AlgebraError> {
        if original_m.len() != self.rows || rhs.len() != self.rows {
            return Err(AlgebraError::ArityMismatch {
                expected: self.rows,
                actual: rhs.len(),
            });
        }
        for row in original_m {
            if row.len() != self.cols {
                return Err(AlgebraError::ArityMismatch {
                    expected: self.cols,
                    actual: row.len(),
                });
            }
        }
        let limits = crate::limits::active_limits();
        let u_rhs = mat_vec(&self.u, rhs, &BigInt::zero());
        for val in &u_rhs {
            limits.check_bigint_bits(val, "snf_z solve_rhs u_rhs")?;
        }

        for (i, diag) in self.diagonals.iter().enumerate() {
            if !(&u_rhs[i] % diag).is_zero() {
                let cert = &self.u[i];
                let lhs_row = left_mul_row_z(cert, original_m, self.cols);
                let rhs_dot = dot_z(cert, rhs);
                let reeval_verified =
                    lhs_row.iter().all(|v| (v % diag).is_zero()) && !(rhs_dot % diag).is_zero();
                return Ok(SnfRhsSolutionZ {
                    solvable: false,
                    transformed_rhs: u_rhs.clone(),
                    particular: None,
                    kernel_basis: self.kernel_basis.clone(),
                    failing_row_index: Some(i),
                    divisor: Some(diag.clone()),
                    rhs_value: Some(u_rhs[i].clone()),
                    reeval_verified,
                });
            }
        }
        for (j, val) in u_rhs.iter().enumerate().skip(self.rank) {
            if !val.is_zero() {
                let cert = &self.u[j];
                let lhs_row = left_mul_row_z(cert, original_m, self.cols);
                let rhs_dot = dot_z(cert, rhs);
                let reeval_verified = lhs_row.iter().all(BigInt::is_zero) && !rhs_dot.is_zero();
                return Ok(SnfRhsSolutionZ {
                    solvable: false,
                    transformed_rhs: u_rhs.clone(),
                    particular: None,
                    kernel_basis: self.kernel_basis.clone(),
                    failing_row_index: Some(j),
                    divisor: None,
                    rhs_value: Some(val.clone()),
                    reeval_verified,
                });
            }
        }

        let mut y0 = vec![BigInt::zero(); self.cols];
        for (i, diag) in self.diagonals.iter().enumerate() {
            y0[i] = &u_rhs[i] / diag;
        }
        let particular = mat_vec(&self.v, &y0, &BigInt::zero());
        for val in &particular {
            limits.check_bigint_bits(val, "snf_z solve_rhs particular")?;
        }

        let mp = mat_vec(original_m, &particular, &BigInt::zero());
        let particular_ok = mp == rhs;
        let kernel_ok = self.kernel_basis.iter().all(|k| {
            mat_vec(original_m, k, &BigInt::zero())
                .iter()
                .all(BigInt::is_zero)
        });

        Ok(SnfRhsSolutionZ {
            solvable: true,
            transformed_rhs: u_rhs,
            particular: Some(particular),
            kernel_basis: self.kernel_basis.clone(),
            failing_row_index: None,
            divisor: None,
            rhs_value: None,
            reeval_verified: particular_ok && kernel_ok,
        })
    }
}

/// $\mathbb{Q}$ 上の再利用可能な標準形 $U M V = \operatorname{diag}(1, \dots, 1, 0, \dots, 0)$。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SnfFactorizationQ {
    pub rows: usize,
    pub cols: usize,
    pub u: Vec<Vec<Rat>>,
    pub v: Vec<Vec<Rat>>,
    pub rank: usize,
    pub kernel_basis: Vec<Vec<Rat>>,
    pub cokernel_rank: usize,
    pub umv_verified: bool,
    pub invertible_verified: bool,
}

/// $\mathbb{Q}$ 上で新しい右辺 $b$ を SNF へ通した復元結果。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SnfRhsSolutionQ {
    pub solvable: bool,
    pub transformed_rhs: Vec<Rat>,
    pub particular: Option<Vec<Rat>>,
    pub kernel_basis: Vec<Vec<Rat>>,
    pub failing_row_index: Option<usize>,
    pub reeval_verified: bool,
}

impl SnfFactorizationQ {
    /// 有理行列 `matrix` ($m \times n$) の分解 $U M V = \operatorname{diag}(1,\dots,1,0,\dots,0)$ を計算・検算する。
    pub fn compute(matrix: &[Vec<Rat>], num_cols: usize) -> Result<Self, AlgebraError> {
        let limits = crate::limits::active_limits();
        Self::compute_with_limits(matrix, num_cols, &limits)
    }

    pub fn compute_with_limits(
        matrix: &[Vec<Rat>],
        num_cols: usize,
        limits: &ShigureLimits,
    ) -> Result<Self, AlgebraError> {
        let rows = matrix.len();
        for row in matrix {
            if row.len() != num_cols {
                return Err(AlgebraError::ArityMismatch {
                    expected: num_cols,
                    actual: row.len(),
                });
            }
            for v in row {
                limits.check_rat_bits(v, "snf_q_input")?;
            }
        }
        let mut d = matrix.to_vec();
        let mut u = identity_q(rows);
        let mut u_inv = Ok(identity_q(rows));
        let mut v = identity_q(num_cols);
        let mut v_inv = Ok(identity_q(num_cols));

        let mut k = 0usize;
        while k < rows && k < num_cols {
            if k & 7 == 0 {
                crate::control::check_cancelled("snf_q")?;
            }
            let mut pivot = None;
            'search: for (r, row) in d.iter().enumerate().take(rows).skip(k) {
                for (c, val) in row.iter().enumerate().take(num_cols).skip(k) {
                    if !val.coeff_is_zero() {
                        pivot = Some((r, c));
                        break 'search;
                    }
                }
            }
            let Some((pr, pc)) = pivot else {
                break;
            };
            if pr != k {
                d.swap(k, pr);
                u.swap(k, pr);
                if let Ok(ui) = u_inv.as_mut() {
                    swap_cols(ui, k, pr);
                }
            }
            if pc != k {
                swap_cols(&mut d, k, pc);
                swap_cols(&mut v, k, pc);
                if let Ok(vi) = v_inv.as_mut() {
                    vi.swap(k, pc);
                }
            }
            let old_piv = d[k][k].clone();
            let scale = old_piv.coeff_inv().expect("nonzero pivot");
            limits.check_rat_bits(&scale, "snf_q_scale")?;
            for val in &mut d[k] {
                if !val.coeff_is_zero() {
                    *val = val.mul_ref(&scale);
                    limits.check_rat_bits(val, "snf_q_row_scale")?;
                }
            }
            for val in &mut u[k] {
                if !val.coeff_is_zero() {
                    *val = val.mul_ref(&scale);
                    limits.check_rat_bits(val, "snf_q_u_scale")?;
                }
            }
            col_scale_q_opt(&mut u_inv, k, &old_piv, limits);
            for r in 0..rows {
                if r == k || d[r][k].coeff_is_zero() {
                    continue;
                }
                let factor = d[r][k].clone();
                let (d_dst, d_src) = split_pair_mut(&mut d, r, k);
                for (dst, pv) in d_dst.iter_mut().zip(d_src.iter()) {
                    if !pv.coeff_is_zero() {
                        *dst = dst.sub_ref(&factor.mul_ref(pv));
                        limits.check_rat_bits(dst, "snf_q_row_elim")?;
                    }
                }
                let (u_dst, u_src) = split_pair_mut(&mut u, r, k);
                for (dst, pv) in u_dst.iter_mut().zip(u_src.iter()) {
                    if !pv.coeff_is_zero() {
                        *dst = dst.sub_ref(&factor.mul_ref(pv));
                        limits.check_rat_bits(dst, "snf_q_u_elim")?;
                    }
                }
                col_add_mul_q_opt(&mut u_inv, k, r, &factor, limits);
            }
            for c in 0..num_cols {
                if c == k || d[k][c].coeff_is_zero() {
                    continue;
                }
                let factor = d[k][c].clone();
                for row in &mut d {
                    if !row[k].coeff_is_zero() {
                        let sub = factor.mul_ref(&row[k]);
                        row[c] = row[c].sub_ref(&sub);
                        limits.check_rat_bits(&row[c], "snf_q_col_elim")?;
                    }
                }
                for row in &mut v {
                    if !row[k].coeff_is_zero() {
                        let sub = factor.mul_ref(&row[k]);
                        row[c] = row[c].sub_ref(&sub);
                        limits.check_rat_bits(&row[c], "snf_q_v_elim")?;
                    }
                }
                row_add_mul_q_opt(&mut v_inv, k, c, &factor, limits);
            }
            k += 1;
        }

        let umv_verified = verify_umv_q(&u, matrix, &v, k, num_cols, limits)?;
        let invertible_verified = if umv_verified && k == rows && k == num_cols {
            true
        } else {
            match (&u_inv, &v_inv) {
                (Ok(ui), Ok(vi)) => is_identity_product(&u, ui) && is_identity_product(vi, &v),
                (Err(err @ AlgebraError::Cancelled { .. }), _)
                | (_, Err(err @ AlgebraError::Cancelled { .. })) => {
                    return Err(err.clone());
                }
                _ => is_invertible_q(&u)? && is_invertible_q(&v)?,
            }
        };

        let mut kernel_basis = Vec::new();
        for free_col in k..num_cols {
            let col_vec: Vec<Rat> = v.iter().map(|r| r[free_col].clone()).collect();
            kernel_basis.push(col_vec);
        }

        Ok(Self {
            rows,
            cols: num_cols,
            u,
            v,
            rank: k,
            kernel_basis,
            cokernel_rank: rows - k,
            umv_verified,
            invertible_verified,
        })
    }

    /// 既存分解を再利用して右辺 `rhs` に対する全解 $Mp = b$ を復元し、元行列で再評価検算する。
    pub fn solve_rhs(
        &self,
        original_m: &[Vec<Rat>],
        rhs: &[Rat],
    ) -> Result<SnfRhsSolutionQ, AlgebraError> {
        if original_m.len() != self.rows || rhs.len() != self.rows {
            return Err(AlgebraError::ArityMismatch {
                expected: self.rows,
                actual: rhs.len(),
            });
        }
        for row in original_m {
            if row.len() != self.cols {
                return Err(AlgebraError::ArityMismatch {
                    expected: self.cols,
                    actual: row.len(),
                });
            }
        }
        let limits = crate::limits::active_limits();
        let u_rhs = mat_vec(&self.u, rhs, &Rat::zero());
        for val in &u_rhs {
            limits.check_rat_bits(val, "snf_q solve_rhs u_rhs")?;
        }
        for (j, val) in u_rhs.iter().enumerate().skip(self.rank) {
            if !val.coeff_is_zero() {
                let cert = &self.u[j];
                let mut lhs_row = vec![Rat::zero(); self.cols];
                for (r_idx, row) in original_m.iter().enumerate() {
                    for (c, v) in row.iter().enumerate() {
                        lhs_row[c] = lhs_row[c].add_ref(&cert[r_idx].mul_ref(v));
                    }
                }
                let mut rhs_dot = Rat::zero();
                for (c, b) in cert.iter().zip(rhs) {
                    rhs_dot = rhs_dot.add_ref(&c.mul_ref(b));
                }
                let reeval_verified =
                    lhs_row.iter().all(RingCoeff::coeff_is_zero) && !rhs_dot.coeff_is_zero();
                return Ok(SnfRhsSolutionQ {
                    solvable: false,
                    transformed_rhs: u_rhs,
                    particular: None,
                    kernel_basis: self.kernel_basis.clone(),
                    failing_row_index: Some(j),
                    reeval_verified,
                });
            }
        }

        let mut y0 = vec![Rat::zero(); self.cols];
        for (i, val) in u_rhs.iter().enumerate().take(self.rank) {
            y0[i] = val.clone();
        }
        let particular = mat_vec(&self.v, &y0, &Rat::zero());
        for val in &particular {
            limits.check_rat_bits(val, "snf_q solve_rhs particular")?;
        }
        let mp = mat_vec(original_m, &particular, &Rat::zero());
        let particular_ok = mp == rhs;
        let kernel_ok = self.kernel_basis.iter().all(|k| {
            mat_vec(original_m, k, &Rat::zero())
                .iter()
                .all(RingCoeff::coeff_is_zero)
        });

        Ok(SnfRhsSolutionQ {
            solvable: true,
            transformed_rhs: u_rhs,
            particular: Some(particular),
            kernel_basis: self.kernel_basis.clone(),
            failing_row_index: None,
            reeval_verified: particular_ok && kernel_ok,
        })
    }
}

fn identity_q(n: usize) -> Vec<Vec<Rat>> {
    (0..n)
        .map(|i| {
            let mut row = vec![Rat::zero(); n];
            row[i] = Rat::one();
            row
        })
        .collect()
}

fn is_invertible_q(mat: &[Vec<Rat>]) -> Result<bool, AlgebraError> {
    let n = mat.len();
    if n == 0 {
        return Ok(true);
    }
    let rhs = vec![Rat::zero(); n];
    match solve_affine_field(mat, &rhs, n, &Rat::zero())? {
        crate::algebra::artin::AffineSolutionField::Consistent { kernel_basis, .. } => {
            Ok(kernel_basis.is_empty())
        }
        crate::algebra::artin::AffineSolutionField::Inconsistent { .. } => Ok(false),
    }
}

/// Bareiss 厳密整数行列式（正方行列のみ）。
fn determinant_z(mat: &[Vec<BigInt>], limits: &ShigureLimits) -> Result<BigInt, AlgebraError> {
    let n = mat.len();
    if n == 0 {
        return Ok(BigInt::one());
    }
    let mut a = mat.to_vec();
    let mut sign = BigInt::one();
    let mut prev = BigInt::one();
    for k in 0..(n - 1) {
        crate::control::check_cancelled("snf_z_determinant")?;
        if a[k][k].is_zero() {
            let Some(swap_row) = ((k + 1)..n).find(|&r| !a[r][k].is_zero()) else {
                return Ok(BigInt::zero());
            };
            a.swap(k, swap_row);
            sign = -sign;
        }
        for i in (k + 1)..n {
            if i & 31 == 0 {
                crate::control::check_cancelled("snf_z_determinant")?;
            }
            for j in (k + 1)..n {
                let num = &a[i][j] * &a[k][k] - &a[i][k] * &a[k][j];
                limits.check_bigint_bits(&num, "snf_z_determinant")?;
                let entry = num / &prev;
                limits.check_bigint_bits(&entry, "snf_z_determinant")?;
                a[i][j] = entry;
            }
        }
        prev = a[k][k].clone();
    }
    let det = sign * &a[n - 1][n - 1];
    limits.check_bigint_bits(&det, "snf_z_determinant")?;
    Ok(det)
}

fn left_mul_row_z(row_vec: &[BigInt], mat: &[Vec<BigInt>], cols: usize) -> Vec<BigInt> {
    let mut out = vec![BigInt::zero(); cols];
    for (r, m_row) in row_vec.iter().zip(mat) {
        for (c, val) in m_row.iter().enumerate() {
            out[c] += r * val;
        }
    }
    out
}

fn dot_z(a: &[BigInt], b: &[BigInt]) -> BigInt {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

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
