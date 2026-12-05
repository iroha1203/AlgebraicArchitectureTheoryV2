//! 上書き置換×パレート最適化ソルバ用の係数環別代数バックエンドとヘルパ。

use crate::algebra::artin::{AffineSolutionField, rref_field, solve_affine_field};
use crate::algebra::cochain::mat_vec;
use crate::algebra::scalar::{Rat, RingCoeff};
use crate::algebra::snf::SnfFactorizationZ;
use crate::algebra::syzygy::FieldCoeff;
use crate::ir::repair_obs::{OverwriteQueryKind, OverwriteQuerySpec};
use crate::ir::result::SilenceReason;
use crate::ir::term::{CoeffDomain, ScalarLit};
use crate::solver::preservation::map_algebra_silence;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Zero};

pub(super) trait ParetoBackend<C: RingCoeff> {
    fn from_lit(lit: &ScalarLit, zero: &C) -> Result<C, SilenceReason>;
    fn is_invertible_square(mat: &[Vec<C>], d: usize, zero: &C) -> Result<bool, SilenceReason>;
    fn solve_system(
        mat: &[Vec<C>],
        rhs: &[C],
        cols: usize,
        zero: &C,
    ) -> Result<Option<Vec<C>>, SilenceReason>;
    fn kernel_of_system(
        mat: &[Vec<C>],
        cols: usize,
        zero: &C,
    ) -> Result<Vec<Vec<C>>, SilenceReason>;
    fn query_kernel_generators(
        queries: &[OverwriteQuerySpec],
        mask: u64,
        t_mat: &[Vec<C>],
        k_cols: usize,
        zero: &C,
    ) -> Result<Vec<Vec<C>>, SilenceReason>;
    fn eval_query(q: &OverwriteQuerySpec, point: &[C], zero: &C) -> Result<String, SilenceReason>;
    fn rank_matrix(mat: &[Vec<C>], cols: usize, zero: &C) -> Result<Option<usize>, SilenceReason>;
}

pub(super) struct ZBackend;
pub(super) struct FieldBackend<C: FieldCoeff>(std::marker::PhantomData<C>);

impl ParetoBackend<BigInt> for ZBackend {
    fn from_lit(lit: &ScalarLit, _zero: &BigInt) -> Result<BigInt, SilenceReason> {
        match lit {
            ScalarLit::Z(n) => Ok(n.clone()),
            _ => Err(SilenceReason::UnsupportedCoeffRing {
                domain: CoeffDomain::Z,
                detail: "non-integer literal in Z overwrite_pareto".to_owned(),
            }),
        }
    }

    fn is_invertible_square(
        mat: &[Vec<BigInt>],
        d: usize,
        _zero: &BigInt,
    ) -> Result<bool, SilenceReason> {
        if d == 0 {
            return Ok(true);
        }
        let snf = SnfFactorizationZ::compute(mat, d).map_err(map_algebra_silence)?;
        Ok(snf.rank == d && snf.diagonals.iter().all(BigInt::is_one))
    }

    fn solve_system(
        mat: &[Vec<BigInt>],
        rhs: &[BigInt],
        cols: usize,
        _zero: &BigInt,
    ) -> Result<Option<Vec<BigInt>>, SilenceReason> {
        if mat.is_empty() {
            return Ok(Some(vec![BigInt::zero(); cols]));
        }
        let snf = SnfFactorizationZ::compute(mat, cols).map_err(map_algebra_silence)?;
        let sol = snf.solve_rhs(mat, rhs).map_err(map_algebra_silence)?;
        Ok(if sol.solvable { sol.particular } else { None })
    }

    fn kernel_of_system(
        mat: &[Vec<BigInt>],
        cols: usize,
        _zero: &BigInt,
    ) -> Result<Vec<Vec<BigInt>>, SilenceReason> {
        if cols == 0 {
            return Ok(Vec::new());
        }
        if mat.is_empty() {
            return Ok(identity_mat(cols, &BigInt::zero()));
        }
        let snf = SnfFactorizationZ::compute(mat, cols).map_err(map_algebra_silence)?;
        Ok(snf.kernel_basis)
    }

    fn query_kernel_generators(
        queries: &[OverwriteQuerySpec],
        mask: u64,
        t_mat: &[Vec<BigInt>],
        k_cols: usize,
        _zero: &BigInt,
    ) -> Result<Vec<Vec<BigInt>>, SilenceReason> {
        if k_cols == 0 {
            return Ok(Vec::new());
        }
        let selected: Vec<&OverwriteQuerySpec> = queries
            .iter()
            .enumerate()
            .filter(|(i, _)| (mask & (1u64 << i)) != 0)
            .map(|(_, q)| q)
            .collect();
        if selected.is_empty() {
            return Ok((0..k_cols)
                .map(|c| t_mat.iter().map(|r| r[c].clone()).collect())
                .collect());
        }
        let aux_count = selected
            .iter()
            .filter(|q| matches!(q.kind, OverwriteQueryKind::Residue { .. }))
            .count();
        let total_cols = k_cols + aux_count;
        let mut mat = vec![vec![BigInt::zero(); total_cols]; selected.len()];
        let mut aux_idx = 0usize;
        for (row_idx, q) in selected.iter().enumerate() {
            let coeffs: Vec<BigInt> = match &q.kind {
                OverwriteQueryKind::Linear { coeffs } => coeffs
                    .iter()
                    .map(|l| Self::from_lit(l, &BigInt::zero()))
                    .collect::<Result<Vec<_>, _>>()?,
                OverwriteQueryKind::Residue { coeffs, modulus } => {
                    mat[row_idx][k_cols + aux_idx] = -modulus;
                    aux_idx += 1;
                    coeffs.clone()
                }
            };
            for c in 0..k_cols {
                let mut sum = BigInt::zero();
                for (r, a_val) in coeffs.iter().enumerate() {
                    sum += a_val * &t_mat[r][c];
                }
                mat[row_idx][c] = sum;
            }
        }
        let snf = SnfFactorizationZ::compute(&mat, total_cols).map_err(map_algebra_silence)?;
        Ok(snf
            .kernel_basis
            .into_iter()
            .map(|k| mat_vec(t_mat, &k[..k_cols], &BigInt::zero()))
            .filter(|v| !v.iter().all(BigInt::is_zero))
            .collect())
    }

    fn eval_query(
        q: &OverwriteQuerySpec,
        point: &[BigInt],
        _zero: &BigInt,
    ) -> Result<String, SilenceReason> {
        match &q.kind {
            OverwriteQueryKind::Linear { coeffs } => {
                let mut sum = BigInt::zero();
                for (l, p) in coeffs.iter().zip(point) {
                    sum += Self::from_lit(l, &BigInt::zero())? * p;
                }
                Ok(sum.to_string())
            }
            OverwriteQueryKind::Residue { coeffs, modulus } => {
                let mut sum = BigInt::zero();
                for (c, p) in coeffs.iter().zip(point) {
                    sum += c * p;
                }
                Ok(sum.mod_floor(modulus).to_string())
            }
        }
    }

    fn rank_matrix(
        _mat: &[Vec<BigInt>],
        _cols: usize,
        _zero: &BigInt,
    ) -> Result<Option<usize>, SilenceReason> {
        Ok(None)
    }
}

impl<C: FieldCoeff> ParetoBackend<C> for FieldBackend<C> {
    fn from_lit(lit: &ScalarLit, zero: &C) -> Result<C, SilenceReason> {
        scalar_lit_to_field(lit, zero)
    }

    fn is_invertible_square(mat: &[Vec<C>], d: usize, zero: &C) -> Result<bool, SilenceReason> {
        if d == 0 {
            return Ok(true);
        }
        Ok(rref_field(mat, d, zero).map_err(map_algebra_silence)?.rank == d)
    }

    fn solve_system(
        mat: &[Vec<C>],
        rhs: &[C],
        cols: usize,
        zero: &C,
    ) -> Result<Option<Vec<C>>, SilenceReason> {
        if mat.is_empty() {
            return Ok(Some(vec![zero.zero_like(); cols]));
        }
        match solve_affine_field(mat, rhs, cols, zero).map_err(map_algebra_silence)? {
            AffineSolutionField::Consistent { particular, .. } => Ok(Some(particular)),
            AffineSolutionField::Inconsistent { .. } => Ok(None),
        }
    }

    fn kernel_of_system(
        mat: &[Vec<C>],
        cols: usize,
        zero: &C,
    ) -> Result<Vec<Vec<C>>, SilenceReason> {
        if cols == 0 {
            return Ok(Vec::new());
        }
        if mat.is_empty() {
            return Ok(identity_mat(cols, zero));
        }
        let rhs = vec![zero.zero_like(); mat.len()];
        match solve_affine_field(mat, &rhs, cols, zero).map_err(map_algebra_silence)? {
            AffineSolutionField::Consistent { kernel_basis, .. } => Ok(kernel_basis),
            AffineSolutionField::Inconsistent { .. } => Ok(Vec::new()),
        }
    }

    fn query_kernel_generators(
        queries: &[OverwriteQuerySpec],
        mask: u64,
        t_mat: &[Vec<C>],
        k_cols: usize,
        zero: &C,
    ) -> Result<Vec<Vec<C>>, SilenceReason> {
        if k_cols == 0 {
            return Ok(Vec::new());
        }
        let selected: Vec<&OverwriteQuerySpec> = queries
            .iter()
            .enumerate()
            .filter(|(i, _)| (mask & (1u64 << i)) != 0)
            .map(|(_, q)| q)
            .collect();
        if selected.is_empty() {
            return Ok((0..k_cols)
                .map(|c| t_mat.iter().map(|r| r[c].clone()).collect())
                .collect());
        }
        let mut mat = vec![vec![zero.zero_like(); k_cols]; selected.len()];
        for (row_idx, q) in selected.iter().enumerate() {
            let OverwriteQueryKind::Linear { coeffs } = &q.kind else {
                return Err(SilenceReason::ApplicabilityConditionNotMet {
                    condition: "residue_query_requires_z".to_owned(),
                    detail: "residue query requires integer domain Z".to_owned(),
                });
            };
            let cs: Vec<C> = coeffs
                .iter()
                .map(|l| Self::from_lit(l, zero))
                .collect::<Result<Vec<_>, _>>()?;
            for c in 0..k_cols {
                let mut sum = zero.zero_like();
                for (r, a_val) in cs.iter().enumerate() {
                    if !a_val.coeff_is_zero() && !t_mat[r][c].coeff_is_zero() {
                        sum = sum.add_ref(&a_val.mul_ref(&t_mat[r][c]));
                    }
                }
                mat[row_idx][c] = sum;
            }
        }
        let basis = Self::kernel_of_system(&mat, k_cols, zero)?;
        Ok(basis
            .into_iter()
            .map(|z_vec| mat_vec(t_mat, &z_vec, zero))
            .filter(|v| !v.iter().all(RingCoeff::coeff_is_zero))
            .collect())
    }

    fn eval_query(q: &OverwriteQuerySpec, point: &[C], zero: &C) -> Result<String, SilenceReason> {
        let OverwriteQueryKind::Linear { coeffs } = &q.kind else {
            return Err(SilenceReason::ApplicabilityConditionNotMet {
                condition: "residue_query_requires_z".to_owned(),
                detail: "residue query requires integer domain Z".to_owned(),
            });
        };
        let mut sum = zero.zero_like();
        for (l, p) in coeffs.iter().zip(point) {
            let c = Self::from_lit(l, zero)?;
            if !c.coeff_is_zero() && !p.coeff_is_zero() {
                sum = sum.add_ref(&c.mul_ref(p));
            }
        }
        Ok(sum.to_string())
    }

    fn rank_matrix(mat: &[Vec<C>], cols: usize, zero: &C) -> Result<Option<usize>, SilenceReason> {
        if mat.is_empty() || cols == 0 {
            return Ok(Some(0));
        }
        Ok(Some(
            rref_field(mat, cols, zero)
                .map_err(map_algebra_silence)?
                .rank,
        ))
    }
}

fn scalar_lit_to_field<C: FieldCoeff>(lit: &ScalarLit, zero: &C) -> Result<C, SilenceReason> {
    match lit {
        ScalarLit::Z(n) => Ok(bigint_to_ring(n, zero)),
        ScalarLit::Q { num, den } => {
            let num_c = bigint_to_ring(num, zero);
            let den_c = bigint_to_ring(den, zero);
            let inv =
                den_c
                    .coeff_inv()
                    .ok_or_else(|| SilenceReason::ApplicabilityConditionNotMet {
                        condition: "nonzero_denominator".to_owned(),
                        detail: "denominator is zero in field".to_owned(),
                    })?;
            Ok(num_c.mul_ref(&inv))
        }
        ScalarLit::Fp { value, .. } => Ok(bigint_to_ring(&BigInt::from(value.clone()), zero)),
    }
}

fn bigint_to_ring<C: RingCoeff>(n: &BigInt, zero: &C) -> C {
    use num_traits::Signed;
    let abs = n.abs();
    let mag_bytes = abs.to_u32_digits().1;
    let two_pow_32 = {
        let mut acc = zero.one_like();
        for _ in 0..32 {
            acc = acc.add_ref(&acc);
        }
        acc
    };
    let mut val = zero.zero_like();
    for &digit in mag_bytes.iter().rev() {
        val = val.mul_ref(&two_pow_32).add_ref(&zero.u32_like(digit));
    }
    if n.is_negative() { val.neg_ref() } else { val }
}

pub(super) fn big_to_c<B: ParetoBackend<C>, C: RingCoeff>(
    z: &BigInt,
    zero: &C,
) -> Result<C, SilenceReason> {
    B::from_lit(&ScalarLit::Z(z.clone()), zero)
}

pub(super) fn conv_mat<B: ParetoBackend<C>, C: RingCoeff>(
    rows: &[Vec<ScalarLit>],
    zero: &C,
) -> Result<Vec<Vec<C>>, SilenceReason> {
    rows.iter()
        .map(|r| r.iter().map(|l| B::from_lit(l, zero)).collect())
        .collect()
}

pub(super) fn identity_mat<C: RingCoeff>(n: usize, zero: &C) -> Vec<Vec<C>> {
    let o = zero.one_like();
    (0..n)
        .map(|i| {
            let mut r = vec![zero.zero_like(); n];
            r[i] = o.clone();
            r
        })
        .collect()
}

pub(super) fn mat_to_strings<C: RingCoeff>(mat: &[Vec<C>]) -> Vec<Vec<String>> {
    mat.iter()
        .map(|r| r.iter().map(ToString::to_string).collect())
        .collect()
}

pub(super) fn is_supported_by_positive_weights(pts: &[(Rat, Rat)], idx: usize) -> bool {
    if pts.len() <= 1 || idx == 0 || idx + 1 == pts.len() {
        return true;
    }
    let (ref xk, ref yk) = pts[idx];
    let mut lower: Option<Rat> = None;
    for (xi, yi) in &pts[(idx + 1)..] {
        let dx = xi.sub_ref(xk);
        let dy = yk.sub_ref(yi);
        let slope = dy.mul_ref(&dx.inv().expect("strictly increasing x on Pareto front"));
        if lower.as_ref().is_none_or(|cur| slope > *cur) {
            lower = Some(slope);
        }
    }
    let mut upper: Option<Rat> = None;
    for (xi, yi) in &pts[..idx] {
        let dx = xk.sub_ref(xi);
        let dy = yi.sub_ref(yk);
        let slope = dy.mul_ref(&dx.inv().expect("strictly increasing x on Pareto front"));
        if upper.as_ref().is_none_or(|cur| slope < *cur) {
            upper = Some(slope);
        }
    }
    match (lower, upper) {
        (Some(lo), Some(hi)) => lo <= hi,
        _ => true,
    }
}
