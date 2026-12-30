//! AAT 第20章後半（§20.9–20.11）体 $\mathbb{Q} / \mathbb{F}_p$ アフィン変更族バックエンド。

use super::visibility_affine::{
    AffineBackend, AffineScalar, LocalAffineSolution, PatchImageInputs, build_linear_formula_rows,
    format_matrix_strings, map_algebra_err, mat_mul,
};
use crate::algebra::artin::{AffineSolutionField, rref_field, solve_affine_field};
use crate::algebra::syzygy::FieldCoeff;
use crate::ir::result::SilenceReason;
use crate::ir::result::visibility::ImageFactorizationSummary;

pub(super) struct FieldBackend;

impl<C: FieldCoeff + AffineScalar> AffineBackend<C> for FieldBackend {
    type PreparedPatch = Vec<Vec<C>>;

    fn ambient_z_flag(&self, _holds: bool) -> Option<bool> {
        None
    }

    fn solve_linear_system(
        &self,
        mat: &[Vec<C>],
        num_cols: usize,
        rhs: &[C],
        zero: &C,
        _ctx: &str,
    ) -> Result<Option<LocalAffineSolution<C>>, SilenceReason> {
        match solve_affine_field(mat, rhs, num_cols, zero).map_err(map_algebra_err)? {
            AffineSolutionField::Inconsistent { .. } => Ok(None),
            AffineSolutionField::Consistent {
                particular,
                kernel_basis,
                ..
            } => Ok(Some((particular, kernel_basis))),
        }
    }

    fn prepare_patch_image(
        &self,
        _patch_id: &str,
        p_mat: &[Vec<C>],
        m_i: usize,
        zero: &C,
    ) -> Result<Self::PreparedPatch, SilenceReason> {
        if p_mat.is_empty() {
            return Ok((0..m_i)
                .map(|k| {
                    let mut v = vec![zero.zero_like(); m_i];
                    v[k] = zero.one_like();
                    v
                })
                .collect());
        }
        let rref = rref_field(p_mat, m_i, zero).map_err(map_algebra_err)?;
        let mut basis = Vec::new();
        for col in 0..m_i {
            if !rref.pivot_cols.contains(&col) {
                let mut v = vec![zero.zero_like(); m_i];
                v[col] = zero.one_like();
                for (r_idx, &pcol) in rref.pivot_cols.iter().enumerate() {
                    v[pcol] = rref.matrix[r_idx][col].neg_ref();
                }
                basis.push(v);
            }
        }
        Ok(basis)
    }

    fn kernel_basis<'a>(&self, prepared: &'a Self::PreparedPatch) -> &'a [Vec<C>] {
        prepared
    }

    fn build_image_factorization(
        &self,
        _prepared: &Self::PreparedPatch,
        inputs: &PatchImageInputs<'_, C>,
    ) -> Result<(Option<bool>, ImageFactorizationSummary), SilenceReason> {
        // ker(P) ⊆ ker(E) より P^T * m_row = e_row を解き線形写像 M を復元する。
        let mut p_t = vec![vec![inputs.zero.zero_like(); inputs.d_i]; inputs.m_i];
        for (r, prow) in inputs.p_mat.iter().enumerate() {
            for (c, val) in prow.iter().enumerate() {
                p_t[c][r] = val.clone();
            }
        }
        let mut m_rows = Vec::with_capacity(inputs.e_mat.len());
        for erow in inputs.e_mat {
            if inputs.d_i == 0 {
                m_rows.push(Vec::new());
            } else {
                match solve_affine_field(&p_t, erow, inputs.d_i, inputs.zero)
                    .map_err(map_algebra_err)?
                {
                    AffineSolutionField::Consistent { particular, .. } => m_rows.push(particular),
                    AffineSolutionField::Inconsistent { .. } => {
                        return Err(SilenceReason::FiniteEnumerationOutOfScope {
                            detail: format!(
                                "unexpected inconsistent factorization on patch `{}`",
                                inputs.patch_id
                            ),
                        });
                    }
                }
            }
        }
        let verified = mat_mul(&m_rows, inputs.p_mat, inputs.m_i, inputs.zero) == inputs.e_mat;
        let (offset, formula_rows) =
            build_linear_formula_rows(&m_rows, inputs.r_x0, inputs.l_x0_minus_c, inputs.zero);
        Ok((
            None,
            ImageFactorizationSummary {
                ambient_linear: Some(format_matrix_strings(&m_rows)),
                offset,
                formula_rows,
                table_map: None,
                verified,
            },
        ))
    }
}
