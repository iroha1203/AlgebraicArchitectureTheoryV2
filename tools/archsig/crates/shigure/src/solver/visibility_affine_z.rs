//! AAT 第20章後半（§20.9–20.11）整数係数 $\mathbb{Z}$ アフィン変更族バックエンド（SNF 使用）。

use super::visibility_affine::{
    AffineBackend, LocalAffineSolution, PatchImageInputs, build_linear_formula_rows,
    format_matrix_strings, map_algebra_err, mat_mul,
};
use crate::algebra::snf::{SnfFactorizationZ, SnfRhsSolutionZ};
use crate::ir::result::SilenceReason;
use crate::ir::result::visibility::ImageFactorizationSummary;
use num_bigint::BigInt;
use num_traits::Zero;

pub(super) struct ZBackend;

pub(super) struct PreparedZPatch {
    snf: Option<SnfFactorizationZ>,
    kernel_basis: Vec<Vec<BigInt>>,
}

fn verified_snf_solve_z(
    mat: &[Vec<BigInt>],
    num_cols: usize,
    rhs: &[BigInt],
    ctx: &str,
) -> Result<SnfRhsSolutionZ, SilenceReason> {
    let limits = crate::limits::active_limits();
    let snf =
        SnfFactorizationZ::compute_with_limits(mat, num_cols, &limits).map_err(map_algebra_err)?;
    if !snf.umv_verified || !snf.unimodular_verified || !snf.divisibility_verified {
        return Err(SilenceReason::FiniteEnumerationOutOfScope {
            detail: format!("SNF verification failed on {ctx}"),
        });
    }
    let sol = snf.solve_rhs(mat, rhs).map_err(map_algebra_err)?;
    if !sol.reeval_verified {
        return Err(SilenceReason::FiniteEnumerationOutOfScope {
            detail: format!("SNF RHS reevaluation failed on {ctx}"),
        });
    }
    Ok(sol)
}

impl AffineBackend<BigInt> for ZBackend {
    type PreparedPatch = PreparedZPatch;

    fn ambient_z_flag(&self, holds: bool) -> Option<bool> {
        Some(holds)
    }

    fn solve_linear_system(
        &self,
        mat: &[Vec<BigInt>],
        num_cols: usize,
        rhs: &[BigInt],
        _zero: &BigInt,
        ctx: &str,
    ) -> Result<Option<LocalAffineSolution<BigInt>>, SilenceReason> {
        let sol = verified_snf_solve_z(mat, num_cols, rhs, ctx)?;
        if !sol.solvable {
            return Ok(None);
        }
        Ok(Some((
            sol.particular.expect("solvable particular"),
            sol.kernel_basis,
        )))
    }

    fn prepare_patch_image(
        &self,
        patch_id: &str,
        p_mat: &[Vec<BigInt>],
        m_i: usize,
        _zero: &BigInt,
    ) -> Result<Self::PreparedPatch, SilenceReason> {
        let limits = crate::limits::active_limits();
        let snf = if p_mat.is_empty() {
            None
        } else {
            let f = SnfFactorizationZ::compute_with_limits(p_mat, m_i, &limits)
                .map_err(map_algebra_err)?;
            if !f.umv_verified || !f.unimodular_verified || !f.divisibility_verified {
                return Err(SilenceReason::FiniteEnumerationOutOfScope {
                    detail: format!("SNF verification failed on patch `{patch_id}`"),
                });
            }
            Some(f)
        };

        let kernel_basis = match &snf {
            Some(f) => f.kernel_basis.clone(),
            None => (0..m_i)
                .map(|k| {
                    let mut v = vec![BigInt::zero(); m_i];
                    v[k] = BigInt::from(1);
                    v
                })
                .collect(),
        };
        Ok(PreparedZPatch { snf, kernel_basis })
    }

    fn kernel_basis<'a>(&self, prepared: &'a Self::PreparedPatch) -> &'a [Vec<BigInt>] {
        &prepared.kernel_basis
    }

    fn build_image_factorization(
        &self,
        prepared: &Self::PreparedPatch,
        inputs: &PatchImageInputs<'_, BigInt>,
    ) -> Result<(Option<bool>, ImageFactorizationSummary), SilenceReason> {
        // 実像上で ker(P) ⊆ ker(E) が成立。周囲格子 Z^{d_i} への延長可否を s_k | W_{:,k} で判定。
        let l_rows = inputs.e_mat.len();
        let mut ambient_exists = true;
        let mut ambient_m: Option<Vec<Vec<BigInt>>> = None;
        let offset_vec: Vec<String>;
        let mut formula_rows = Vec::with_capacity(l_rows);
        let mut verified = true;

        if let Some(f) = &prepared.snf {
            let w_mat = mat_mul(inputs.e_mat, &f.v, inputs.m_i, inputs.zero);
            let r_rank = f.rank;
            for w_row in w_mat.iter().take(l_rows) {
                for (col_idx, w_val) in w_row.iter().enumerate().take(r_rank) {
                    if !(w_val % &f.diagonals[col_idx]).is_zero() {
                        ambient_exists = false;
                    }
                }
            }
            if ambient_exists {
                let mut n_mat = vec![vec![BigInt::zero(); inputs.d_i]; l_rows];
                for (n_row, w_row) in n_mat.iter_mut().zip(&w_mat).take(l_rows) {
                    for col_idx in 0..r_rank {
                        n_row[col_idx] = &w_row[col_idx] / &f.diagonals[col_idx];
                    }
                }
                let m_z = mat_mul(&n_mat, &f.u, inputs.d_i, inputs.zero);
                verified = mat_mul(&m_z, inputs.p_mat, inputs.m_i, inputs.zero) == inputs.e_mat;
                let (off, rows) =
                    build_linear_formula_rows(&m_z, inputs.r_x0, inputs.l_x0_minus_c, inputs.zero);
                offset_vec = off;
                formula_rows = rows;
                ambient_m = Some(m_z);
            } else {
                offset_vec = inputs
                    .l_x0_minus_c
                    .iter()
                    .map(ToString::to_string)
                    .collect();
                for (row_idx, w_row) in w_mat.iter().enumerate().take(l_rows) {
                    let mut parts = Vec::new();
                    for (col_idx, w) in w_row.iter().enumerate().take(r_rank) {
                        if w.is_zero() {
                            continue;
                        }
                        let s = &f.diagonals[col_idx];
                        let u_terms: Vec<String> = f.u[col_idx]
                            .iter()
                            .enumerate()
                            .filter(|(_, c)| !c.is_zero())
                            .map(|(j, c)| format!("{c}*(y[{j}]-{})", inputs.r_x0[j]))
                            .collect();
                        let uy = if u_terms.is_empty() {
                            "0".to_owned()
                        } else {
                            u_terms.join(" + ")
                        };
                        parts.push(format!("({w}/{s})*({uy})"));
                    }
                    let mut expr = if parts.is_empty() {
                        "0".to_owned()
                    } else {
                        parts.join(" + ")
                    };
                    if offset_vec[row_idx] != "0" {
                        expr = format!("{expr} + {}", offset_vec[row_idx]);
                    }
                    formula_rows.push(expr);
                }
            }
        } else {
            offset_vec = inputs
                .l_x0_minus_c
                .iter()
                .map(ToString::to_string)
                .collect();
            formula_rows.clone_from(&offset_vec);
        }

        Ok((
            Some(ambient_exists),
            ImageFactorizationSummary {
                ambient_linear: ambient_m.map(|m| format_matrix_strings(&m)),
                offset: offset_vec,
                formula_rows,
                table_map: None,
                verified,
            },
        ))
    }
}
