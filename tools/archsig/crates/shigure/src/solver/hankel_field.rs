//! AAT 第23章 §23.4 体係数（$\mathbb{Q}$ / $\mathbb{F}_p$）上の有限ハンケル表最小実現・同型比較バックエンド。

use super::hankel::{
    HankelRingBackend, IsoReachInputs, SortDecompEntry, SortDecompOutcome, SortIsoResult, h_mat_mul,
};
use super::open_repair::map_algebra_err;
use crate::ShigureLimits;
use crate::algebra::artin::{RrefResult, rref_field};
use crate::algebra::matrix::{invert_square_field, mat_transpose, mat_zero, nullspace_basis_field};
use crate::algebra::syzygy::FieldCoeff;
use crate::ir::hankel::{HankelOpSpec, HankelSortSpec};
use crate::ir::result::SilenceReason;
use crate::ir::result::hankel::HankelSortMinimalityEntry;

type FieldMat<C> = Vec<Vec<C>>;

pub(super) struct HankelFieldBackend<C: FieldCoeff> {
    zero: C,
}

impl<C: FieldCoeff> HankelFieldBackend<C> {
    pub(super) fn new(zero: C) -> Self {
        Self { zero }
    }
}

pub(super) struct FieldSortExtra<C: FieldCoeff> {
    q_pivots: Vec<usize>,
    b_basis: FieldMat<C>,
}

fn invert_square<C: FieldCoeff>(
    a: &[Vec<C>],
    n: usize,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<Option<FieldMat<C>>, SilenceReason> {
    invert_square_field(a, n, zero, limits, "hankel_field invert").map_err(map_algebra_err)
}

fn nullspace_basis<C: FieldCoeff>(
    rref: &RrefResult<C>,
    num_cols: usize,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<FieldMat<C>, SilenceReason> {
    nullspace_basis_field(rref, num_cols, zero, limits, "hankel_field kernel")
        .map_err(map_algebra_err)
}

impl<C: FieldCoeff> HankelRingBackend<C> for HankelFieldBackend<C> {
    type ReachCache = ();
    type SortExtra = FieldSortExtra<C>;

    fn zero(&self) -> &C {
        &self.zero
    }

    fn cancel_tag_minimality(&self) -> &'static str {
        "hankel_minimality_field"
    }

    fn cancel_tag_cond1(&self) -> &'static str {
        "hankel_cond1_field"
    }

    fn cancel_tag_cond2(&self) -> &'static str {
        "hankel_cond2_field"
    }

    fn cond1_fail_detail(&self) -> &'static str {
        "condition 1 rank violation verified"
    }

    fn cond2_fail_detail(&self) -> &'static str {
        "condition 2 shift compatibility violation verified"
    }

    fn synthesis_reeval_detail(&self, checked_entries: usize, matched: bool) -> String {
        if matched {
            format!(
                "all {checked_entries} bounded Hankel entries o_t T_w i_u == a_w and minimality verified"
            )
        } else {
            "reconstructed realization failed Hankel table or minimality reevaluation".to_owned()
        }
    }

    fn non_minimal_compare_msg(&self, left_ok: bool, right_ok: bool) -> String {
        format!(
            "trace realization comparison requires both realizations to be minimal (left_minimal={left_ok}, right_minimal={right_ok})"
        )
    }

    fn sep_word_detail(&self) -> &'static str {
        "separating word directly verified on left vs right realizations"
    }

    fn iso_reeval_detail(&self, reeval_ok: bool) -> &'static str {
        if reeval_ok {
            "unique isomorphism phi_s commutes with inputs, outputs, and all operators"
        } else {
            "constructed isomorphism failed equational reevaluation"
        }
    }

    fn check_sort_minimality(
        &self,
        s: &HankelSortSpec,
        r_mat: &[Vec<C>],
        total_c: usize,
        o_mat: &[Vec<C>],
        total_r: usize,
        _limits: &ShigureLimits,
    ) -> Result<(HankelSortMinimalityEntry, bool, ()), SilenceReason> {
        let r_rank = if s.state_dim == 0 || total_c == 0 {
            0
        } else {
            rref_field(r_mat, total_c, &self.zero)
                .map_err(map_algebra_err)?
                .rank
        };
        let o_rank = if total_r == 0 || s.state_dim == 0 {
            0
        } else {
            rref_field(o_mat, s.state_dim, &self.zero)
                .map_err(map_algebra_err)?
                .rank
        };
        let r_surj = r_rank == s.state_dim;
        let o_inj = o_rank == s.state_dim;
        let entry = HankelSortMinimalityEntry {
            sort: s.name.clone(),
            state_dim: s.state_dim,
            reachability_rank: r_rank,
            reachability_surjective: r_surj,
            reachability_cokernel_torsion: Vec::new(),
            observability_rank: o_rank,
            observability_injective: o_inj,
            dual_observability_surjective: o_inj,
            observability_cokernel_torsion: Vec::new(),
        };
        Ok((entry, r_surj && o_inj, ()))
    }

    fn decompose_hankel_sort(
        &self,
        s: &HankelSortSpec,
        h_s: &[Vec<C>],
        total_r: usize,
        total_c: usize,
        limits: &ShigureLimits,
    ) -> Result<SortDecompOutcome<C, Self::SortExtra>, SilenceReason> {
        let zero = &self.zero;
        let rref = if total_r == 0 || total_c == 0 {
            RrefResult {
                rank: 0,
                pivot_cols: Vec::new(),
                matrix: Vec::new(),
            }
        } else {
            rref_field(h_s, total_c, zero).map_err(map_algebra_err)?
        };
        if rref.rank != s.state_dim {
            return Ok(SortDecompOutcome::Failed {
                failure_msg: format!(
                    "sort `{}` Hankel rank {} != state_dim {}",
                    s.name, rref.rank, s.state_dim
                ),
                rank: rref.rank,
                snf_diagonals: Vec::new(),
            });
        }

        let q_pivots = rref.pivot_cols.clone();
        let mut b_basis = mat_zero(total_r, s.state_dim, zero);
        for (dst_r, src_row) in b_basis.iter_mut().zip(h_s) {
            for (k, &qcol) in q_pivots.iter().enumerate() {
                dst_r[k] = src_row[qcol].clone();
            }
        }
        let p_pivots = if total_r == 0 || s.state_dim == 0 {
            Vec::new()
        } else {
            let bt = mat_transpose(&b_basis, total_r, s.state_dim, zero);
            rref_field(&bt, total_r, zero)
                .map_err(map_algebra_err)?
                .pivot_cols
        };
        let mut a_minor = mat_zero(s.state_dim, s.state_dim, zero);
        for (i, &prow) in p_pivots.iter().enumerate() {
            for (j, &qcol) in q_pivots.iter().enumerate() {
                a_minor[i][j] = h_s[prow][qcol].clone();
            }
        }
        let Some(a_inv) = invert_square(&a_minor, s.state_dim, zero, limits)? else {
            return Ok(SortDecompOutcome::Failed {
                failure_msg: format!("sort `{}` failed invertible minor extraction", s.name),
                rank: rref.rank,
                snf_diagonals: Vec::new(),
            });
        };
        let mut u1 = mat_zero(s.state_dim, total_r, zero);
        for i in 0..s.state_dim {
            for (j, &prow) in p_pivots.iter().enumerate() {
                u1[i][prow] = a_inv[i][j].clone();
            }
        }
        let v2_kernel = nullspace_basis(&rref, total_c, zero, limits)?;
        Ok(SortDecompOutcome::Ok {
            snf_diagonals: Vec::new(),
            u1,
            v2_kernel,
            extra: FieldSortExtra { q_pivots, b_basis },
        })
    }

    fn check_im_and_extract_op(
        &self,
        op: &HankelOpSpec,
        ds: &SortDecompEntry<C, Self::SortExtra>,
        dt: &SortDecompEntry<C, Self::SortExtra>,
        h_e: &[Vec<C>],
        limits: &ShigureLimits,
        cond2_failures: &mut Vec<String>,
    ) -> Result<Vec<Vec<C>>, SilenceReason> {
        let zero = &self.zero;
        let t_all = h_mat_mul(&dt.u1, h_e, ds.total_c, zero, limits)?;
        let recon_check = h_mat_mul(&dt.extra.b_basis, &t_all, ds.total_c, zero, limits)?;
        if recon_check != h_e {
            cond2_failures.push(format!(
                "op `{}` violates im H_e <= im H_{}",
                op.name, op.dst
            ));
        }
        let mut t_op = mat_zero(dt.state_dim, ds.extra.q_pivots.len(), zero);
        for (dst_r, src_row) in t_op.iter_mut().zip(&t_all) {
            for (j, &qcol) in ds.extra.q_pivots.iter().enumerate() {
                dst_r[j] = src_row[qcol].clone();
            }
        }
        Ok(t_op)
    }

    fn extract_output_matrix(
        &self,
        s: &HankelSortSpec,
        d: &SortDecompEntry<C, Self::SortExtra>,
        _limits: &ShigureLimits,
    ) -> Result<Vec<Vec<C>>, SilenceReason> {
        let mut o_s = mat_zero(s.output_dim, s.state_dim, &self.zero);
        for (dst_row, src_row) in o_s.iter_mut().zip(&d.extra.b_basis).take(s.output_dim) {
            for (dst_cell, src_cell) in dst_row.iter_mut().zip(src_row).take(s.state_dim) {
                *dst_cell = src_cell.clone();
            }
        }
        Ok(o_s)
    }

    fn build_sort_isomorphism(
        &self,
        s: &HankelSortSpec,
        inputs: IsoReachInputs<'_, C, ()>,
        limits: &ShigureLimits,
    ) -> Result<SortIsoResult<C>, SilenceReason> {
        let zero = &self.zero;
        let n_s = s.state_dim;
        let mut build_ok = true;
        let r_pinv = if n_s == 0 {
            vec![Vec::new(); inputs.total_c]
        } else {
            let rref_l = rref_field(inputs.r_l, inputs.total_c, zero).map_err(map_algebra_err)?;
            let mut a_sub = mat_zero(n_s, n_s, zero);
            for (r, row) in inputs.r_l.iter().enumerate() {
                for (c, &pcol) in rref_l.pivot_cols.iter().enumerate() {
                    a_sub[r][c] = row[pcol].clone();
                }
            }
            if let Some(a_inv) = invert_square(&a_sub, n_s, zero, limits)? {
                let mut pinv = mat_zero(inputs.total_c, n_s, zero);
                for (i, &pcol) in rref_l.pivot_cols.iter().enumerate() {
                    for j in 0..n_s {
                        pinv[pcol][j] = a_inv[i][j].clone();
                    }
                }
                pinv
            } else {
                build_ok = false;
                mat_zero(inputs.total_c, n_s, zero)
            }
        };
        let phi_s = h_mat_mul(inputs.r_r, &r_pinv, n_s, zero, limits)?;
        let Some(phi_inv_s) = invert_square(&phi_s, n_s, zero, limits)? else {
            return Err(SilenceReason::FiniteEnumerationOutOfScope {
                detail: format!("failed inverting isomorphism phi_{}", s.name),
            });
        };
        Ok(SortIsoResult {
            phi: phi_s,
            phi_inv: phi_inv_s,
            ok: build_ok,
        })
    }
}
