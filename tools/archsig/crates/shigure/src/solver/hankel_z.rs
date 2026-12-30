//! AAT 第23章 §23.4 整数環 $\mathbb{Z}$ 上の有限ハンケル表最小実現・同型比較バックエンド（SNF 判定）。

use super::hankel::{
    HankelRingBackend, IsoReachInputs, SortDecompEntry, SortDecompOutcome, SortIsoResult,
    check_matrix_limits_z, h_mat_mul,
};
use super::open_repair::map_algebra_err;
use crate::ShigureLimits;
use crate::algebra::matrix::{mat_id, mat_is_zero, mat_zero};
use crate::algebra::snf::SnfFactorizationZ;
use crate::ir::hankel::{HankelOpSpec, HankelSortSpec};
use crate::ir::result::SilenceReason;
use crate::ir::result::hankel::HankelSortMinimalityEntry;
use num_bigint::BigInt;
use num_traits::{One, Zero};

type ZMat = Vec<Vec<BigInt>>;

pub(super) struct HankelZBackend {
    zero: BigInt,
}

impl HankelZBackend {
    pub(super) fn new() -> Self {
        Self {
            zero: BigInt::zero(),
        }
    }
}

pub(super) struct ZSortExtra {
    u2: ZMat,
    v1: ZMat,
}

fn snf_verified(
    mat: &[Vec<BigInt>],
    rows: usize,
    cols: usize,
    limits: &ShigureLimits,
) -> Result<Option<SnfFactorizationZ>, SilenceReason> {
    if rows == 0 || cols == 0 {
        return Ok(None);
    }
    check_matrix_limits_z(mat, limits, "hankel_z snf input")?;
    let snf = SnfFactorizationZ::compute_with_limits(mat, cols, limits).map_err(map_algebra_err)?;
    if !(snf.umv_verified && snf.unimodular_verified && snf.divisibility_verified) {
        return Err(SilenceReason::FiniteEnumerationOutOfScope {
            detail: "SNF self-verification failed over Z".to_owned(),
        });
    }
    Ok(Some(snf))
}

fn right_inverse_from_r_snf(
    snf: Option<&SnfFactorizationZ>,
    n_s: usize,
    total_c: usize,
    zero: &BigInt,
    limits: &ShigureLimits,
) -> Result<ZMat, SilenceReason> {
    let Some(snf) = snf else {
        return Ok(mat_zero(total_c, n_s, zero));
    };
    let v1: ZMat = snf
        .v
        .iter()
        .map(|row| row.iter().take(n_s).cloned().collect())
        .collect();
    h_mat_mul(&v1, &snf.u, n_s, zero, limits)
}

impl HankelRingBackend<BigInt> for HankelZBackend {
    type ReachCache = Option<SnfFactorizationZ>;
    type SortExtra = ZSortExtra;

    fn zero(&self) -> &BigInt {
        &self.zero
    }

    fn cancel_tag_minimality(&self) -> &'static str {
        "hankel_minimality_z"
    }

    fn cancel_tag_cond1(&self) -> &'static str {
        "hankel_cond1_z"
    }

    fn cancel_tag_cond2(&self) -> &'static str {
        "hankel_cond2_z"
    }

    fn cond1_fail_detail(&self) -> &'static str {
        "Z SNF condition 1 violation verified"
    }

    fn cond2_fail_detail(&self) -> &'static str {
        "Z SNF condition 2 shift violation verified"
    }

    fn synthesis_reeval_detail(&self, checked_entries: usize, matched: bool) -> String {
        if matched {
            format!("Z SNF verified all {checked_entries} bounded Hankel entries and minimality")
        } else {
            "reconstructed Z realization failed Hankel table or minimality reevaluation".to_owned()
        }
    }

    fn non_minimal_compare_msg(&self, left_ok: bool, right_ok: bool) -> String {
        format!(
            "trace realization comparison over Z requires both realizations to be minimal (left_minimal={left_ok}, right_minimal={right_ok})"
        )
    }

    fn sep_word_detail(&self) -> &'static str {
        "Z separating word directly verified on left vs right realizations"
    }

    fn iso_reeval_detail(&self, reeval_ok: bool) -> &'static str {
        if reeval_ok {
            "Z unimodular isomorphism phi_s commutes with inputs, outputs, and operators"
        } else {
            "constructed Z isomorphism failed equational reevaluation"
        }
    }

    fn check_sort_minimality(
        &self,
        s: &HankelSortSpec,
        r_mat: &[Vec<BigInt>],
        total_c: usize,
        o_mat: &[Vec<BigInt>],
        total_r: usize,
        limits: &ShigureLimits,
    ) -> Result<(HankelSortMinimalityEntry, bool, Self::ReachCache), SilenceReason> {
        let r_snf = snf_verified(r_mat, s.state_dim, total_c, limits)?;
        let (r_rank, r_torsion, r_surj) = match &r_snf {
            None => (0, Vec::new(), s.state_dim == 0),
            Some(snf) => (
                snf.rank,
                snf.cokernel_torsion
                    .iter()
                    .map(ToString::to_string)
                    .collect(),
                snf.rank == s.state_dim && snf.diagonals.iter().all(BigInt::is_one),
            ),
        };
        let o_snf = snf_verified(o_mat, total_r, s.state_dim, limits)?;
        let (o_rank, o_torsion, o_inj, o_dual_surj) = match &o_snf {
            None => (0, Vec::new(), s.state_dim == 0, s.state_dim == 0),
            Some(snf) => (
                snf.rank,
                snf.cokernel_torsion
                    .iter()
                    .map(ToString::to_string)
                    .collect(),
                snf.rank == s.state_dim,
                snf.rank == s.state_dim && snf.diagonals.iter().all(BigInt::is_one),
            ),
        };
        let entry = HankelSortMinimalityEntry {
            sort: s.name.clone(),
            state_dim: s.state_dim,
            reachability_rank: r_rank,
            reachability_surjective: r_surj,
            reachability_cokernel_torsion: r_torsion,
            observability_rank: o_rank,
            observability_injective: o_inj,
            dual_observability_surjective: o_dual_surj,
            observability_cokernel_torsion: o_torsion,
        };
        Ok((entry, r_surj && o_dual_surj, r_snf))
    }

    fn decompose_hankel_sort(
        &self,
        s: &HankelSortSpec,
        h_s: &[Vec<BigInt>],
        total_r: usize,
        total_c: usize,
        limits: &ShigureLimits,
    ) -> Result<SortDecompOutcome<BigInt, Self::SortExtra>, SilenceReason> {
        let z = &self.zero;
        let snf_opt = snf_verified(h_s, total_r, total_c, limits)?;
        let (rank, diags_str, all_unit, u1, u2, v1, v2) = match snf_opt {
            None => (
                0,
                Vec::new(),
                true,
                mat_zero(0, total_r, z),
                mat_id(total_r, z),
                mat_zero(total_c, 0, z),
                mat_id(total_c, z),
            ),
            Some(snf) => {
                let all_unit = snf.diagonals.iter().all(BigInt::is_one);
                let diags: Vec<String> = snf.diagonals.iter().map(ToString::to_string).collect();
                let u1 = snf.u.iter().take(s.state_dim).cloned().collect();
                let u2 = snf.u.iter().skip(s.state_dim).cloned().collect();
                let v1 = snf
                    .v
                    .iter()
                    .map(|row| row.iter().take(s.state_dim).cloned().collect())
                    .collect();
                let mut v2 = mat_zero(total_c, snf.kernel_basis.len(), z);
                for (k, col) in snf.kernel_basis.iter().enumerate() {
                    for (r, val) in col.iter().enumerate() {
                        v2[r][k] = val.clone();
                    }
                }
                (snf.rank, diags, all_unit, u1, u2, v1, v2)
            }
        };

        if rank != s.state_dim || !all_unit {
            return Ok(SortDecompOutcome::Failed {
                failure_msg: format!(
                    "sort `{}` SNF rank={rank}, expected={}, diagonals=[{}]",
                    s.name,
                    s.state_dim,
                    diags_str.join(", ")
                ),
                rank,
                snf_diagonals: diags_str,
            });
        }
        Ok(SortDecompOutcome::Ok {
            snf_diagonals: diags_str,
            u1,
            v2_kernel: v2,
            extra: ZSortExtra { u2, v1 },
        })
    }

    fn check_im_and_extract_op(
        &self,
        op: &HankelOpSpec,
        ds: &SortDecompEntry<BigInt, Self::SortExtra>,
        dt: &SortDecompEntry<BigInt, Self::SortExtra>,
        h_e: &[Vec<BigInt>],
        limits: &ShigureLimits,
        cond2_failures: &mut Vec<String>,
    ) -> Result<Vec<Vec<BigInt>>, SilenceReason> {
        let z = &self.zero;
        let coker_prod = h_mat_mul(&dt.extra.u2, h_e, ds.total_c, z, limits)?;
        if !mat_is_zero(&coker_prod) {
            cond2_failures.push(format!(
                "op `{}` violates im H_e <= im H_{}",
                op.name, op.dst
            ));
        }
        let u1_he = h_mat_mul(&dt.u1, h_e, ds.total_c, z, limits)?;
        h_mat_mul(&u1_he, &ds.extra.v1, ds.state_dim, z, limits)
    }

    fn extract_output_matrix(
        &self,
        s: &HankelSortSpec,
        d: &SortDecompEntry<BigInt, Self::SortExtra>,
        limits: &ShigureLimits,
    ) -> Result<Vec<Vec<BigInt>>, SilenceReason> {
        let basis_im = h_mat_mul(&d.h_s, &d.extra.v1, s.state_dim, &self.zero, limits)?;
        Ok(basis_im.into_iter().take(s.output_dim).collect())
    }

    fn build_sort_isomorphism(
        &self,
        s: &HankelSortSpec,
        inputs: IsoReachInputs<'_, BigInt, Self::ReachCache>,
        limits: &ShigureLimits,
    ) -> Result<SortIsoResult<BigInt>, SilenceReason> {
        let z = &self.zero;
        let n_s = s.state_dim;
        let l_pinv =
            right_inverse_from_r_snf(inputs.left_cache.as_ref(), n_s, inputs.total_c, z, limits)?;
        let r_pinv =
            right_inverse_from_r_snf(inputs.right_cache.as_ref(), n_s, inputs.total_c, z, limits)?;
        let phi_s = h_mat_mul(inputs.r_r, &l_pinv, n_s, z, limits)?;
        let phi_inv_s = h_mat_mul(inputs.r_l, &r_pinv, n_s, z, limits)?;
        Ok(SortIsoResult {
            phi: phi_s,
            phi_inv: phi_inv_s,
            ok: true,
        })
    }
}
