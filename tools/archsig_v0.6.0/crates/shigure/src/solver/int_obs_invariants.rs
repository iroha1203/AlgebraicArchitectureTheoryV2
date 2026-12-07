//! 付録 C §C.6–C.7（離散 Hodge–Laplacian スペクトル行列式・調和レギュレータ・整数周期と下界）の厳密計算核。

use super::int_obs_math::{
    charpoly_faddeev_leverrier, dot_z, gram_det_z, invert_unimodular_z,
    lemma_c4_eliminate_and_project, mat_mul_z, mat_vec_z, norm_sq_z, transpose_z, zero_mat_z,
};
use crate::limits::ShigureLimitsExt;
use super::open_repair::map_algebra_err;
use crate::ShigureLimits;
use crate::algebra::scalar::{Rat, RingCoeff};
use crate::algebra::snf::SnfFactorizationZ;
use crate::ir::result::SilenceReason;
use crate::ir::result::int_obs::{IntObsPeriodBoundDetail, LaplacianDegreeInvariant};
use num_bigint::BigInt;
use num_traits::{One, Zero};
use std::collections::BTreeMap;

fn diff_matrix(
    dims: &[usize],
    diffs: &BTreeMap<usize, Vec<Vec<BigInt>>>,
    k: usize,
) -> Vec<Vec<BigInt>> {
    if k + 1 >= dims.len() {
        return zero_mat_z(0, dims[k]);
    }
    diffs
        .get(&k)
        .cloned()
        .unwrap_or_else(|| zero_mat_z(dims[k + 1], dims[k]))
}

fn mat_add_z(
    a: &[Vec<BigInt>],
    b: &[Vec<BigInt>],
    limits: &ShigureLimits,
) -> Result<Vec<Vec<BigInt>>, SilenceReason> {
    let mut out = a.to_vec();
    for (out_row, b_row) in out.iter_mut().zip(b.iter()) {
        for (cell, bv) in out_row.iter_mut().zip(b_row.iter()) {
            *cell += bv;
            super::int_obs_math::check_z(cell, limits, "laplacian mat_add")?;
        }
    }
    Ok(out)
}

fn rat_pow_signed(base: &Rat, exp_positive_sign: bool, exp_abs: u32) -> Result<Rat, SilenceReason> {
    let mut p = Rat::one();
    for _ in 0..exp_abs {
        p = p.mul_ref(base);
    }
    if exp_positive_sign {
        Ok(p)
    } else {
        p.inv()
            .ok_or_else(|| SilenceReason::FiniteEnumerationOutOfScope {
                detail: "zero rational base in alternating product negative exponent".to_owned(),
            })
    }
}

struct DegreeComputation {
    invariant: LaplacianDegreeInvariant,
    eta_k: BigInt,
    r_k_sq: Rat,
    vol_zk_sq: BigInt,
    t_k: BigInt,
    det_prime_lap: BigInt,
}

fn compute_single_degree(
    k: usize,
    dims: &[usize],
    diffs: &BTreeMap<usize, Vec<Vec<BigInt>>>,
    prev_eta: &BigInt,
    prev_vol_z_sq: &BigInt,
    limits: &ShigureLimits,
) -> Result<DegreeComputation, SilenceReason> {
    let dim_k = dims[k];
    let d_out = diff_matrix(dims, diffs, k);
    let d_out_t = transpose_z(&d_out, dim_k);
    let d_out_td_out = mat_mul_z(&d_out_t, &d_out, dim_k, limits, "d_k^T d_k")?;
    let eta_faddeev = charpoly_faddeev_leverrier(&d_out_td_out, limits)?;
    let eta_k = eta_faddeev.det_prime.clone();

    let d_prev = if k == 0 {
        zero_mat_z(dim_k, 0)
    } else {
        diff_matrix(dims, diffs, k - 1)
    };
    let prev_dim = if k == 0 { 0 } else { dims[k - 1] };
    let d_prev_t = transpose_z(&d_prev, prev_dim);
    let d_prev_d_prev_t = mat_mul_z(&d_prev, &d_prev_t, dim_k, limits, "d_{k-1} d_{k-1}^T")?;

    let lap_k = mat_add_z(&d_prev_d_prev_t, &d_out_td_out, limits)?;
    let lap_faddeev = charpoly_faddeev_leverrier(&lap_k, limits)?;
    let det_prime_lap = lap_faddeev.det_prime.clone();
    let expected_lap = prev_eta * &eta_k;
    let product_formula_verified = lap_faddeev.cayley_hamilton_verified
        && eta_faddeev.cayley_hamilton_verified
        && det_prime_lap == expected_lap;

    let snf_out =
        SnfFactorizationZ::compute_with_limits(&d_out, dim_k, limits).map_err(map_algebra_err)?;
    let vol_zk_sq = gram_det_z(&snf_out.kernel_basis, limits, "vol(Z^k)^2")?;

    let snf_prev = SnfFactorizationZ::compute_with_limits(&d_prev, prev_dim, limits)
        .map_err(map_algebra_err)?;
    let u_inv = invert_unimodular_z(&snf_prev.u, limits)?;
    let b_sat_cols: Vec<Vec<BigInt>> = (0..snf_prev.rank)
        .map(|col| u_inv.iter().map(|row| row[col].clone()).collect())
        .collect();
    let b_k_sq = gram_det_z(&b_sat_cols, limits, "vol(B_sat^k)^2")?;

    let mut t_k = BigInt::one();
    for d in &snf_prev.cokernel_torsion {
        t_k *= d;
        super::int_obs_math::check_z(&t_k, limits, "torsion_order")?;
    }

    let r_k_sq = Rat::new(vol_zk_sq.clone(), b_k_sq.clone()).ok_or_else(|| {
        SilenceReason::FiniteEnumerationOutOfScope {
            detail: "zero b_k_sq in harmonic_regulator_sq".to_owned(),
        }
    })?;
    limits
        .check_rat_bits(&r_k_sq, "harmonic_regulator_sq")
        .map_err(map_algebra_err)?;

    let g_k_divisibility_verified = if k == 0 {
        None
    } else {
        let t_sq = &t_k * &t_k;
        let g_expected = &t_sq * &b_k_sq * prev_vol_z_sq;
        let div_ok = !t_sq.is_zero() && (prev_eta % &t_sq).is_zero();
        Some(*prev_eta == g_expected && div_ok)
    };

    let invariant = LaplacianDegreeInvariant {
        degree: k,
        dim: dim_k,
        rank_out: snf_out.rank,
        eta_k: eta_k.to_string(),
        laplacian_det_prime: det_prime_lap.to_string(),
        product_formula_verified,
        torsion_invariants: snf_prev
            .cokernel_torsion
            .iter()
            .map(ToString::to_string)
            .collect(),
        torsion_order: t_k.to_string(),
        harmonic_regulator_sq: Some(r_k_sq.to_string()),
        g_k_divisibility_verified,
    };

    Ok(DegreeComputation {
        invariant,
        eta_k,
        r_k_sq,
        vol_zk_sq,
        t_k,
        det_prime_lap,
    })
}

fn canonical_dual_cycle_basis(
    dims: &[usize],
    diffs: &BTreeMap<usize, Vec<Vec<BigInt>>>,
    degree: usize,
    user_basis: Option<&[Vec<BigInt>]>,
    limits: &ShigureLimits,
) -> Result<(Vec<Vec<BigInt>>, usize, bool), SilenceReason> {
    let dim_n = dims[degree];
    let prev_dim = if degree == 0 { 0 } else { dims[degree - 1] };
    let d_prev = if degree == 0 {
        zero_mat_z(dim_n, 0)
    } else {
        diff_matrix(dims, diffs, degree - 1)
    };
    // ∂_n = (d^{n-1})^T : Z^{dim_n} -> Z^{prev_dim}
    let del_n = transpose_z(&d_prev, prev_dim);
    let snf_del_n =
        SnfFactorizationZ::compute_with_limits(&del_n, dim_n, limits).map_err(map_algebra_err)?;
    let w_cols = &snf_del_n.kernel_basis; // s = dim Z_n^v
    let s = w_cols.len();
    let v_inv = invert_unimodular_z(&snf_del_n.v, limits)?;

    // ∂_{n+1} = (d^n)^T : Z^{next_dim} -> Z^{dim_n}
    let next_dim = if degree + 1 < dims.len() {
        dims[degree + 1]
    } else {
        0
    };
    let d_n = diff_matrix(dims, diffs, degree);
    let del_next = transpose_z(&d_n, dim_n);
    // Express each col of del_next in w_cols (last s rows of v_inv * del_next)
    let del_next_in_v = mat_mul_z(&v_inv, &del_next, next_dim, limits, "del_next_in_v")?;
    let b_mat = del_next_in_v[snf_del_n.rank..].to_vec();
    let snf_b = SnfFactorizationZ::compute_with_limits(&b_mat, next_dim, limits)
        .map_err(map_algebra_err)?;
    let q = snf_b.rank;
    let beta = s - q;
    let u_b_inv = invert_unimodular_z(&snf_b.u, limits)?;

    if let Some(supplied) = user_basis {
        if supplied.len() != beta {
            return Err(SilenceReason::ApplicabilityConditionNotMet {
                condition: "prop_c9_cycle_basis_size".to_owned(),
                detail: format!(
                    "supplied cycle_basis count {} != Betti number beta_{degree}={beta}",
                    supplied.len()
                ),
            });
        }
        for (idx, c) in supplied.iter().enumerate() {
            let check = mat_vec_z(&del_n, c, limits, "supplied cycle check")?;
            if check.iter().any(|x| !x.is_zero()) {
                return Err(SilenceReason::ApplicabilityConditionNotMet {
                    condition: "prop_c9_dual_cycle".to_owned(),
                    detail: format!("supplied cycle_basis[{idx}] is not a dual cycle"),
                });
            }
        }
        if beta > 0 {
            let supplied_cols = transpose_z(supplied, dim_n);
            let in_v = mat_mul_z(&v_inv, &supplied_cols, supplied.len(), limits, "in_v")?;
            let in_w = in_v[snf_del_n.rank..].to_vec();
            let in_ub = mat_mul_z(&snf_b.u, &in_w, supplied.len(), limits, "in_ub")?;
            let proj = in_ub[q..].to_vec();
            let proj_snf = SnfFactorizationZ::compute_with_limits(&proj, supplied.len(), limits)
                .map_err(map_algebra_err)?;
            let generates_z =
                proj_snf.rank == beta && proj_snf.diagonals.iter().all(BigInt::is_one);
            if !generates_z {
                return Err(SilenceReason::ApplicabilityConditionNotMet {
                    condition: "prop_c9_cycle_basis_generators".to_owned(),
                    detail: "supplied cycle_basis does not generate H_n(C^v)/Tor over Z".to_owned(),
                });
            }
        }
        return Ok((supplied.to_vec(), beta, true));
    }

    // Canonical basis: W * (columns q..s of u_b_inv)
    let w_cols_mat = if s == 0 {
        zero_mat_z(dim_n, 0)
    } else {
        transpose_z(w_cols, dim_n)
    };
    let tail_cols: Vec<Vec<BigInt>> = u_b_inv.iter().map(|row| row[q..].to_vec()).collect();
    let basis_mat = mat_mul_z(&w_cols_mat, &tail_cols, beta, limits, "canonical cycles")?;
    let cycles = transpose_z(&basis_mat, beta);
    let all_cycles = cycles.iter().all(|c| {
        mat_vec_z(&del_n, c, limits, "verify canonical cycle")
            .is_ok_and(|v| v.iter().all(BigInt::is_zero))
    });
    Ok((cycles, beta, all_cycles))
}

/// 付録 C §C.6–C.7 の全次数調和不変量と命題 C.9 の整数周期下界を計算・検算する。
pub(super) fn compute_period_bound_and_invariants(
    dims: &[usize],
    diffs: &BTreeMap<usize, Vec<Vec<BigInt>>>,
    degree: usize,
    cocycle: Option<&[BigInt]>,
    user_cycle_basis: Option<&[Vec<BigInt>]>,
    limits: &ShigureLimits,
) -> Result<IntObsPeriodBoundDetail, SilenceReason> {
    let mut prev_eta = BigInt::one();
    let mut prev_vol_z_sq = BigInt::one();
    let mut degree_invariants = Vec::with_capacity(dims.len());
    let mut lhs = Rat::one();
    let mut rhs = Rat::one();
    let mut target_torsion_strs = Vec::new();
    let mut target_torsion_order = "1".to_owned();

    for k in 0..dims.len() {
        let comp = compute_single_degree(k, dims, diffs, &prev_eta, &prev_vol_z_sq, limits)?;
        let exp_lhs_pos = k % 2 == 1; // (-1)^{k+1}
        if k > 0 {
            let det_r = Rat::from_int(comp.det_prime_lap.clone());
            lhs = lhs.mul_ref(&rat_pow_signed(&det_r, exp_lhs_pos, k as u32)?);
        }
        rhs = rhs.mul_ref(&rat_pow_signed(&comp.r_k_sq, k.is_multiple_of(2), 1)?);
        if k >= 1 {
            let t_sq = Rat::from_int(&comp.t_k * &comp.t_k);
            rhs = rhs.mul_ref(&rat_pow_signed(&t_sq, (k - 1).is_multiple_of(2), 1)?);
        }
        if k == degree {
            target_torsion_strs = comp.invariant.torsion_invariants.clone();
            target_torsion_order = comp.invariant.torsion_order.clone();
        }
        prev_eta = comp.eta_k;
        prev_vol_z_sq = comp.vol_zk_sq;
        degree_invariants.push(comp.invariant);
    }
    let alternating_product_verified = lhs == rhs;

    let (cycles, betti_number, cycles_verified) =
        canonical_dual_cycle_basis(dims, diffs, degree, user_cycle_basis, limits)?;
    let max_cycle_norm_sq = cycles
        .iter()
        .map(|c| norm_sq_z(c))
        .max()
        .unwrap_or_else(BigInt::zero);
    let period_lower_bound_sq = if !max_cycle_norm_sq.is_zero() {
        Rat::new(BigInt::one(), max_cycle_norm_sq.clone())
    } else {
        None
    };

    let mut harmonic_norm_sq_str = None;
    let mut cocycle_pairings = Vec::new();
    let mut lower_bound_satisfied = None;
    let mut proj_verified = true;

    if let Some(z) = cocycle {
        let prev_dim = if degree == 0 { 0 } else { dims[degree - 1] };
        let a_prev = if degree == 0 {
            zero_mat_z(dims[degree], 0)
        } else {
            diff_matrix(dims, diffs, degree - 1)
        };
        let proj = lemma_c4_eliminate_and_project(&a_prev, prev_dim, z, limits)?;
        proj_verified = proj.projection_verified;
        harmonic_norm_sq_str = Some(proj.harmonic_norm_sq.to_string());
        for c in &cycles {
            cocycle_pairings.push(dot_z(z, c).to_string());
        }
        let sat = if proj.harmonic_norm_sq.coeff_is_zero() {
            true
        } else if let Some(lb) = &period_lower_bound_sq {
            proj.harmonic_norm_sq >= *lb
        } else {
            false
        };
        lower_bound_satisfied = Some(sat);
    }

    let all_deg_ok = degree_invariants
        .iter()
        .all(|d| d.product_formula_verified && d.g_k_divisibility_verified.unwrap_or(true));

    Ok(IntObsPeriodBoundDetail {
        degree,
        betti_number,
        torsion_invariants: target_torsion_strs,
        torsion_order: target_torsion_order,
        cycle_basis: cycles
            .iter()
            .map(|c| c.iter().map(ToString::to_string).collect())
            .collect(),
        max_cycle_norm_sq: max_cycle_norm_sq.to_string(),
        period_lower_bound_sq: period_lower_bound_sq.map(|r| r.to_string()),
        harmonic_norm_sq: harmonic_norm_sq_str,
        cocycle_pairings,
        lower_bound_satisfied,
        alternating_product_lhs: lhs.to_string(),
        alternating_product_rhs: rhs.to_string(),
        alternating_product_verified,
        degree_invariants,
        reeval_verified: all_deg_ok
            && alternating_product_verified
            && cycles_verified
            && proj_verified,
    })
}
