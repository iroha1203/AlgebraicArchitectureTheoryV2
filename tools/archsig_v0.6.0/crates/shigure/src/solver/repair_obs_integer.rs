//! AAT 第21章 §21.11–21.12 整数アフィン修復の観測十分性・剰余障害・反証対ソルバ
//! （定理 21.23, 補題 21.24, 定理 21.25, 例 21.26）。

use crate::algebra::cochain::mat_vec;
use crate::algebra::scalar::{Rat, RingCoeff};
use crate::algebra::snf::SnfFactorizationZ;
use crate::ir::provenance::MathClause;
use crate::ir::repair_obs::{IntegerQueryKind, IntegerQuerySpec, IntegerSufficiencySpec};
use crate::ir::result::{ApplicabilityCheck, SilenceReason};
use crate::ir::result::repair_obs::{IntegerRefutationPair, IntegerSufficiencyResult};
use crate::solver::preservation::map_algebra_silence;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Zero};

pub(super) fn solve_integer_sufficiency(
    spec: &IntegerSufficiencySpec,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<IntegerSufficiencyResult, SilenceReason> {
    let q_rows = spec.d_matrix.len();
    let p_cols = spec.num_repair_vars;
    let n_cols = spec.num_input_vars;

    // 1. D の SNF 分解と余核分解 \Gamma_D
    let (snf_d, snf_verified) = if q_rows == 0 {
        (
            SnfFactorizationZ {
                rows: 0,
                cols: p_cols,
                u: vec![],
                v: identity_z(p_cols),
                diagonals: vec![],
                rank: 0,
                kernel_basis: identity_z(p_cols),
                cokernel_torsion: vec![],
                cokernel_free_rank: 0,
                umv_verified: true,
                unimodular_verified: true,
                divisibility_verified: true,
            },
            true,
        )
    } else {
        let snf =
            SnfFactorizationZ::compute(&spec.d_matrix, p_cols).map_err(map_algebra_silence)?;
        let ok = snf.umv_verified && snf.unimodular_verified && snf.divisibility_verified;
        (snf, ok)
    };

    // 2. 格子 N = im(T) と基準点 v_0
    let v0 = spec
        .v0
        .clone()
        .unwrap_or_else(|| vec![BigInt::zero(); n_cols]);
    let t_mat = spec
        .lattice_generators
        .clone()
        .unwrap_or_else(|| identity_z(n_cols));
    let k_cols = t_mat.first().map_or(0, Vec::len);

    // 3. 入力族全体で自由成分 (U(b0 + Bv0))_{i>r} == 0 かつ (UBT)_{i>r} == 0 か判定
    let bt_mat = mat_mul_z(&spec.b_matrix, &t_mat, k_cols);
    let b_v0 = mat_vec(&spec.b_matrix, &v0, &BigInt::zero());
    let rhs0: Vec<BigInt> = spec.b0.iter().zip(&b_v0).map(|(a, b)| a + b).collect();
    let u_rhs0 = if q_rows == 0 {
        vec![]
    } else {
        mat_vec(&snf_d.u, &rhs0, &BigInt::zero())
    };
    let u_bt = if q_rows == 0 {
        vec![]
    } else {
        mat_mul_z(&snf_d.u, &bt_mat, k_cols)
    };
    let free_vanishes_rhs = u_rhs0.iter().skip(snf_d.rank).all(BigInt::is_zero);
    let free_vanishes_lat = u_bt
        .iter()
        .skip(snf_d.rank)
        .all(|row| row.iter().all(BigInt::is_zero));
    let free_obstruction_vanishes_on_family = free_vanishes_rhs && free_vanishes_lat;

    let mut sufficient_residue_readouts = Vec::new();
    if free_obstruction_vanishes_on_family {
        for (i, d_i) in snf_d.diagonals.iter().enumerate() {
            if *d_i > BigInt::one() {
                sufficient_residue_readouts.push(format!("(U(b0+Bv))[{i}] mod {d_i}"));
            }
        }
    }

    let snf_diagonals: Vec<String> = snf_d.diagonals.iter().map(ToString::to_string).collect();
    let cokernel_torsion: Vec<String> = snf_d
        .cokernel_torsion
        .iter()
        .map(ToString::to_string)
        .collect();

    if spec.empty_family {
        checks.push(ApplicabilityCheck::passed(
            "integer_snf_verified",
            MathClause::AatCh21Lem21Dot24,
        ));
        return Ok(IntegerSufficiencyResult {
            empty_family: true,
            all_unsolvable: false,
            snf_diagonals,
            cokernel_torsion,
            cokernel_free_rank: snf_d.cokernel_free_rank,
            free_obstruction_vanishes_on_family,
            finite_residue_sufficient_for_decidability: free_obstruction_vanishes_on_family,
            sufficient_residue_readouts,
            solvable_base_v_star: None,
            solvable_base_h_star: None,
            decidability_sufficient: true,
            decidability_optimal_cost: Some("0".to_owned()),
            decidability_minimal_sets: vec![vec![]],
            decidability_refutation: None,
            concrete_output_sufficient: true,
            concrete_output_optimal_cost: Some("0".to_owned()),
            concrete_output_minimal_sets: vec![vec![]],
            concrete_output_refutation: None,
            snf_verified,
        });
    }

    // 4. 可解な基準入力 v_* の存在判定: [D | -BT] (h; z) = b0 + B v0
    let (v_star, h_star, all_unsolvable) = if q_rows == 0 {
        (Some(v0.clone()), Some(vec![BigInt::zero(); p_cols]), false)
    } else {
        let mut aug = vec![vec![BigInt::zero(); p_cols + k_cols]; q_rows];
        for r in 0..q_rows {
            aug[r][..p_cols].clone_from_slice(&spec.d_matrix[r]);
            for (dst, val) in aug[r][p_cols..].iter_mut().zip(&bt_mat[r]) {
                *dst = -val;
            }
        }
        let snf_aug =
            SnfFactorizationZ::compute(&aug, p_cols + k_cols).map_err(map_algebra_silence)?;
        let sol = snf_aug
            .solve_rhs(&aug, &rhs0)
            .map_err(map_algebra_silence)?;
        if !sol.solvable {
            (None, None, true)
        } else {
            let hz = sol.particular.expect("solvable yields particular");
            let h_vec = hz[..p_cols].to_vec();
            let z_vec = &hz[p_cols..];
            let tz = mat_vec(&t_mat, z_vec, &BigInt::zero());
            let v_vec: Vec<BigInt> = v0.iter().zip(&tz).map(|(a, b)| a + b).collect();
            let lhs_check = mat_vec(&spec.d_matrix, &h_vec, &BigInt::zero());
            let bv_check = mat_vec(&spec.b_matrix, &v_vec, &BigInt::zero());
            let rhs_check: Vec<BigInt> =
                spec.b0.iter().zip(&bv_check).map(|(a, b)| a + b).collect();
            if lhs_check != rhs_check {
                return Err(SilenceReason::ApplicabilityConditionNotMet {
                    condition: "solvable_witness_reeval".to_owned(),
                    detail: "SNF particular solution failed D*h == b0 + B*v check".to_owned(),
                });
            }
            (Some(v_vec), Some(h_vec), false)
        }
    };

    if all_unsolvable {
        checks.push(ApplicabilityCheck::passed(
            "integer_snf_verified",
            MathClause::AatCh21Thm21Dot25,
        ));
        return Ok(IntegerSufficiencyResult {
            empty_family: false,
            all_unsolvable: true,
            snf_diagonals,
            cokernel_torsion,
            cokernel_free_rank: snf_d.cokernel_free_rank,
            free_obstruction_vanishes_on_family,
            finite_residue_sufficient_for_decidability: free_obstruction_vanishes_on_family,
            sufficient_residue_readouts,
            solvable_base_v_star: None,
            solvable_base_h_star: None,
            decidability_sufficient: true,
            decidability_optimal_cost: Some("0".to_owned()),
            decidability_minimal_sets: vec![vec![]],
            decidability_refutation: None,
            concrete_output_sufficient: true,
            concrete_output_optimal_cost: Some("0".to_owned()),
            concrete_output_minimal_sets: vec![vec![]],
            concrete_output_refutation: None,
            snf_verified,
        });
    }

    let v_star_vec = v_star.expect("non-unsolvable has v_star");
    let h_star_vec = h_star.expect("non-unsolvable has h_star");

    // 5. 全問い合わせ集合 J_0 に対する M_{J_0} 検査と反証対構成
    let n_q = spec.queries.len();
    let limits = crate::limits::active_limits();
    if n_q > limits.max_obs_indices {
        let reason = SilenceReason::ResourceLimitExceeded {
            limit_name: "max_obs_indices".to_owned(),
            limit: limits.max_obs_indices as u64,
            observed: n_q as u64,
            detail: format!(
                "integer sufficiency query count {n_q} exceeds limit ({})",
                limits.max_obs_indices
            ),
        };
        checks.push(ApplicabilityCheck::failed(
            "integer_queries_within_limit",
            MathClause::AatCh21Thm21Dot25,
            reason.code(),
        ));
        return Err(reason);
    }
    if n_q > u64::BITS as usize {
        return Err(SilenceReason::FiniteEnumerationOutOfScope {
            detail: format!("integer query count {n_q} exceeds 64-bit mask"),
        });
    }

    let all_mask = if n_q == 0 {
        0
    } else {
        u64::MAX >> (u64::BITS as usize - n_q)
    };
    let full_check = evaluate_subset_mask(all_mask, spec, &snf_d, &t_mat, k_cols, &v_star_vec)?;

    let (dec_sufficient, dec_opt_cost, dec_min_sets, dec_refutation) = if full_check.decidable {
        let (cost, sets) =
            find_minimal_sufficient_subsets_z(spec, &snf_d, &t_mat, k_cols, &v_star_vec, true)?;
        (true, Some(cost.to_string()), sets, None)
    } else {
        (false, None, Vec::new(), full_check.dec_refutation)
    };

    let (conc_sufficient, conc_opt_cost, conc_min_sets, conc_refutation) = if full_check.concrete {
        let (cost, sets) =
            find_minimal_sufficient_subsets_z(spec, &snf_d, &t_mat, k_cols, &v_star_vec, false)?;
        (true, Some(cost.to_string()), sets, None)
    } else {
        (false, None, Vec::new(), full_check.conc_refutation)
    };

    checks.push(ApplicabilityCheck::passed(
        "integer_snf_verified",
        MathClause::AatCh21Thm21Dot25,
    ));
    Ok(IntegerSufficiencyResult {
        empty_family: false,
        all_unsolvable: false,
        snf_diagonals,
        cokernel_torsion,
        cokernel_free_rank: snf_d.cokernel_free_rank,
        free_obstruction_vanishes_on_family,
        finite_residue_sufficient_for_decidability: free_obstruction_vanishes_on_family,
        sufficient_residue_readouts,
        solvable_base_v_star: Some(v_star_vec.iter().map(ToString::to_string).collect()),
        solvable_base_h_star: Some(h_star_vec.iter().map(ToString::to_string).collect()),
        decidability_sufficient: dec_sufficient,
        decidability_optimal_cost: dec_opt_cost,
        decidability_minimal_sets: dec_min_sets,
        decidability_refutation: dec_refutation,
        concrete_output_sufficient: conc_sufficient,
        concrete_output_optimal_cost: conc_opt_cost,
        concrete_output_minimal_sets: conc_min_sets,
        concrete_output_refutation: conc_refutation,
        snf_verified,
    })
}

struct SubsetEvalZ {
    decidable: bool,
    concrete: bool,
    dec_refutation: Option<IntegerRefutationPair>,
    conc_refutation: Option<IntegerRefutationPair>,
}

/// 補助変数線形化（定理 21.25: $az - dw = 0$）を用いて $M_J = N \cap \ker O_J$ の生成元を計算する。
pub(super) fn compute_kernel_generators_z(
    queries: &[IntegerQuerySpec],
    mask: u64,
    t_mat: &[Vec<BigInt>],
    k_cols: usize,
) -> Result<Vec<Vec<BigInt>>, SilenceReason> {
    if k_cols == 0 {
        return Ok(Vec::new());
    }
    let selected: Vec<&IntegerQuerySpec> = queries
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
        .filter(|q| matches!(q.kind, IntegerQueryKind::Residue { .. }))
        .count();
    let total_cols = k_cols + aux_count;
    let mut mat = vec![vec![BigInt::zero(); total_cols]; selected.len()];
    let mut aux_idx = 0usize;
    for (row_idx, q) in selected.iter().enumerate() {
        let coeffs = match &q.kind {
            IntegerQueryKind::Linear { coeffs } => coeffs,
            IntegerQueryKind::Residue { coeffs, modulus } => {
                mat[row_idx][k_cols + aux_idx] = -modulus;
                aux_idx += 1;
                coeffs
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
    let mut gens = Vec::with_capacity(snf.kernel_basis.len());
    for k_vec in &snf.kernel_basis {
        let z_part = &k_vec[..k_cols];
        let n_vec = mat_vec(t_mat, z_part, &BigInt::zero());
        if !n_vec.iter().all(BigInt::is_zero) {
            gens.push(n_vec);
        }
    }
    Ok(gens)
}

fn evaluate_subset_mask(
    mask: u64,
    spec: &IntegerSufficiencySpec,
    snf_d: &SnfFactorizationZ,
    t_mat: &[Vec<BigInt>],
    k_cols: usize,
    v_star: &[BigInt],
) -> Result<SubsetEvalZ, SilenceReason> {
    let gens = compute_kernel_generators_z(&spec.queries, mask, t_mat, k_cols)?;
    let mut dec_refutation = None;
    let mut conc_refutation = None;

    for n_vec in &gens {
        let bn = mat_vec(&spec.b_matrix, n_vec, &BigInt::zero());
        if dec_refutation.is_none() && !spec.d_matrix.is_empty() {
            let sol = snf_d
                .solve_rhs(&spec.d_matrix, &bn)
                .map_err(map_algebra_silence)?;
            if !sol.solvable {
                let obs_kind = if sol.divisor.is_some() {
                    "residue_obstruction"
                } else {
                    "free_obstruction"
                };
                let v_alt: Vec<BigInt> = v_star.iter().zip(n_vec).map(|(a, b)| a + b).collect();
                let (shared_obs, obs_equal) =
                    eval_and_compare_queries(&spec.queries, mask, v_star, &v_alt);
                let b_valt = mat_vec(&spec.b_matrix, &v_alt, &BigInt::zero());
                let rhs_alt: Vec<BigInt> =
                    spec.b0.iter().zip(&b_valt).map(|(a, b)| a + b).collect();
                let alt_sol = snf_d
                    .solve_rhs(&spec.d_matrix, &rhs_alt)
                    .map_err(map_algebra_silence)?;
                let reeval_verified = obs_equal && !alt_sol.solvable && alt_sol.reeval_verified;
                dec_refutation = Some(IntegerRefutationPair {
                    witness_v_star: v_star.iter().map(ToString::to_string).collect(),
                    witness_v_alt: v_alt.iter().map(ToString::to_string).collect(),
                    direction_n: n_vec.iter().map(ToString::to_string).collect(),
                    obstruction_kind: obs_kind.to_owned(),
                    shared_observation_values: shared_obs,
                    reeval_verified,
                });
            }
        }
        if conc_refutation.is_none() && !bn.iter().all(BigInt::is_zero) {
            let obs_kind = if spec.d_matrix.is_empty() {
                "concrete_output_differs"
            } else {
                let sol = snf_d
                    .solve_rhs(&spec.d_matrix, &bn)
                    .map_err(map_algebra_silence)?;
                if sol.solvable {
                    "concrete_output_differs_same_solvability"
                } else if sol.divisor.is_some() {
                    "residue_obstruction"
                } else {
                    "free_obstruction"
                }
            };
            let v_alt: Vec<BigInt> = v_star.iter().zip(n_vec).map(|(a, b)| a + b).collect();
            let (shared_obs, obs_equal) =
                eval_and_compare_queries(&spec.queries, mask, v_star, &v_alt);
            let bv_star = mat_vec(&spec.b_matrix, v_star, &BigInt::zero());
            let bv_alt = mat_vec(&spec.b_matrix, &v_alt, &BigInt::zero());
            let rhs_differs = bv_star != bv_alt;
            conc_refutation = Some(IntegerRefutationPair {
                witness_v_star: v_star.iter().map(ToString::to_string).collect(),
                witness_v_alt: v_alt.iter().map(ToString::to_string).collect(),
                direction_n: n_vec.iter().map(ToString::to_string).collect(),
                obstruction_kind: obs_kind.to_owned(),
                shared_observation_values: shared_obs,
                reeval_verified: obs_equal && rhs_differs,
            });
        }
        if dec_refutation.is_some() && conc_refutation.is_some() {
            break;
        }
    }

    Ok(SubsetEvalZ {
        decidable: dec_refutation.is_none(),
        concrete: conc_refutation.is_none(),
        dec_refutation,
        conc_refutation,
    })
}

fn eval_and_compare_queries(
    queries: &[IntegerQuerySpec],
    mask: u64,
    v_a: &[BigInt],
    v_b: &[BigInt],
) -> (Vec<(String, String)>, bool) {
    let mut vals = Vec::new();
    let mut all_eq = true;
    for (qi, q) in queries.iter().enumerate() {
        if (mask & (1u64 << qi)) == 0 {
            continue;
        }
        let (eq, text) = match &q.kind {
            IntegerQueryKind::Linear { coeffs } => {
                let da = dot_z(coeffs, v_a);
                let db = dot_z(coeffs, v_b);
                (da == db, da.to_string())
            }
            IntegerQueryKind::Residue { coeffs, modulus } => {
                let da = dot_z(coeffs, v_a).mod_floor(modulus);
                let db = dot_z(coeffs, v_b).mod_floor(modulus);
                (da == db, format!("{da} (mod {modulus})"))
            }
        };
        if !eq {
            all_eq = false;
        }
        vals.push((q.id.clone(), text));
    }
    (vals, all_eq)
}

fn find_minimal_sufficient_subsets_z(
    spec: &IntegerSufficiencySpec,
    snf_d: &SnfFactorizationZ,
    t_mat: &[Vec<BigInt>],
    k_cols: usize,
    v_star: &[BigInt],
    check_decidable: bool,
) -> Result<(Rat, Vec<Vec<String>>), SilenceReason> {
    let n_q = spec.queries.len();
    let limits = crate::limits::active_limits();

    let is_suf = |mask: u64| -> Result<bool, SilenceReason> {
        let ev = evaluate_subset_mask(mask, spec, snf_d, t_mat, k_cols, v_star)?;
        Ok(if check_decidable {
            ev.decidable
        } else {
            ev.concrete
        })
    };

    if is_suf(0)? {
        return Ok((Rat::zero(), vec![vec![]]));
    }

    let mut minimal_masks: Vec<u64> = Vec::new();
    let mut visited = 0usize;
    for size in 1..=n_q {
        let mut indices: Vec<usize> = (0..size).collect();
        loop {
            visited += 1;
            if visited & 63 == 0
                && let Some(sig) = crate::control::is_cancelled()
            {
                return Err(SilenceReason::ApplicabilityConditionNotMet {
                    condition: format!("cancelled:{}", sig.wire()),
                    detail: "integer sufficiency subset search interrupted".to_owned(),
                });
            }
            if visited > limits.max_subset_steps {
                return Err(SilenceReason::ResourceLimitExceeded {
                    limit_name: "max_subset_steps".to_owned(),
                    limit: limits.max_subset_steps as u64,
                    observed: visited as u64,
                    detail: format!(
                        "integer sufficiency subset search exceeded step limit ({})",
                        limits.max_subset_steps
                    ),
                });
            }
            let mut mask = 0u64;
            for &idx in &indices {
                mask |= 1u64 << idx;
            }
            if minimal_masks.iter().all(|&m| (mask & m) != m) && is_suf(mask)? {
                minimal_masks.push(mask);
            }
            if !next_comb(&mut indices, n_q) {
                break;
            }
        }
    }

    let mut best_cost: Option<Rat> = None;
    let mut best_sets: Vec<Vec<String>> = Vec::new();
    for mask in minimal_masks {
        let mut cost = Rat::zero();
        let mut ids = Vec::new();
        for (qi, q) in spec.queries.iter().enumerate() {
            if (mask & (1u64 << qi)) != 0 {
                let qc = q.cost.clone().unwrap_or_else(Rat::one);
                cost = cost.add_ref(&qc);
                ids.push(q.id.clone());
            }
        }
        match &best_cost {
            None => {
                best_cost = Some(cost);
                best_sets.push(ids);
            }
            Some(cur) if cost < *cur => {
                best_cost = Some(cost);
                best_sets.clear();
                best_sets.push(ids);
            }
            Some(cur) if cost == *cur => {
                best_sets.push(ids);
            }
            _ => {}
        }
    }
    Ok((best_cost.unwrap_or_else(Rat::zero), best_sets))
}

fn next_comb(indices: &mut [usize], n: usize) -> bool {
    let k = indices.len();
    for i in (0..k).rev() {
        if indices[i] < n - k + i {
            indices[i] += 1;
            for j in (i + 1)..k {
                indices[j] = indices[j - 1] + 1;
            }
            return true;
        }
    }
    false
}

fn identity_z(n: usize) -> Vec<Vec<BigInt>> {
    (0..n)
        .map(|i| {
            let mut row = vec![BigInt::zero(); n];
            row[i] = BigInt::one();
            row
        })
        .collect()
}

fn dot_z(a: &[BigInt], b: &[BigInt]) -> BigInt {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

pub(super) fn mat_mul_z(
    lhs: &[Vec<BigInt>],
    rhs: &[Vec<BigInt>],
    rhs_cols: usize,
) -> Vec<Vec<BigInt>> {
    let m = lhs.len();
    let mut out = vec![vec![BigInt::zero(); rhs_cols]; m];
    for i in 0..m {
        for (k, aik) in lhs[i].iter().enumerate() {
            if aik.is_zero() {
                continue;
            }
            for j in 0..rhs_cols {
                out[i][j] += aik * &rhs[k][j];
            }
        }
    }
    out
}
