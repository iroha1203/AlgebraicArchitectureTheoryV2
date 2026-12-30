//! 許可範囲（fixed / choose_within）評価と最小費用観測部分集合探索。

use super::backend::ParetoBackend;
use super::{EdgeData, EffectiveSystem, FaceData, build_effective_system};
use crate::algebra::cochain::{mat_mul, mat_vec};
use crate::algebra::hitting_set::next_comb;
use crate::algebra::scalar::{Rat, RingCoeff};
use crate::ir::repair_obs::{OverwriteParetoSpec, OverwriteQuerySpec};
use crate::ir::result::SilenceReason;
use std::collections::BTreeMap;

pub(super) struct FixedScopeEval {
    pub(super) all_unsolvable: bool,
    pub(super) sufficient: bool,
    pub(super) min_cost: Option<Rat>,
    pub(super) optimal_sets: Vec<Vec<String>>,
    pub(super) reeval_verified: bool,
}

pub(super) fn evaluate_fixed_overwrite_scope<B: ParetoBackend<C>, C: RingCoeff>(
    sys: &EffectiveSystem<C>,
    v0: &[C],
    t_mat: &[Vec<C>],
    k_cols: usize,
    _n: usize,
    spec: &OverwriteParetoSpec,
    zero: &C,
) -> Result<FixedScopeEval, SilenceReason> {
    if spec.empty_family {
        return Ok(FixedScopeEval {
            all_unsolvable: false,
            sufficient: true,
            min_cost: Some(Rat::zero()),
            optimal_sets: vec![vec![]],
            reeval_verified: true,
        });
    }
    // 可解な基準入力の存在判定: [D_K | -B^(K) T] (a; z) = b_K + B^(K) v0
    let solvable = if sys.total_rows == 0 {
        true
    } else {
        let bk_t = mat_mul(&sys.b_input, t_mat, k_cols, zero);
        let bv0 = mat_vec(&sys.b_input, v0, zero);
        let rhs: Vec<C> = sys
            .b_vec
            .iter()
            .zip(&bv0)
            .map(|(a, b)| a.add_ref(b))
            .collect();
        let mut aug = vec![vec![zero.zero_like(); sys.d_cols + k_cols]; sys.total_rows];
        for r in 0..sys.total_rows {
            aug[r][..sys.d_cols].clone_from_slice(&sys.d_mat[r]);
            for (dst, val) in aug[r][sys.d_cols..].iter_mut().zip(&bk_t[r]) {
                *dst = val.neg_ref();
            }
        }
        let sol = B::solve_system(&aug, &rhs, sys.d_cols + k_cols, zero)?;
        if let Some(az) = sol {
            let a_part = &az[..sys.d_cols];
            let z_part = &az[sys.d_cols..];
            let tz = mat_vec(t_mat, z_part, zero);
            let v_star: Vec<C> = v0.iter().zip(&tz).map(|(x, y)| x.add_ref(y)).collect();
            let lhs = mat_vec(&sys.d_mat, a_part, zero);
            let bv = mat_vec(&sys.b_input, &v_star, zero);
            let rhs_v: Vec<C> = sys
                .b_vec
                .iter()
                .zip(&bv)
                .map(|(x, y)| x.add_ref(y))
                .collect();
            if lhs != rhs_v {
                return Err(SilenceReason::ApplicabilityConditionNotMet {
                    condition: "overwrite_solvable_reeval".to_owned(),
                    detail: "particular overwrite failed D_K * a == b_K + B^(K) * v check"
                        .to_owned(),
                });
            }
            true
        } else {
            false
        }
    };

    if !solvable {
        return Ok(FixedScopeEval {
            all_unsolvable: true,
            sufficient: true,
            min_cost: Some(Rat::zero()),
            optimal_sets: vec![vec![]],
            reeval_verified: true,
        });
    }

    let is_suf = |mask: u64| -> Result<bool, SilenceReason> {
        let gens = B::query_kernel_generators(&spec.queries, mask, t_mat, k_cols, zero)?;
        Ok(gens.iter().all(|g| {
            mat_vec(&sys.b_input, g, zero)
                .iter()
                .all(RingCoeff::coeff_is_zero)
        }))
    };

    let subset = find_min_cost_subsets(&spec.queries, is_suf)?;
    Ok(FixedScopeEval {
        all_unsolvable: false,
        sufficient: subset.sufficient,
        min_cost: subset.min_cost,
        optimal_sets: subset.optimal_sets,
        reeval_verified: true,
    })
}

pub(super) struct ScopeEvalOutcome {
    pub(super) solv_mask: Vec<bool>,
    pub(super) solv_count: Option<usize>,
    pub(super) all_unsolvable: bool,
    pub(super) obs_sufficient: bool,
    pub(super) min_cost: Option<Rat>,
    pub(super) opt_sets: Vec<Vec<String>>,
    pub(super) reeval_ok: bool,
}

pub(super) fn evaluate_choose_within_scope<B: ParetoBackend<C>, C: RingCoeff>(
    scope_edge_indices: &[usize],
    edges: &[EdgeData<C>],
    faces: &[FaceData<C>],
    input_pts: &[Vec<C>],
    spec: &OverwriteParetoSpec,
    zero: &C,
) -> Result<ScopeEvalOutcome, SilenceReason> {
    let d = spec.nucleus_dim;
    let n = spec.input_dim;
    let limits = crate::limits::active_limits();
    if scope_edge_indices.len() > limits.max_obs_indices {
        return Err(SilenceReason::ResourceLimitExceeded {
            limit_name: "max_obs_indices".to_owned(),
            limit: limits.max_obs_indices as u64,
            observed: scope_edge_indices.len() as u64,
            detail: format!(
                "choose_within_scope subset enumeration over edges exceeds max_obs_indices ({})",
                limits.max_obs_indices
            ),
        });
    }
    if scope_edge_indices.len() > 20 {
        return Err(SilenceReason::FiniteEnumerationOutOfScope {
            detail: format!(
                "choose_within_scope edge count {} exceeds fixed subset cap (20)",
                scope_edge_indices.len()
            ),
        });
    }

    // 範囲 S 内の全部分集合 K \subseteq S の実効系を構成する。
    let num_k = 1usize << scope_edge_indices.len();
    let mut k_systems = Vec::with_capacity(num_k);
    for km in 0..num_k {
        if km & 63 == 0 {
            crate::control::check_cancelled_silence("repair_obs_pareto")?;
        }
        let mut k_indices = Vec::new();
        for (bit, &ei) in scope_edge_indices.iter().enumerate() {
            if (km & (1usize << bit)) != 0 {
                k_indices.push(ei);
            }
        }
        k_systems.push(build_effective_system(&k_indices, edges, faces, d, n, zero));
    }

    // 各入力点 v_u \in U が S で可解か（ある K \subseteq S で可解か）判定
    let mut solv_mask = vec![false; input_pts.len()];
    let mut rhs_table: Vec<Vec<Vec<C>>> = vec![vec![]; num_k];
    for (km, sys) in k_systems.iter().enumerate() {
        if km & 15 == 0 {
            crate::control::check_cancelled_silence("repair_obs_pareto")?;
        }
        for (ui, pt) in input_pts.iter().enumerate() {
            let bv = mat_vec(&sys.b_input, pt, zero);
            let rhs: Vec<C> = sys
                .b_vec
                .iter()
                .zip(&bv)
                .map(|(x, y)| x.add_ref(y))
                .collect();
            if sys.total_rows == 0 || B::solve_system(&sys.d_mat, &rhs, sys.d_cols, zero)?.is_some()
            {
                solv_mask[ui] = true;
            }
            rhs_table[km].push(rhs);
        }
    }

    let solv_count = solv_mask.iter().filter(|&&b| b).count();
    let all_unsolvable = !spec.empty_family && solv_count == 0;
    if spec.empty_family || all_unsolvable {
        return Ok(ScopeEvalOutcome {
            solv_mask,
            solv_count: Some(0),
            all_unsolvable: true,
            obs_sufficient: true,
            min_cost: Some(Rat::zero()),
            opt_sets: vec![vec![]],
            reeval_ok: all_unsolvable,
        });
    }

    // 各入力点上の全問い合わせ結果表を先に計算
    let mut q_vals: Vec<Vec<String>> = vec![vec![]; spec.queries.len()];
    for (qi, q) in spec.queries.iter().enumerate() {
        for pt in input_pts {
            q_vals[qi].push(B::eval_query(q, pt, zero)?);
        }
    }

    let mut reeval_all_ok = true;
    let is_suf = |mask: u64| -> Result<bool, SilenceReason> {
        let mut fibers: BTreeMap<Vec<&str>, Vec<usize>> = BTreeMap::new();
        for ui in 0..input_pts.len() {
            let mut key = Vec::new();
            for (qi, col) in q_vals.iter().enumerate() {
                if (mask & (1u64 << qi)) != 0 {
                    key.push(col[ui].as_str());
                }
            }
            fibers.entry(key).or_default().push(ui);
        }
        for fiber in fibers.into_values() {
            let any_solv = fiber.iter().any(|&u| solv_mask[u]);
            let all_solv = fiber.iter().all(|&u| solv_mask[u]);
            if !any_solv {
                continue;
            }
            if !all_solv {
                return Ok(false);
            }
            let mut common_found = false;
            for (km, sys) in k_systems.iter().enumerate() {
                if km & 15 == 0 {
                    crate::control::check_cancelled_silence("repair_obs_pareto")?;
                }
                let first_rhs = &rhs_table[km][fiber[0]];
                if !fiber.iter().all(|&u| &rhs_table[km][u] == first_rhs) {
                    continue;
                }
                if sys.total_rows == 0 {
                    common_found = true;
                    break;
                }
                if let Some(a_sol) = B::solve_system(&sys.d_mat, first_rhs, sys.d_cols, zero)? {
                    let lhs = mat_vec(&sys.d_mat, &a_sol, zero);
                    if !fiber.iter().all(|&u| lhs == rhs_table[km][u]) {
                        reeval_all_ok = false;
                        return Ok(false);
                    }
                    common_found = true;
                    break;
                }
            }
            if !common_found {
                return Ok(false);
            }
        }
        Ok(true)
    };

    let subset = find_min_cost_subsets(&spec.queries, is_suf)?;
    Ok(ScopeEvalOutcome {
        solv_mask,
        solv_count: Some(solv_count),
        all_unsolvable: false,
        obs_sufficient: subset.sufficient,
        min_cost: subset.min_cost,
        opt_sets: subset.optimal_sets,
        reeval_ok: reeval_all_ok,
    })
}

struct SubsetCostSummary {
    sufficient: bool,
    min_cost: Option<Rat>,
    optimal_sets: Vec<Vec<String>>,
}

fn find_min_cost_subsets<F>(
    queries: &[OverwriteQuerySpec],
    mut is_suf: F,
) -> Result<SubsetCostSummary, SilenceReason>
where
    F: FnMut(u64) -> Result<bool, SilenceReason>,
{
    let n_q = queries.len();
    let limits = crate::limits::active_limits();
    if is_suf(0)? {
        return Ok(SubsetCostSummary {
            sufficient: true,
            min_cost: Some(Rat::zero()),
            optimal_sets: vec![vec![]],
        });
    }
    let all_mask = if n_q == 0 {
        0
    } else {
        u64::MAX >> (u64::BITS as usize - n_q)
    };
    if n_q == 0 || !is_suf(all_mask)? {
        return Ok(SubsetCostSummary {
            sufficient: false,
            min_cost: None,
            optimal_sets: Vec::new(),
        });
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
                    detail: "overwrite subset search interrupted".to_owned(),
                });
            }
            if visited > limits.max_subset_steps {
                return Err(SilenceReason::ResourceLimitExceeded {
                    limit_name: "max_subset_steps".to_owned(),
                    limit: limits.max_subset_steps as u64,
                    observed: visited as u64,
                    detail: format!(
                        "overwrite subset search exceeded step limit ({})",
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
        for (qi, q) in queries.iter().enumerate() {
            if (mask & (1u64 << qi)) != 0 {
                cost = cost.add_ref(&q.cost);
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
    Ok(SubsetCostSummary {
        sufficient: true,
        min_cost: best_cost,
        optimal_sets: best_sets,
    })
}
