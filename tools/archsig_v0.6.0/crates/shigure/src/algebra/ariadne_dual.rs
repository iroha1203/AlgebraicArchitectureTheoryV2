//! AAT 第11章 §11.5 定理11.8: 双対不能証拠ハイパーグラフ $\mathcal H_o$ と極小修復可能範囲の完全分類。
//!
//! 根の余核系 $B_{\mathrm{root}} y_{\mathsf E} = o_{\mathrm{root}}$ 上で、許容候補範囲 $S \subseteq \mathsf E$
//! の可否判定・不能時の双対汎関数 $\lambda \in \mathsf O^*$（$\lambda|_{\mathsf R_S}=0, \lambda(o)=1$）抽出・
//! 極小横断集合反復による全包含極小修復可能範囲列挙と元式再評価検算を提供する。

use crate::algebra::ariadne::{
    AriadnePatchInput, AriadneTreeResult, recover_global_solution, rref_with_row_ops,
    verify_ariadne_global_solution,
};
use crate::algebra::hitting_set::{
    HittingSetInput, HittingSetOutcome, enumerate_minimal_hitting_sets,
};
use crate::algebra::poly::AlgebraError;
use crate::algebra::scalar::RingCoeff;
use crate::algebra::syzygy::FieldCoeff;
use crate::limits::{ShigureLimits, ShigureLimitsExt};
use std::collections::{BTreeMap, BTreeSet};

/// 双対不能証拠 $\lambda \in \mathsf O^*$（$E_\lambda = \{e \in \mathsf E : \lambda B_e \neq 0\}$）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AriadneDualObstruction<C: RingCoeff> {
    pub functional: Vec<C>,
    pub support_edges: Vec<usize>,
    pub rhs_pairing: C,
    pub verified: bool,
}

/// 許容候補範囲 $S \subseteq \mathsf E$ に対する修復可能解。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AriadneScopeSolution<C: RingCoeff> {
    pub scope_edges: Vec<usize>,
    pub root_assignment: Vec<C>,
    pub global_solution: Vec<C>,
    pub reeval_verified: bool,
}

/// 定理11.8 に基づく全極小修復可能範囲と双対不能証拠ハイパーグラフ分類。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AriadneDualClassification<C: RingCoeff> {
    pub globally_infeasible: bool,
    pub minimal_scopes: Vec<AriadneScopeSolution<C>>,
    pub obstruction_hyperedges: Vec<AriadneDualObstruction<C>>,
    pub cokernel_dim: usize,
    pub verified: bool,
}

/// 指定範囲 $S$ の可否判定結果。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ScopeFeasibility<C: FieldCoeff> {
    Feasible {
        root_assignment: Vec<C>,
    },
    Infeasible {
        obstruction: AriadneDualObstruction<C>,
    },
}

/// `tree_res.root_equations` を固定順 `candidate_edge_vars` に整列した $(B_{\mathrm{root}}, o_{\mathrm{root}})$ を構築する。
pub fn align_root_system<C: RingCoeff>(
    tree_res: &AriadneTreeResult<C>,
    candidate_edge_vars: &[usize],
    zero: &C,
) -> Result<(Vec<Vec<C>>, Vec<C>), AlgebraError> {
    let k = candidate_edge_vars.len();
    let edge_pos: BTreeMap<usize, usize> = candidate_edge_vars
        .iter()
        .enumerate()
        .map(|(i, &gv)| (gv, i))
        .collect();
    if tree_res.root_inconsistent {
        return Ok((vec![vec![zero.zero_like(); k]], vec![zero.one_like()]));
    }
    let mut b_mat = Vec::with_capacity(tree_res.root_equations.len());
    let mut o_vec = Vec::with_capacity(tree_res.root_equations.len());
    for (row, rhs) in &tree_res.root_equations {
        let mut aligned = vec![zero.zero_like(); k];
        for (&gv, coeff) in tree_res.root_vars.iter().zip(row) {
            if !coeff.coeff_is_zero() {
                let Some(&idx) = edge_pos.get(&gv) else {
                    return Err(AlgebraError::OutOfScope {
                        detail: format!(
                            "uneliminated root variable {gv} is not in candidate_edge_vars"
                        ),
                    });
                };
                aligned[idx] = aligned[idx].add_ref(coeff);
            }
        }
        b_mat.push(aligned);
        o_vec.push(rhs.clone());
    }
    Ok((b_mat, o_vec))
}

fn eval_scope_with_aligned<C: FieldCoeff>(
    b_mat: &[Vec<C>],
    o_vec: &[C],
    k_edges: usize,
    scope_edges: &[usize],
    zero: &C,
    limits: &ShigureLimits,
) -> Result<ScopeFeasibility<C>, AlgebraError> {
    let m_r = b_mat.len();
    if m_r == 0 {
        return Ok(ScopeFeasibility::Feasible {
            root_assignment: vec![zero.zero_like(); k_edges],
        });
    }
    let scope_sorted: Vec<usize> = {
        let mut s = scope_edges.to_vec();
        s.sort_unstable();
        s.dedup();
        s
    };
    let s_len = scope_sorted.len();
    let mut b_sub = vec![vec![zero.zero_like(); s_len]; m_r];
    for (ri, b_row) in b_mat.iter().enumerate() {
        for (si, &e_idx) in scope_sorted.iter().enumerate() {
            if e_idx >= k_edges {
                return Err(AlgebraError::ArityMismatch {
                    expected: k_edges,
                    actual: e_idx + 1,
                });
            }
            b_sub[ri][si] = b_row[e_idx].clone();
        }
    }
    let (u_mat, e_mat, pivots) = rref_with_row_ops(&b_sub, s_len, zero, limits)?;
    let rank = pivots.len();
    for e_row in e_mat.iter().take(m_r).skip(rank) {
        let mut pair = zero.zero_like();
        for (j, coeff) in e_row.iter().enumerate() {
            if !coeff.coeff_is_zero() && !o_vec[j].coeff_is_zero() {
                pair = pair.add_ref(&coeff.mul_ref(&o_vec[j]));
                limits.check_coeff(&pair, "ariadne dual rhs pairing")?;
            }
        }
        if !pair.coeff_is_zero() {
            let inv = pair.coeff_inv().expect("nonzero rhs pairing");
            let functional: Vec<C> = e_row.iter().map(|c| c.mul_ref(&inv)).collect();
            let mut support_edges = Vec::new();
            for e_idx in 0..k_edges {
                let mut eb = zero.zero_like();
                for (f_j, b_row) in functional.iter().zip(b_mat) {
                    if !f_j.coeff_is_zero() && !b_row[e_idx].coeff_is_zero() {
                        eb = eb.add_ref(&f_j.mul_ref(&b_row[e_idx]));
                        limits.check_coeff(&eb, "ariadne dual edge pairing")?;
                    }
                }
                if !eb.coeff_is_zero() {
                    support_edges.push(e_idx);
                }
            }
            let verified = verify_dual_obstruction(b_mat, o_vec, &functional, &support_edges, zero);
            return Ok(ScopeFeasibility::Infeasible {
                obstruction: AriadneDualObstruction {
                    functional,
                    support_edges,
                    rhs_pairing: zero.one_like(),
                    verified,
                },
            });
        }
    }

    let mut y_full = vec![zero.zero_like(); k_edges];
    for (r_idx, &s_col) in pivots.iter().enumerate() {
        let mut val = zero.zero_like();
        for (j, coeff) in e_mat[r_idx].iter().enumerate() {
            if !coeff.coeff_is_zero() && !o_vec[j].coeff_is_zero() {
                val = val.add_ref(&coeff.mul_ref(&o_vec[j]));
                limits.check_coeff(&val, "ariadne scope solution")?;
            }
        }
        // pivots は (U の先頭単位置) ゆえ自由列 0 の特解がそのまま得られる
        let _ = u_mat[r_idx][s_col].clone();
        y_full[scope_sorted[s_col]] = val;
    }
    Ok(ScopeFeasibility::Feasible {
        root_assignment: y_full,
    })
}

fn verify_dual_obstruction<C: RingCoeff>(
    b_mat: &[Vec<C>],
    o_vec: &[C],
    functional: &[C],
    support_edges: &[usize],
    zero: &C,
) -> bool {
    if functional.len() != o_vec.len() {
        return false;
    }
    let mut rhs_pair = zero.zero_like();
    for (f_j, o_j) in functional.iter().zip(o_vec) {
        rhs_pair = rhs_pair.add_ref(&f_j.mul_ref(o_j));
    }
    if rhs_pair != zero.one_like() {
        return false;
    }
    let sup_set: BTreeSet<usize> = support_edges.iter().copied().collect();
    let k_edges = b_mat.first().map_or(0, Vec::len);
    let mut e_idx = 0usize;
    while e_idx < k_edges {
        let mut eb = zero.zero_like();
        for (f_j, b_row) in functional.iter().zip(b_mat) {
            eb = eb.add_ref(&f_j.mul_ref(&b_row[e_idx]));
        }
        if eb.coeff_is_zero() == sup_set.contains(&e_idx) {
            return false;
        }
        e_idx += 1;
    }
    true
}

/// `tree_res` における単一許容候補範囲 $S \subseteq \mathsf E$ の可否と双対不能証拠を計算する。
pub fn evaluate_scope_feasibility<C: FieldCoeff>(
    tree_res: &AriadneTreeResult<C>,
    candidate_edge_vars: &[usize],
    scope_edges: &[usize],
    zero: &C,
    limits: &ShigureLimits,
) -> Result<ScopeFeasibility<C>, AlgebraError> {
    let (b_mat, o_vec) = align_root_system(tree_res, candidate_edge_vars, zero)?;
    eval_scope_with_aligned(
        &b_mat,
        &o_vec,
        candidate_edge_vars.len(),
        scope_edges,
        zero,
        limits,
    )
}

/// 定理11.8 により全包含極小修復可能範囲と双対不能証拠ハイパーグラフを厳密算出する。
pub fn compute_dual_minimal_scopes<C: FieldCoeff>(
    patches: &[AriadnePatchInput<C>],
    tree_res: &AriadneTreeResult<C>,
    candidate_edge_vars: &[usize],
    num_total_vars: usize,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<AriadneDualClassification<C>, AlgebraError> {
    crate::control::check_cancelled("ariadne_dual_minimal_scopes")?;
    let (b_mat, o_vec) = align_root_system(tree_res, candidate_edge_vars, zero)?;
    let k_edges = candidate_edge_vars.len();
    let m_r = b_mat.len();
    let universe: Vec<String> = (0..k_edges).map(|i| format!("e_{i}")).collect();
    let name_to_idx: BTreeMap<String, usize> = universe
        .iter()
        .enumerate()
        .map(|(i, s)| (s.clone(), i))
        .collect();

    let mut obs_list: Vec<AriadneDualObstruction<C>> = Vec::new();
    let mut seen_hyperedges: BTreeSet<Vec<usize>> = BTreeSet::new();
    let mut feasible_cache: BTreeMap<Vec<usize>, Vec<C>> = BTreeMap::new();
    let mut total_steps = 0usize;
    let mut hs_steps_used = 0usize;

    loop {
        crate::control::check_cancelled("ariadne_dual_hitting_loop")?;
        total_steps += 1;
        if total_steps > limits.max_hitting_set_steps.max(1) {
            return Err(AlgebraError::ResourceLimitExceeded {
                limit_name: "max_hitting_set_steps".to_owned(),
                limit: limits.max_hitting_set_steps as u64,
                observed: total_steps as u64,
                detail: "Ariadne dual hitting-set refinement exceeded step limit".to_owned(),
            });
        }
        let remaining_hs = limits.max_hitting_set_steps.saturating_sub(hs_steps_used);
        if remaining_hs == 0 {
            return Err(AlgebraError::ResourceLimitExceeded {
                limit_name: "max_hitting_set_steps".to_owned(),
                limit: limits.max_hitting_set_steps as u64,
                observed: hs_steps_used.saturating_add(1) as u64,
                detail: "Ariadne dual cumulative hitting-set budget exhausted".to_owned(),
            });
        }

        let hyperedges: Vec<Vec<String>> = obs_list
            .iter()
            .map(|ob| {
                ob.support_edges
                    .iter()
                    .map(|&i| universe[i].clone())
                    .collect()
            })
            .collect();
        let hs_out = enumerate_minimal_hitting_sets(&HittingSetInput {
            universe: universe.clone(),
            hyperedges,
            weights: None,
            max_steps: remaining_hs,
            max_results: limits.max_hitting_set_results,
        })
        .map_err(|e| match e {
            AlgebraError::ResourceLimitExceeded {
                ref limit_name,
                observed,
                detail,
                ..
            } if limit_name == "max_hitting_set_steps" => AlgebraError::ResourceLimitExceeded {
                limit_name: limit_name.clone(),
                limit: limits.max_hitting_set_steps as u64,
                observed: hs_steps_used.saturating_add(observed as usize) as u64,
                detail,
            },
            other => other,
        })?;

        let candidate_sets = match hs_out {
            HittingSetOutcome::EmptyHyperedge { .. } => {
                return Ok(AriadneDualClassification {
                    globally_infeasible: true,
                    minimal_scopes: Vec::new(),
                    obstruction_hyperedges: obs_list,
                    cokernel_dim: m_r,
                    verified: true,
                });
            }
            HittingSetOutcome::Enumerated {
                minimal_sets,
                steps_used,
                ..
            } => {
                hs_steps_used = hs_steps_used.saturating_add(steps_used);
                minimal_sets
            }
        };

        let pre_existing_count = obs_list.len();
        let mut added_new_obs = 0usize;
        let mut resolved_scopes: Vec<(Vec<usize>, Vec<C>)> =
            Vec::with_capacity(candidate_sets.len());
        for set_names in candidate_sets {
            crate::control::check_cancelled("ariadne_dual_eval_candidates")?;
            let mut scope_edges: Vec<usize> = set_names.iter().map(|s| name_to_idx[s]).collect();
            scope_edges.sort_unstable();
            if let Some(root_y) = feasible_cache.get(&scope_edges) {
                resolved_scopes.push((scope_edges, root_y.clone()));
                continue;
            }
            match eval_scope_with_aligned(&b_mat, &o_vec, k_edges, &scope_edges, zero, limits)? {
                ScopeFeasibility::Feasible { root_assignment } => {
                    feasible_cache.insert(scope_edges.clone(), root_assignment.clone());
                    resolved_scopes.push((scope_edges, root_assignment));
                }
                ScopeFeasibility::Infeasible { obstruction } => {
                    if !obstruction.verified {
                        return Err(AlgebraError::OutOfScope {
                            detail: "Ariadne dual functional failed internal verification"
                                .to_owned(),
                        });
                    }
                    if seen_hyperedges.insert(obstruction.support_edges.clone()) {
                        obs_list.push(obstruction);
                        added_new_obs += 1;
                        if added_new_obs >= 8 {
                            break;
                        }
                    } else if obs_list[..pre_existing_count]
                        .iter()
                        .any(|o| o.support_edges == obstruction.support_edges)
                    {
                        return Err(AlgebraError::OutOfScope {
                            detail: "duplicate pre-existing dual obstruction hyperedge during hitting-set refinement".to_owned(),
                        });
                    }
                }
            }
        }

        if added_new_obs == 0 {
            resolved_scopes.sort_by(|a, b| a.0.len().cmp(&b.0.len()).then_with(|| a.0.cmp(&b.0)));
            let mut minimal_scopes = Vec::with_capacity(resolved_scopes.len());
            let mut all_ok = true;
            for (scope_edges, root_y) in resolved_scopes {
                crate::control::check_cancelled("ariadne_dual_resolve_scopes")?;
                let mut root_assignment = vec![zero.zero_like(); tree_res.root_vars.len()];
                for (r_idx, &gv) in tree_res.root_vars.iter().enumerate() {
                    if let Some(e_pos) = candidate_edge_vars.iter().position(|&ev| ev == gv) {
                        root_assignment[r_idx] = root_y[e_pos].clone();
                    }
                }
                let global_solution =
                    recover_global_solution(tree_res, num_total_vars, &root_assignment, zero)?;
                let reeval_verified =
                    verify_ariadne_global_solution(patches, &global_solution, zero);
                if !reeval_verified {
                    all_ok = false;
                }
                minimal_scopes.push(AriadneScopeSolution {
                    scope_edges,
                    root_assignment: root_y,
                    global_solution,
                    reeval_verified,
                });
            }
            let obs_ok = obs_list.iter().all(|o| o.verified);
            return Ok(AriadneDualClassification {
                globally_infeasible: false,
                minimal_scopes,
                obstruction_hyperedges: obs_list,
                cokernel_dim: m_r,
                verified: all_ok && obs_ok,
            });
        }
    }
}
