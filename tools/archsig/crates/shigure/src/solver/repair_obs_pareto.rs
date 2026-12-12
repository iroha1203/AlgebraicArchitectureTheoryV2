//! AAT 第21章 §21.13–21.14 上書き置換と許可範囲×観測費用のパレート最適化ソルバ
//! （構成 21.27, 定理 21.28, 例 21.29, 命題 21.30, 定義 21.31, 定理 21.32, 例 21.33, 定理 21.34）。

use crate::algebra::artin::{AffineSolutionField, rref_field, solve_affine_field};
use crate::algebra::cochain::{mat_mul, mat_vec};
use crate::algebra::scalar::{FpElem, Rat, RingCoeff};
use crate::algebra::snf::SnfFactorizationZ;
use crate::algebra::syzygy::FieldCoeff;
use crate::ir::provenance::MathClause;
use crate::ir::repair_obs::{
    OverwriteMode, OverwriteParetoSpec, OverwriteQueryKind, OverwriteQuerySpec,
};
use crate::ir::result::repair_obs::{
    OverwriteComparisonEntry, OverwriteParetoResult, ParetoPointEntry, ScopeEvaluationEntry,
    WeightedMinimumEntry,
};
use crate::ir::result::{ApplicabilityCheck, SilenceReason};
use crate::ir::term::{CoeffDomain, ScalarLit};
use crate::solver::preservation::map_algebra_silence;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Zero};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn solve_overwrite_pareto(
    spec: &OverwriteParetoSpec,
    domain: &CoeffDomain,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<OverwriteParetoResult, SilenceReason> {
    let limits = crate::control::active_limits_rc();
    if spec.scopes.len() > limits.max_pareto_scopes {
        let reason = SilenceReason::ResourceLimitExceeded {
            limit_name: "max_pareto_scopes".to_owned(),
            limit: limits.max_pareto_scopes as u64,
            observed: spec.scopes.len() as u64,
            detail: format!(
                "overwrite_pareto scope count {} exceeds limit ({})",
                spec.scopes.len(),
                limits.max_pareto_scopes
            ),
        };
        checks.push(ApplicabilityCheck::failed(
            "pareto_scopes_within_limit",
            MathClause::AatCh21Thm21Dot34,
            reason.code(),
        ));
        return Err(reason);
    }
    if spec.queries.len() > limits.max_obs_indices {
        let reason = SilenceReason::ResourceLimitExceeded {
            limit_name: "max_obs_indices".to_owned(),
            limit: limits.max_obs_indices as u64,
            observed: spec.queries.len() as u64,
            detail: format!(
                "overwrite_pareto query count {} exceeds limit ({})",
                spec.queries.len(),
                limits.max_obs_indices
            ),
        };
        checks.push(ApplicabilityCheck::failed(
            "pareto_queries_within_limit",
            MathClause::AatCh21Thm21Dot34,
            reason.code(),
        ));
        return Err(reason);
    }
    if spec.queries.len() > u64::BITS as usize {
        return Err(SilenceReason::FiniteEnumerationOutOfScope {
            detail: format!(
                "overwrite_pareto query count {} exceeds 64-bit mask",
                spec.queries.len()
            ),
        });
    }

    if spec
        .queries
        .iter()
        .any(|q| matches!(q.kind, OverwriteQueryKind::Residue { .. }))
        && !matches!(domain, CoeffDomain::Z)
    {
        return Err(SilenceReason::UnsupportedCoeffRing {
            domain: domain.clone(),
            detail: "residue queries require integer domain Z".to_owned(),
        });
    }

    match domain {
        CoeffDomain::Z => solve_typed::<ZBackend, BigInt>(spec, &BigInt::zero(), checks),
        CoeffDomain::Q => solve_typed::<FieldBackend<Rat>, Rat>(spec, &Rat::zero(), checks),
        CoeffDomain::Fp(p) => {
            let zero = FpElem::try_zero(p.clone()).map_err(|e| {
                SilenceReason::from_algebra_with(e, |_| SilenceReason::UnsupportedCoeffRing {
                    domain: domain.clone(),
                    detail: "invalid prime modulus".to_owned(),
                })
            })?;
            solve_typed::<FieldBackend<FpElem>, FpElem>(spec, &zero, checks)
        }
    }
}

struct EdgeData<C: RingCoeff> {
    linear: Vec<Vec<C>>,
    t0: Vec<C>,
    t_input: Vec<Vec<C>>,
}

struct FaceData<C: RingCoeff> {
    c0: Vec<C>,
    c_input: Vec<Vec<C>>,
    h_coeffs: Vec<Vec<Vec<C>>>,
}

struct EffectiveSystem<C: RingCoeff> {
    d_mat: Vec<Vec<C>>,
    b_vec: Vec<C>,
    b_input: Vec<Vec<C>>,
    d_cols: usize,
    total_rows: usize,
}

fn solve_typed<B: ParetoBackend<C>, C: RingCoeff>(
    spec: &OverwriteParetoSpec,
    zero: &C,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<OverwriteParetoResult, SilenceReason> {
    let d = spec.nucleus_dim;
    let n = spec.input_dim;

    // 1. 辺データ変換と M_e in GL_d(R) 可逆性検査
    let mut edges = Vec::with_capacity(spec.edges.len());
    let mut edge_idx_map = BTreeMap::new();
    for (ei, e) in spec.edges.iter().enumerate() {
        let linear = conv_mat::<B, C>(&e.linear, zero)?;
        if !B::is_invertible_square(&linear, d, zero)? {
            let reason = SilenceReason::ApplicabilityConditionNotMet {
                condition: "edge_linear_invertible".to_owned(),
                detail: format!(
                    "edge `{}` linear component is not invertible in GL_{d}(R)",
                    e.id
                ),
            };
            checks.push(ApplicabilityCheck::failed(
                "edge_linear_invertible",
                MathClause::AatCh21Const21Dot27,
                reason.code(),
            ));
            return Err(reason);
        }
        let t0 = e
            .base_translation
            .iter()
            .map(|l| B::from_lit(l, zero))
            .collect::<Result<Vec<_>, _>>()?;
        let t_input = conv_mat::<B, C>(&e.input_matrix, zero)?;
        edge_idx_map.insert(e.id.as_str(), ei);
        edges.push(EdgeData {
            linear,
            t0,
            t_input,
        });
    }
    checks.push(ApplicabilityCheck::passed(
        "edge_linear_invertible",
        MathClause::AatCh21Const21Dot27,
    ));

    // 2. 面データ変換・線形成分一致検査・構成 21.27 の H_{f,e} 算出
    let mut faces = Vec::with_capacity(spec.faces.len());
    for f in &spec.faces {
        let left_ids: Vec<usize> = f.left.iter().map(|id| edge_idx_map[id.as_str()]).collect();
        let right_ids: Vec<usize> = f.right.iter().map(|id| edge_idx_map[id.as_str()]).collect();
        let left_lin = path_linear_product(&left_ids, &edges, d, zero);
        let right_lin = path_linear_product(&right_ids, &edges, d, zero);
        if left_lin != right_lin {
            let reason = SilenceReason::ApplicabilityConditionNotMet {
                condition: "face_linear_compatibility".to_owned(),
                detail: format!(
                    "face `{}` left/right composite linear components do not match",
                    f.id
                ),
            };
            checks.push(ApplicabilityCheck::failed(
                "face_linear_compatibility",
                MathClause::AatCh21Const21Dot27,
                reason.code(),
            ));
            return Err(reason);
        }
        let mut h_coeffs = vec![vec![vec![zero.zero_like(); d]; d]; edges.len()];
        accumulate_path_h(&left_ids, &edges, d, zero, false, &mut h_coeffs);
        accumulate_path_h(&right_ids, &edges, d, zero, true, &mut h_coeffs);
        let c0 = f
            .base_comparison
            .iter()
            .map(|l| B::from_lit(l, zero))
            .collect::<Result<Vec<_>, _>>()?;
        let c_input = conv_mat::<B, C>(&f.input_matrix, zero)?;
        faces.push(FaceData {
            c0,
            c_input,
            h_coeffs,
        });
    }
    checks.push(ApplicabilityCheck::passed(
        "face_linear_compatibility",
        MathClause::AatCh21Const21Dot27,
    ));

    // 3. パッチ比較用の基準 B^(emptyset) と b_emptyset
    let empty_sys = build_effective_system(&[], &edges, &faces, d, n, zero);

    // 4. モード別の各範囲 S 評価
    let v0 = match &spec.v0 {
        Some(v) => v
            .iter()
            .map(|l| B::from_lit(l, zero))
            .collect::<Result<Vec<_>, _>>()?,
        None => vec![zero.zero_like(); n],
    };
    let t_mat = match &spec.lattice_generators {
        Some(rows) => rows
            .iter()
            .map(|r| r.iter().map(|z| big_to_c::<B, C>(z, zero)).collect())
            .collect::<Result<Vec<Vec<C>>, _>>()?,
        None => identity_mat(n, zero),
    };
    let k_cols = t_mat.first().map_or(0, Vec::len);

    if spec.mode == OverwriteMode::ChooseWithinScope
        && !spec.empty_family
        && spec.input_points.is_empty()
    {
        return Err(SilenceReason::FiniteEnumerationOutOfScope {
            detail:
                "choose_within_scope mode requires finite `input_point` table or `empty_family`"
                    .to_owned(),
        });
    }
    let input_pts: Vec<Vec<C>> = spec
        .input_points
        .iter()
        .map(|pt| {
            pt.values
                .iter()
                .map(|l| B::from_lit(l, zero))
                .collect::<Result<Vec<_>, _>>()
        })
        .collect::<Result<Vec<_>, _>>()?;

    let mut scope_evals = Vec::with_capacity(spec.scopes.len());
    let mut scope_solv_masks: Vec<Vec<bool>> = Vec::with_capacity(spec.scopes.len());
    let mut scope_min_costs: Vec<Option<Rat>> = Vec::with_capacity(spec.scopes.len());
    let mut scope_systems: Vec<EffectiveSystem<C>> = Vec::with_capacity(spec.scopes.len());
    let mut scope_idx_map = BTreeMap::new();

    for (si, scope) in spec.scopes.iter().enumerate() {
        scope_idx_map.insert(scope.id.as_str(), si);
        let k_indices: Vec<usize> = scope
            .edges
            .iter()
            .map(|id| edge_idx_map[id.as_str()])
            .collect();
        let sys = build_effective_system(&k_indices, &edges, &faces, d, n, zero);

        // パッチ比較用費用 (D_K h = b_emptyset + B^(emptyset) v)
        let patch_sys = EffectiveSystem {
            d_mat: sys.d_mat.clone(),
            b_vec: empty_sys.b_vec.clone(),
            b_input: empty_sys.b_input.clone(),
            d_cols: sys.d_cols,
            total_rows: sys.total_rows,
        };
        let patch_res =
            evaluate_fixed_overwrite_scope::<B, C>(&patch_sys, &v0, &t_mat, k_cols, n, spec, zero)?;

        let (solv_mask, solv_count, all_unsolvable, obs_sufficient, min_cost, opt_sets, reeval_ok) =
            match spec.mode {
                OverwriteMode::FixedOverwrite => {
                    let res = evaluate_fixed_overwrite_scope::<B, C>(
                        &sys, &v0, &t_mat, k_cols, n, spec, zero,
                    )?;
                    (
                        Vec::new(),
                        None,
                        res.all_unsolvable,
                        res.sufficient,
                        res.min_cost,
                        res.optimal_sets,
                        res.reeval_verified,
                    )
                }
                OverwriteMode::ChooseWithinScope => evaluate_choose_within_scope::<B, C>(
                    &k_indices, &edges, &faces, &input_pts, spec, zero,
                )?,
            };

        let b_k_rank = if spec.lattice_generators.is_none() {
            B::rank_matrix(&sys.b_input, n, zero)?
        } else {
            let bk_t = mat_mul(&sys.b_input, &t_mat, k_cols, zero);
            B::rank_matrix(&bk_t, k_cols, zero)?
        };

        scope_solv_masks.push(solv_mask);
        scope_min_costs.push(min_cost.clone());
        scope_evals.push(ScopeEvaluationEntry {
            scope_id: scope.id.clone(),
            edges: scope.edges.clone(),
            scope_cost: scope.cost.to_string(),
            solvable_input_count: solv_count,
            all_unsolvable,
            observation_sufficient: obs_sufficient,
            min_observation_cost: min_cost.map(|c| c.to_string()),
            optimal_query_sets: opt_sets,
            patch_min_observation_cost: patch_res.min_cost.map(|c| c.to_string()),
            effective_d_k: mat_to_strings(&sys.d_mat),
            effective_b_k: sys.b_vec.iter().map(ToString::to_string).collect(),
            effective_input_b_k: mat_to_strings(&sys.b_input),
            b_k_rank,
            reeval_verified: reeval_ok,
        });
        scope_systems.push(sys);
    }

    // 5. 定理 21.32 単調性検算（ChooseWithinScope）
    let mut monotonicity_verified = true;
    if spec.mode == OverwriteMode::ChooseWithinScope {
        let edge_sets: Vec<BTreeSet<&str>> = spec
            .scopes
            .iter()
            .map(|s| s.edges.iter().map(String::as_str).collect())
            .collect();
        for i in 0..spec.scopes.len() {
            for j in 0..spec.scopes.len() {
                if i == j || !edge_sets[i].is_subset(&edge_sets[j]) {
                    continue;
                }
                let subset_ok = scope_solv_masks[i]
                    .iter()
                    .zip(&scope_solv_masks[j])
                    .all(|(&a, &b)| !a || b);
                if !subset_ok {
                    monotonicity_verified = false;
                }
                if scope_solv_masks[i] == scope_solv_masks[j]
                    && let (Some(c_i), Some(c_j)) = (&scope_min_costs[i], &scope_min_costs[j])
                    && c_j > c_i
                {
                    monotonicity_verified = false;
                }
            }
        }
    }

    // 6. 命題 21.30 核包含比較
    let mut comparisons = Vec::with_capacity(spec.comparisons.len());
    for (left_id, right_id) in &spec.comparisons {
        let li = scope_idx_map[left_id.as_str()];
        let ri = scope_idx_map[right_id.as_str()];
        let bk_left = mat_mul(&scope_systems[li].b_input, &t_mat, k_cols, zero);
        let bk_right = mat_mul(&scope_systems[ri].b_input, &t_mat, k_cols, zero);
        let ker_left = B::kernel_of_system(&bk_left, k_cols, zero)?;
        let kernel_included = ker_left.iter().all(|v| {
            mat_vec(&bk_right, v, zero)
                .iter()
                .all(RingCoeff::coeff_is_zero)
        });
        let left_cost_ge_right = match (&scope_min_costs[li], &scope_min_costs[ri]) {
            (Some(cl), Some(cr)) => Some(cl >= cr),
            (None, Some(_)) => Some(true),
            (Some(_), None) => Some(false),
            (None, None) => None,
        };
        comparisons.push(OverwriteComparisonEntry {
            left_scope: left_id.clone(),
            right_scope: right_id.clone(),
            kernel_included,
            left_cost_ge_right,
        });
    }

    // 7. 定理 21.34 全パレート極小費用対の列挙・非凸判定・重み付き最小解
    let mut candidates: Vec<(usize, Rat, Rat)> = Vec::new();
    for (si, scope) in spec.scopes.iter().enumerate() {
        if let Some(m_s) = &scope_min_costs[si] {
            candidates.push((si, scope.cost.clone(), m_s.clone()));
        }
    }

    let mut pareto_indices: Vec<usize> = Vec::new();
    for &(si, ref w_s, ref m_s) in &candidates {
        let dominated = candidates
            .iter()
            .any(|(_, w2, m2)| w2 <= w_s && m2 <= m_s && (w2 < w_s || m2 < m_s));
        if !dominated {
            pareto_indices.push(si);
        }
    }
    pareto_indices.sort_by(|&a, &b| {
        let wa = &spec.scopes[a].cost;
        let wb = &spec.scopes[b].cost;
        let ma = scope_min_costs[a].as_ref().expect("pareto finite");
        let mb = scope_min_costs[b].as_ref().expect("pareto finite");
        wa.cmp(wb)
            .then_with(|| ma.cmp(mb))
            .then_with(|| spec.scopes[a].id.cmp(&spec.scopes[b].id))
    });

    // 重複座標をまとめた列で正の重み支持可能性を判定する。
    let mut distinct_pts: Vec<(Rat, Rat)> = Vec::new();
    for &si in &pareto_indices {
        let w = spec.scopes[si].cost.clone();
        let m = scope_min_costs[si].clone().expect("pareto finite");
        if distinct_pts.last() != Some(&(w.clone(), m.clone())) {
            distinct_pts.push((w, m));
        }
    }

    let pareto_front: Vec<ParetoPointEntry> = pareto_indices
        .iter()
        .map(|&si| {
            let w = spec.scopes[si].cost.clone();
            let m = scope_min_costs[si].clone().expect("pareto finite");
            let pos = distinct_pts
                .iter()
                .position(|p| p.0 == w && p.1 == m)
                .expect("point in distinct_pts");
            let supported = is_supported_by_positive_weights(&distinct_pts, pos);
            ParetoPointEntry {
                scope_id: spec.scopes[si].id.clone(),
                scope_cost: w.to_string(),
                min_observation_cost: m.to_string(),
                optimal_query_set: scope_evals[si]
                    .optimal_query_sets
                    .first()
                    .cloned()
                    .unwrap_or_default(),
                supported_by_positive_weights: supported,
            }
        })
        .collect();

    let mut weighted_minima = Vec::new();
    if !candidates.is_empty() {
        for wq in &spec.weight_queries {
            let mut best: Option<(usize, Rat, Rat, Rat)> = None;
            for &(si, ref w_s, ref m_s) in &candidates {
                let obj = wq.alpha.mul_ref(w_s).add_ref(&wq.beta.mul_ref(m_s));
                let replace = match &best {
                    None => true,
                    Some((bi, _, _, cur_obj)) => {
                        obj < *cur_obj
                            || (obj == *cur_obj && spec.scopes[si].id < spec.scopes[*bi].id)
                    }
                };
                if replace {
                    best = Some((si, w_s.clone(), m_s.clone(), obj));
                }
            }
            if let Some((si, w_s, m_s, obj)) = best {
                weighted_minima.push(WeightedMinimumEntry {
                    query_id: wq.id.clone(),
                    alpha: wq.alpha.to_string(),
                    beta: wq.beta.to_string(),
                    scope_id: spec.scopes[si].id.clone(),
                    scope_cost: w_s.to_string(),
                    observation_cost: m_s.to_string(),
                    weighted_objective: obj.to_string(),
                });
            }
        }
    }

    checks.push(ApplicabilityCheck::passed(
        "overwrite_pareto_verified",
        MathClause::AatCh21Thm21Dot34,
    ));

    Ok(OverwriteParetoResult {
        mode: match spec.mode {
            OverwriteMode::FixedOverwrite => "fixed_overwrite".to_owned(),
            OverwriteMode::ChooseWithinScope => "choose_within_scope".to_owned(),
        },
        linear_invertibility_verified: true,
        face_linear_compatibility_verified: true,
        monotonicity_verified,
        has_sufficient_pair: !pareto_front.is_empty(),
        pareto_front,
        scope_evaluations: scope_evals,
        weighted_minima,
        comparisons,
    })
}

struct FixedScopeEval {
    all_unsolvable: bool,
    sufficient: bool,
    min_cost: Option<Rat>,
    optimal_sets: Vec<Vec<String>>,
    reeval_verified: bool,
}

fn evaluate_fixed_overwrite_scope<B: ParetoBackend<C>, C: RingCoeff>(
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

#[allow(clippy::type_complexity)]
fn evaluate_choose_within_scope<B: ParetoBackend<C>, C: RingCoeff>(
    scope_edge_indices: &[usize],
    edges: &[EdgeData<C>],
    faces: &[FaceData<C>],
    input_pts: &[Vec<C>],
    spec: &OverwriteParetoSpec,
    zero: &C,
) -> Result<
    (
        Vec<bool>,
        Option<usize>,
        bool,
        bool,
        Option<Rat>,
        Vec<Vec<String>>,
        bool,
    ),
    SilenceReason,
> {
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
        return Ok((
            solv_mask,
            Some(0),
            true,
            true,
            Some(Rat::zero()),
            vec![vec![]],
            all_unsolvable,
        ));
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
    Ok((
        solv_mask,
        Some(solv_count),
        false,
        subset.sufficient,
        subset.min_cost,
        subset.optimal_sets,
        reeval_all_ok,
    ))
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

/// 経路 $w = e_1 \cdots e_m$ の各辺平行移動への左係数積 $M_{e_m} \cdots M_{e_{j+1}}$ を構成 21.27 で累積する。
fn accumulate_path_h<C: RingCoeff>(
    path: &[usize],
    edges: &[EdgeData<C>],
    d: usize,
    zero: &C,
    negate: bool,
    h_coeffs: &mut [Vec<Vec<C>>],
) {
    let mut suffix_prod = identity_mat(d, zero);
    for &ei in path.iter().rev() {
        for r in 0..d {
            for c in 0..d {
                let v = &suffix_prod[r][c];
                if !v.coeff_is_zero() {
                    h_coeffs[ei][r][c] = if negate {
                        h_coeffs[ei][r][c].sub_ref(v)
                    } else {
                        h_coeffs[ei][r][c].add_ref(v)
                    };
                }
            }
        }
        suffix_prod = mat_mul(&suffix_prod, &edges[ei].linear, d, zero);
    }
}

fn path_linear_product<C: RingCoeff>(
    path: &[usize],
    edges: &[EdgeData<C>],
    d: usize,
    zero: &C,
) -> Vec<Vec<C>> {
    let mut acc = identity_mat(d, zero);
    for &ei in path {
        acc = mat_mul(&edges[ei].linear, &acc, d, zero);
    }
    acc
}

/// 式 (21.19) に従い上書き集合 $K$ に対する $(D_K, b_K, B^{(K)})$ を構成する。
fn build_effective_system<C: RingCoeff>(
    k_indices: &[usize],
    edges: &[EdgeData<C>],
    faces: &[FaceData<C>],
    d: usize,
    n: usize,
    zero: &C,
) -> EffectiveSystem<C> {
    let k_set: BTreeSet<usize> = k_indices.iter().copied().collect();
    let total_rows = faces.len() * d;
    let d_cols = k_indices.len() * d;
    let mut d_mat = vec![vec![zero.zero_like(); d_cols]; total_rows];
    let mut b_vec = vec![zero.zero_like(); total_rows];
    let mut b_input = vec![vec![zero.zero_like(); n]; total_rows];

    // k_set に含まれない辺ごとに f.h_coeffs[ei] * edge.t0 および f.h_coeffs[ei] * edge.t_input を前計算
    for (fi, f) in faces.iter().enumerate() {
        let row_base = fi * d;
        for (ki, &ei) in k_indices.iter().enumerate() {
            let col_base = ki * d;
            for r in 0..d {
                for c in 0..d {
                    d_mat[row_base + r][col_base + c] = f.h_coeffs[ei][r][c].clone();
                }
            }
        }
        let mut bk_acc: Vec<C> = f.c0.iter().map(RingCoeff::neg_ref).collect();
        let mut bi_acc: Vec<Vec<C>> = f
            .c_input
            .iter()
            .map(|row| row.iter().map(RingCoeff::neg_ref).collect())
            .collect();
        for (ei, edge) in edges.iter().enumerate() {
            if k_set.contains(&ei) {
                continue;
            }
            let ht0 = mat_vec(&f.h_coeffs[ei], &edge.t0, zero);
            let ht_in = mat_mul(&f.h_coeffs[ei], &edge.t_input, n, zero);
            for r in 0..d {
                bk_acc[r] = bk_acc[r].sub_ref(&ht0[r]);
                for c in 0..n {
                    bi_acc[r][c] = bi_acc[r][c].sub_ref(&ht_in[r][c]);
                }
            }
        }
        b_vec[row_base..(d + row_base)].clone_from_slice(&bk_acc[..d]);
        b_input[row_base..(d + row_base)].clone_from_slice(&bi_acc[..d]);
    }

    EffectiveSystem {
        d_mat,
        b_vec,
        b_input,
        d_cols,
        total_rows,
    }
}

// =========================================================================
// 係数環別代数バックエンドとヘルパ
// =========================================================================

trait ParetoBackend<C: RingCoeff> {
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

struct ZBackend;
struct FieldBackend<C: FieldCoeff>(std::marker::PhantomData<C>);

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

fn big_to_c<B: ParetoBackend<C>, C: RingCoeff>(z: &BigInt, zero: &C) -> Result<C, SilenceReason> {
    B::from_lit(&ScalarLit::Z(z.clone()), zero)
}

fn conv_mat<B: ParetoBackend<C>, C: RingCoeff>(
    rows: &[Vec<ScalarLit>],
    zero: &C,
) -> Result<Vec<Vec<C>>, SilenceReason> {
    rows.iter()
        .map(|r| r.iter().map(|l| B::from_lit(l, zero)).collect())
        .collect()
}

fn identity_mat<C: RingCoeff>(n: usize, zero: &C) -> Vec<Vec<C>> {
    let o = zero.one_like();
    (0..n)
        .map(|i| {
            let mut r = vec![zero.zero_like(); n];
            r[i] = o.clone();
            r
        })
        .collect()
}

fn mat_to_strings<C: RingCoeff>(mat: &[Vec<C>]) -> Vec<Vec<String>> {
    mat.iter()
        .map(|r| r.iter().map(ToString::to_string).collect())
        .collect()
}

fn is_supported_by_positive_weights(pts: &[(Rat, Rat)], idx: usize) -> bool {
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
