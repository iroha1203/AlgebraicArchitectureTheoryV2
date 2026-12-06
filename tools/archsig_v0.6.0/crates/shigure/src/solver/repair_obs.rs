//! AAT 第21章後半（§21.8–21.14）統合計算核入口および適応的問い合わせ決定木ソルバ
//! （定理 21.20 / 命題 21.16）。

use crate::algebra::VarOrder;
use crate::algebra::scalar::{Rat, RingCoeff};
use crate::ir::change::PointDomain;
use crate::ir::observation::CheckedObservationTask;
use crate::ir::provenance::{MathClause, Provenance};
use crate::ir::repair_obs::{AdaptiveSpec, CheckedRepairObsTask};
use crate::ir::result::{ApplicabilityCheck, ShigureOutcome, SilenceReason, Verdict};
use crate::ir::result_ch21::{AdaptiveTreeNode, AdaptiveTreeResult, RepairObsOutcomeDetail};
use crate::ir::term::CoeffDomain;
use crate::solver::family_direct::{
    check_family_presentations_applicability, evaluate_goodness_at_point,
};
use crate::solver::family_eval::{
    CandidateFiberEnum, RealizationFiberEnum, ScalarVal, enumerate_candidates_for_base_with_limit,
    enumerate_realizations_for_base_with_limit, eval_expr_at,
};
use crate::solver::preservation::map_algebra_silence;
use crate::solver::repair_obs_conservation::solve_conservation;
use crate::solver::repair_obs_integer::solve_integer_sufficiency;
use crate::solver::repair_obs_pareto::solve_overwrite_pareto;
use std::collections::{BTreeMap, BTreeSet};

/// `shigure_repair_obs` の計算核入口（AAT 第21章 §21.8–21.14）。
pub fn solve_repair_obs_task(task: &CheckedRepairObsTask) -> ShigureOutcome {
    let domain = task.coeff_domain().clone();
    let point_domain = match &domain {
        CoeffDomain::Z => PointDomain::IntegerPoints,
        CoeffDomain::Q => PointDomain::RationalPoints,
        CoeffDomain::Fp(p) => PointDomain::FiniteFieldPoints(p.clone()),
    };
    let mut clauses = Vec::new();
    let mut checks = Vec::new();

    let missing = task.all_unobserved_slots();
    if !missing.is_empty() {
        checks.push(ApplicabilityCheck::failed(
            "unobserved_slots_absent",
            MathClause::G140P0Dot1,
            format!("missing slots: {}", missing.join(", ")),
        ));
        return build_outcome(
            Verdict::Undetermined(SilenceReason::UnobservedDependency { slots: missing }),
            domain,
            point_domain,
            checks,
            Provenance::new(task.provenance().origins.clone(), clauses),
            None,
        );
    }
    checks.push(ApplicabilityCheck::passed(
        "unobserved_slots_absent",
        MathClause::G140P0Dot1,
    ));

    let mut refuted = false;

    let adaptive = if let Some(spec) = task.adaptive() {
        clauses.push(MathClause::AatCh21Prop21Dot16);
        clauses.push(MathClause::AatCh21Thm21Dot20);
        clauses.push(MathClause::AatCh21Thm21Dot21);
        match solve_adaptive(spec, &mut checks) {
            Ok(res) => {
                if !res.distinguishable || !res.tree_verified {
                    refuted = true;
                }
                Some(res)
            }
            Err(reason) => {
                return build_outcome(
                    Verdict::Undetermined(reason),
                    domain,
                    point_domain,
                    checks,
                    Provenance::new(task.provenance().origins.clone(), clauses),
                    None,
                );
            }
        }
    } else {
        None
    };

    let conservation = if let Some(spec) = task.conservation() {
        clauses.push(MathClause::AatCh21Thm21Dot17);
        clauses.push(MathClause::AatCh21Ex21Dot18);
        match solve_conservation(spec, &domain, &mut checks) {
            Ok(res) => {
                if !res.complex_condition_verified
                    || res.scopes.iter().any(|s| {
                        s.field_identity_verified == Some(false)
                            || s.group_identity_verified == Some(false)
                    })
                {
                    refuted = true;
                }
                Some(res)
            }
            Err(reason) => {
                return build_outcome(
                    Verdict::Undetermined(reason),
                    domain,
                    point_domain,
                    checks,
                    Provenance::new(task.provenance().origins.clone(), clauses),
                    None,
                );
            }
        }
    } else {
        None
    };

    let integer_sufficiency = if let Some(spec) = task.integer_sufficiency() {
        clauses.push(MathClause::AatCh21Thm21Dot23);
        clauses.push(MathClause::AatCh21Lem21Dot24);
        clauses.push(MathClause::AatCh21Thm21Dot25);
        clauses.push(MathClause::AatCh21Ex21Dot26);
        match solve_integer_sufficiency(spec, &mut checks) {
            Ok(res) => {
                if !res.empty_family
                    && !res.all_unsolvable
                    && (!res.decidability_sufficient || !res.concrete_output_sufficient)
                {
                    refuted = true;
                }
                Some(res)
            }
            Err(reason) => {
                return build_outcome(
                    Verdict::Undetermined(reason),
                    domain,
                    point_domain,
                    checks,
                    Provenance::new(task.provenance().origins.clone(), clauses),
                    None,
                );
            }
        }
    } else {
        None
    };

    let overwrite_pareto = if let Some(spec) = task.overwrite_pareto() {
        clauses.push(MathClause::AatCh21Const21Dot27);
        clauses.push(MathClause::AatCh21Thm21Dot28);
        clauses.push(MathClause::AatCh21Ex21Dot29);
        clauses.push(MathClause::AatCh21Prop21Dot30);
        clauses.push(MathClause::AatCh21Def21Dot31);
        clauses.push(MathClause::AatCh21Thm21Dot32);
        clauses.push(MathClause::AatCh21Ex21Dot33);
        clauses.push(MathClause::AatCh21Thm21Dot34);
        match solve_overwrite_pareto(spec, &domain, &mut checks) {
            Ok(res) => {
                if !res.has_sufficient_pair || !res.monotonicity_verified {
                    refuted = true;
                }
                Some(res)
            }
            Err(reason) => {
                return build_outcome(
                    Verdict::Undetermined(reason),
                    domain,
                    point_domain,
                    checks,
                    Provenance::new(task.provenance().origins.clone(), clauses),
                    None,
                );
            }
        }
    } else {
        None
    };

    let verdict = if refuted {
        Verdict::Refuted
    } else {
        Verdict::Established
    };
    build_outcome(
        verdict,
        domain,
        point_domain,
        checks,
        Provenance::new(task.provenance().origins.clone(), clauses),
        Some(RepairObsOutcomeDetail {
            adaptive,
            conservation,
            integer_sufficiency,
            overwrite_pareto,
        }),
    )
}

fn build_outcome(
    verdict: Verdict,
    coeff_domain: CoeffDomain,
    point_domain: PointDomain,
    applicability: Vec<ApplicabilityCheck>,
    provenance: Provenance,
    repair_obs: Option<RepairObsOutcomeDetail>,
) -> ShigureOutcome {
    ShigureOutcome {
        verdict,
        coeff_domain,
        point_domain,
        applicability,
        provenance,
        residual_ideal: vec![],
        empty_witness: None,
        restored: None,
        interaction: None,
        diagram: None,
        path: None,
        transfer: None,
        robustness: None,
        chevalley: None,
        observations: None,
        lift: None,
        artin: None,
        diagnostics: None,
        atlas: None,
        occurrence: None,
        partial: None,
        revision: None,
        multisource: None,
        repair_obs,
        migration_plan: None,
        visibility: None,
        safe_scheme: None,
        multi_lift: None,
        open_repair: None,
        hankel_realization: None,
        integer_obstruction: None,
    }
}

struct AdaptiveTable {
    query_ids: Vec<String>,
    costs: Vec<Rat>,
    candidate_ids: Vec<String>,
    outputs: Vec<String>,
    /// `responses[u_idx][q_idx]`
    responses: Vec<Vec<String>>,
}

fn build_adaptive_table_from_observations(
    obs_task: &CheckedObservationTask,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<AdaptiveTable, SilenceReason> {
    let family = obs_task.family();
    check_family_presentations_applicability(family, checks)?;
    if *obs_task.point_domain() == PointDomain::UniversalRing {
        return Err(SilenceReason::UniversalRingOutOfScope {
            detail: "adaptive decision tree requires concrete finite point domain".to_owned(),
        });
    }
    let limits = crate::limits::active_limits();
    let u_list = match enumerate_realizations_for_base_with_limit(
        family,
        obs_task.base_value(),
        obs_task.point_domain(),
        limits.max_obs_realizations,
        "max_obs_realizations",
    )? {
        (RealizationFiberEnum::Finite(us), _) => us,
        (RealizationFiberEnum::NonFiniteScheme { .. }, _) => {
            return Err(SilenceReason::FiniteEnumerationOutOfScope {
                detail: "adaptive decision tree requires finite realization fiber U_b".to_owned(),
            });
        }
    };
    let c_list = match enumerate_candidates_for_base_with_limit(
        family,
        obs_task.base_value(),
        obs_task.point_domain(),
        limits.max_obs_candidates,
        "max_obs_candidates",
    )? {
        CandidateFiberEnum::Finite(cs) => cs,
        CandidateFiberEnum::NonFiniteScheme => {
            return Err(SilenceReason::FiniteEnumerationOutOfScope {
                detail: "adaptive decision tree requires finite candidate fiber C_b".to_owned(),
            });
        }
    };
    let u_vars = VarOrder::new(family.u_vars().to_vec()).map_err(map_algebra_silence)?;
    let obs_decls = obs_task.observations();
    let query_ids: Vec<String> = obs_decls.iter().map(|d| d.id.clone()).collect();
    let costs: Vec<Rat> = obs_decls
        .iter()
        .map(|d| {
            d.cost
                .as_ref()
                .map_or_else(Rat::one, |c| Rat::from_int(c.clone()))
        })
        .collect();

    let mut responses = Vec::with_capacity(u_list.len());
    let mut outputs = Vec::with_capacity(u_list.len());
    let mut candidate_ids = Vec::with_capacity(u_list.len());
    for (ui, u) in u_list.iter().enumerate() {
        candidate_ids.push(format!("u{ui}"));
        let mut row = Vec::with_capacity(obs_decls.len());
        for decl in obs_decls {
            let vals: Vec<String> = decl
                .components
                .iter()
                .map(|c| {
                    eval_expr_at(&c.expr, &u_vars, &u.values, family.coeff_domain())
                        .map(|sv| ScalarVal::to_display(&sv))
                })
                .collect::<Result<Vec<_>, _>>()?;
            row.push(format!("({})", vals.join(",")));
        }
        responses.push(row);

        let mut verdict_bits = Vec::with_capacity(c_list.len());
        for c in &c_list {
            let w = evaluate_goodness_at_point(family, u, c, obs_task.point_domain())?;
            let cid = c.candidate_id.as_deref().unwrap_or("");
            verdict_bits.push(format!("{cid}={}", w.passed));
        }
        outputs.push(verdict_bits.join(";"));
    }

    Ok(AdaptiveTable {
        query_ids,
        costs,
        candidate_ids,
        outputs,
        responses,
    })
}

fn solve_adaptive(
    spec: &AdaptiveSpec,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<AdaptiveTreeResult, SilenceReason> {
    let table = match spec {
        AdaptiveSpec::Direct {
            queries,
            candidates,
        } => {
            let query_ids: Vec<String> = queries.iter().map(|q| q.id.clone()).collect();
            let costs: Vec<Rat> = queries
                .iter()
                .map(|q| q.cost.clone().unwrap_or_else(Rat::one))
                .collect();
            let candidate_ids: Vec<String> = candidates.iter().map(|c| c.id.clone()).collect();
            let outputs: Vec<String> = candidates.iter().map(|c| c.output.clone()).collect();
            let responses: Vec<Vec<String>> = candidates
                .iter()
                .map(|c| {
                    query_ids
                        .iter()
                        .map(|qid| c.responses.get(qid).cloned().unwrap_or_default())
                        .collect()
                })
                .collect();
            AdaptiveTable {
                query_ids,
                costs,
                candidate_ids,
                outputs,
                responses,
            }
        }
        AdaptiveSpec::FromObservations(obs) => build_adaptive_table_from_observations(obs, checks)?,
    };

    let n_cand = table.candidate_ids.len();
    let n_query = table.query_ids.len();
    let limits = crate::limits::active_limits();

    if n_query > limits.max_obs_indices {
        let reason = SilenceReason::ResourceLimitExceeded {
            limit_name: "max_obs_indices".to_owned(),
            limit: limits.max_obs_indices as u64,
            observed: n_query as u64,
            detail: format!(
                "adaptive query count {n_query} exceeds limit ({})",
                limits.max_obs_indices
            ),
        };
        checks.push(ApplicabilityCheck::failed(
            "adaptive_queries_within_limit",
            MathClause::AatCh21Thm21Dot20,
            reason.code(),
        ));
        return Err(reason);
    }
    if n_query > u64::BITS as usize {
        return Err(SilenceReason::FiniteEnumerationOutOfScope {
            detail: format!("adaptive query count {n_query} exceeds 64-bit mask"),
        });
    }

    // 定理 21.20: 異出力対 (u, v) の分離添字集合 E_{u,v} を計算する。
    let mut unique_masks: BTreeSet<u64> = BTreeSet::new();
    let mut indistinguishable_pair = None;
    for i in 0..n_cand {
        for j in (i + 1)..n_cand {
            if table.outputs[i] == table.outputs[j] {
                continue;
            }
            let mut mask = 0u64;
            for (qi, (ri, rj)) in table.responses[i]
                .iter()
                .zip(&table.responses[j])
                .enumerate()
            {
                if ri != rj {
                    mask |= 1u64 << qi;
                }
            }
            if mask == 0 && indistinguishable_pair.is_none() {
                indistinguishable_pair = Some((
                    table.candidate_ids[i].clone(),
                    table.outputs[i].clone(),
                    table.candidate_ids[j].clone(),
                    table.outputs[j].clone(),
                ));
            }
            unique_masks.insert(mask);
        }
    }

    if let Some(pair) = indistinguishable_pair {
        checks.push(ApplicabilityCheck::passed(
            "adaptive_finite_table_valid",
            MathClause::AatCh21Thm21Dot20,
        ));
        return Ok(AdaptiveTreeResult {
            candidate_count: n_cand,
            query_count: n_query,
            distinguishable: false,
            indistinguishable_pair: Some(pair),
            static_optimal_cost: None,
            static_optimal_sets: Vec::new(),
            adaptive_optimal_cost: None,
            tree: None,
            tree_verified: true,
            dp_states_visited: 0,
        });
    }

    // 静的最適値（異出力対に対する最小費用横断集合）
    let mask_vec: Vec<u64> = unique_masks.into_iter().collect();
    let (static_cost, static_sets) = if mask_vec.is_empty() {
        (Rat::zero(), vec![Vec::new()])
    } else {
        let min_masks = enumerate_minimal_hitting_sets(n_query, &mask_vec)?;
        let mut best_cost: Option<Rat> = None;
        let mut best_sets: Vec<Vec<String>> = Vec::new();
        for mask in min_masks {
            let mut sum = Rat::zero();
            let mut ids = Vec::new();
            for (qi, qid) in table.query_ids.iter().enumerate() {
                if (mask & (1u64 << qi)) != 0 {
                    sum = sum.add_ref(&table.costs[qi]);
                    ids.push(qid.clone());
                }
            }
            match &best_cost {
                None => {
                    best_cost = Some(sum);
                    best_sets.push(ids);
                }
                Some(cur) if sum < *cur => {
                    best_cost = Some(sum);
                    best_sets.clear();
                    best_sets.push(ids);
                }
                Some(cur) if sum == *cur => {
                    best_sets.push(ids);
                }
                _ => {}
            }
        }
        (best_cost.unwrap_or_else(Rat::zero), best_sets)
    };

    // 適応的最適値と決定木（定理 21.20 のメモ化 DP）
    let initial: Vec<usize> = (0..n_cand).collect();
    let mut memo: BTreeMap<Vec<usize>, (Rat, AdaptiveTreeNode)> = BTreeMap::new();
    let (adaptive_cost, tree) = solve_dp(&initial, &table, &mut memo, limits.max_adaptive_states)?;

    // 独立シミュレーション検算: 全候補について木を辿り出力と最悪費用を検証する。
    let tree_verified = verify_decision_tree(&tree, &table, &adaptive_cost, &static_cost);

    checks.push(ApplicabilityCheck::passed(
        "adaptive_finite_table_valid",
        MathClause::AatCh21Thm21Dot20,
    ));
    Ok(AdaptiveTreeResult {
        candidate_count: n_cand,
        query_count: n_query,
        distinguishable: true,
        indistinguishable_pair: None,
        static_optimal_cost: Some(static_cost.to_string()),
        static_optimal_sets: static_sets,
        adaptive_optimal_cost: Some(adaptive_cost.to_string()),
        tree: Some(tree),
        tree_verified,
        dp_states_visited: memo.len(),
    })
}

fn solve_dp(
    subset: &[usize],
    table: &AdaptiveTable,
    memo: &mut BTreeMap<Vec<usize>, (Rat, AdaptiveTreeNode)>,
    max_states: usize,
) -> Result<(Rat, AdaptiveTreeNode), SilenceReason> {
    if let Some(cached) = memo.get(subset) {
        return Ok(cached.clone());
    }
    if memo.len() >= max_states {
        return Err(SilenceReason::ResourceLimitExceeded {
            limit_name: "max_adaptive_states".to_owned(),
            limit: max_states as u64,
            observed: (memo.len() + 1) as u64,
            detail: format!("adaptive decision tree DP state count exceeds limit ({max_states})"),
        });
    }
    if memo.len() & 63 == 0
        && let Some(sig) = crate::control::is_cancelled()
    {
        return Err(SilenceReason::ApplicabilityConditionNotMet {
            condition: format!("cancelled:{}", sig.wire()),
            detail: "adaptive DP interrupted".to_owned(),
        });
    }

    if subset.is_empty() {
        let node = AdaptiveTreeNode::Leaf {
            output: String::new(),
            candidates: Vec::new(),
        };
        let res = (Rat::zero(), node);
        memo.insert(subset.to_vec(), res.clone());
        return Ok(res);
    }

    let first_out = &table.outputs[subset[0]];
    if subset.iter().all(|&idx| &table.outputs[idx] == first_out) {
        let node = AdaptiveTreeNode::Leaf {
            output: first_out.clone(),
            candidates: subset
                .iter()
                .map(|&idx| table.candidate_ids[idx].clone())
                .collect(),
        };
        let res = (Rat::zero(), node);
        memo.insert(subset.to_vec(), res.clone());
        return Ok(res);
    }

    let mut best: Option<(Rat, AdaptiveTreeNode)> = None;
    for (qi, qid) in table.query_ids.iter().enumerate() {
        let mut buckets: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
        for &u_idx in subset {
            buckets
                .entry(table.responses[u_idx][qi].as_str())
                .or_default()
                .push(u_idx);
        }
        if buckets.len() < 2 {
            continue;
        }
        let mut max_child_cost = Rat::zero();
        let mut children = BTreeMap::new();
        for (val, child_subset) in buckets {
            let (child_cost, child_node) = solve_dp(&child_subset, table, memo, max_states)?;
            if child_cost > max_child_cost {
                max_child_cost = child_cost;
            }
            children.insert(val.to_owned(), child_node);
        }
        let total_cost = table.costs[qi].add_ref(&max_child_cost);
        let replace = match &best {
            None => true,
            Some((cur_cost, _)) => total_cost < *cur_cost,
        };
        if replace {
            let node = AdaptiveTreeNode::Branch {
                query_id: qid.clone(),
                query_cost: table.costs[qi].to_string(),
                worst_subtree_cost: total_cost.to_string(),
                children,
            };
            best = Some((total_cost, node));
        }
    }

    let res = best.ok_or_else(|| SilenceReason::ApplicabilityConditionNotMet {
        condition: "adaptive_distinguishable".to_owned(),
        detail: "no query splits non-constant candidate subset".to_owned(),
    })?;
    if memo.len() >= max_states {
        return Err(SilenceReason::ResourceLimitExceeded {
            limit_name: "max_adaptive_states".to_owned(),
            limit: max_states as u64,
            observed: (memo.len() + 1) as u64,
            detail: format!("adaptive decision tree DP state count exceeds limit ({max_states})"),
        });
    }
    memo.insert(subset.to_vec(), res.clone());
    Ok(res)
}

fn verify_decision_tree(
    tree: &AdaptiveTreeNode,
    table: &AdaptiveTable,
    adaptive_cost: &Rat,
    static_cost: &Rat,
) -> bool {
    if adaptive_cost > static_cost {
        return false;
    }
    let query_index: BTreeMap<&str, usize> = table
        .query_ids
        .iter()
        .enumerate()
        .map(|(i, id)| (id.as_str(), i))
        .collect();
    if table.candidate_ids.is_empty() {
        return adaptive_cost.is_zero()
            && matches!(tree, AdaptiveTreeNode::Leaf { candidates, .. } if candidates.is_empty());
    }
    let mut worst_seen = Rat::zero();
    for u_idx in 0..table.candidate_ids.len() {
        let mut node = tree;
        let mut path_cost = Rat::zero();
        let mut steps = 0usize;
        loop {
            steps += 1;
            if steps > table.query_ids.len() + 1 {
                return false;
            }
            match node {
                AdaptiveTreeNode::Leaf { output, candidates } => {
                    if *output != table.outputs[u_idx]
                        || !candidates.contains(&table.candidate_ids[u_idx])
                    {
                        return false;
                    }
                    if path_cost > worst_seen {
                        worst_seen = path_cost;
                    }
                    break;
                }
                AdaptiveTreeNode::Branch {
                    query_id, children, ..
                } => {
                    let Some(&qi) = query_index.get(query_id.as_str()) else {
                        return false;
                    };
                    path_cost = path_cost.add_ref(&table.costs[qi]);
                    let resp = &table.responses[u_idx][qi];
                    let Some(next) = children.get(resp.as_str()) else {
                        return false;
                    };
                    node = next;
                }
            }
        }
    }
    worst_seen == *adaptive_cost
}

/// 共通の包含極小横断集合列挙（最大 64 問い合わせ、`max_obs_indices` と `max_subset_steps` 遵守）。
pub(super) fn enumerate_minimal_hitting_sets(
    m_queries: usize,
    unique_masks: &[u64],
) -> Result<Vec<u64>, SilenceReason> {
    if unique_masks.is_empty() {
        return Ok(vec![0]);
    }
    if unique_masks.contains(&0) {
        return Ok(Vec::new());
    }
    let limits = crate::limits::active_limits();
    if m_queries > limits.max_obs_indices {
        return Err(SilenceReason::ResourceLimitExceeded {
            limit_name: "max_obs_indices".to_owned(),
            limit: limits.max_obs_indices as u64,
            observed: m_queries as u64,
            detail: format!(
                "query count {m_queries} exceeds max_obs_indices ({})",
                limits.max_obs_indices
            ),
        });
    }
    if m_queries > u64::BITS as usize {
        return Err(SilenceReason::FiniteEnumerationOutOfScope {
            detail: format!("query count {m_queries} exceeds 64-bit mask"),
        });
    }
    let mut minimal_masks: Vec<u64> = Vec::new();
    let mut visited = 0usize;
    for size in 1..=m_queries {
        let mut indices: Vec<usize> = (0..size).collect();
        loop {
            visited += 1;
            if visited & 63 == 0
                && let Some(sig) = crate::control::is_cancelled()
            {
                return Err(SilenceReason::ApplicabilityConditionNotMet {
                    condition: format!("cancelled:{}", sig.wire()),
                    detail: "minimal hitting set search interrupted".to_owned(),
                });
            }
            if visited > limits.max_subset_steps {
                return Err(SilenceReason::ResourceLimitExceeded {
                    limit_name: "max_subset_steps".to_owned(),
                    limit: limits.max_subset_steps as u64,
                    observed: visited as u64,
                    detail: format!(
                        "minimal query subset search exceeded step limit ({})",
                        limits.max_subset_steps
                    ),
                });
            }
            let mut mask = 0u64;
            for &idx in &indices {
                mask |= 1u64 << idx;
            }
            if minimal_masks.iter().all(|&min| (mask & min) != min)
                && unique_masks.iter().all(|&dm| (dm & mask) != 0)
            {
                minimal_masks.push(mask);
            }
            if !next_comb(&mut indices, m_queries) {
                break;
            }
        }
    }
    Ok(minimal_masks)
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
