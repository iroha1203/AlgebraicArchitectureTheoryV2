//! 追加観測の kernel 条件検査・全包含極小十分観測集合の列挙計算核（G-142 G5–G6 / W4・W6）。

use crate::algebra::VarOrder;
use crate::ir::change::PointDomain;
use crate::ir::family::CheckedFamilySpec;
use crate::ir::observation::CheckedObservationTask;
use crate::ir::provenance::{MathClause, Provenance};
use crate::ir::result::family_robustness::{
    CostRankedObservationSet, DistinguishingPairSummary, InsufficiencyWitness,
    LawReadoutAdequacyComparison, MinimalObservationSet, ObservationOutcomeDetail,
    RemovalCounterexample,
};
use crate::ir::result::{ApplicabilityCheck, SilenceReason, SolverDetail, SolverOutcome, Verdict};
use crate::ir::term::CoeffDomain;
use crate::solver::family_direct::{
    check_family_presentations_applicability, evaluate_goodness_at_point,
};
use crate::solver::family_eval::{
    CandidateFiberEnum, EnumRealization, RealizationFiberEnum, ScalarVal, collect_family_origins,
    enumerate_candidates_for_base_with_limit, enumerate_realizations_for_base_with_limit,
    eval_expr_at,
};
use crate::solver::preservation::map_algebra_silence;
use num_bigint::BigInt;
use num_traits::Zero;
use std::collections::BTreeMap;

/// `shigure_observations` の計算核入口（G-142 G5–G6）。
pub fn solve_observation_task(task: &CheckedObservationTask) -> SolverOutcome {
    solve_observation_task_inner(task, None, false)
}

/// 活性実現集合上で同一分割を誘導する観測を最小費用代表へ束ねてから求解する入口（B3）。
pub fn solve_observation_task_dedup(task: &CheckedObservationTask) -> SolverOutcome {
    solve_observation_task_inner(task, None, true)
}

/// `shigure_observations` の計算核入口。`max_pairs` 指定時は全異判定対に基づく
/// `distinguishing_pair_count`・極小十分観測集合・反例を完全計算したうえで、
/// 出力用の `distinguishing_pairs` 先頭 `max_pairs` 件だけを具現化する。
pub fn solve_observation_task_with_pair_cap(
    task: &CheckedObservationTask,
    max_pairs: Option<usize>,
) -> SolverOutcome {
    solve_observation_task_inner(task, max_pairs, false)
}

fn solve_observation_task_inner(
    task: &CheckedObservationTask,
    max_pairs: Option<usize>,
    dedup_queries: bool,
) -> SolverOutcome {
    let family = task.family();
    let coeff_domain = family.coeff_domain().clone();
    let point_domain = task.point_domain().clone();
    let provenance = build_obs_provenance(task, family);
    let mut runner = crate::solver::runner::TaskRunner::from_provenance(
        "observation",
        coeff_domain.clone(),
        point_domain,
        provenance,
    );
    if let Err(reason) = runner.check_cancelled() {
        return runner.undetermined(reason);
    }

    let missing = task.unobserved_slots();
    if let Err(reason) = runner.require_observed(&missing, MathClause::G140P0Dot1) {
        return runner.undetermined(reason);
    }

    let max_obs_indices = runner.limits().max_obs_indices;
    if !dedup_queries {
        if task.observations().len() > max_obs_indices {
            let reason = SilenceReason::ResourceLimitExceeded {
                limit_name: "max_obs_indices".to_owned(),
                limit: max_obs_indices as u64,
                observed: task.observations().len() as u64,
                detail: format!(
                    "candidate observation count {} exceeds enumeration index limit ({max_obs_indices})",
                    task.observations().len()
                ),
            };
            runner.check_failed(
                "observation_indices_within_limit",
                MathClause::G142G6,
                reason.code(),
            );
            return runner.undetermined(reason);
        }
        if task.observations().len() > u64::BITS as usize {
            let reason = SilenceReason::FiniteEnumerationOutOfScope {
                detail: format!(
                    "candidate observation count {} exceeds 64-bit observation index mask",
                    task.observations().len()
                ),
            };
            runner.check_failed(
                "observation_indices_within_limit",
                MathClause::G142G6,
                reason.code(),
            );
            return runner.undetermined(reason);
        }
        runner.check_passed("observation_indices_within_limit", MathClause::G142G6);
    }

    if let Err(reason) = check_family_presentations_applicability(family, runner.checks_mut()) {
        return runner.undetermined(reason);
    }
    if *runner.point_domain() == PointDomain::UniversalRing {
        let reason = SilenceReason::UniversalRingOutOfScope {
            detail: "plan-obs requires a concrete point domain, not universal_ring".to_owned(),
        };
        runner.check_failed(
            "observation_point_domain_concrete",
            MathClause::G142G6,
            reason.code(),
        );
        return runner.undetermined(reason);
    }

    let (point_domain, limits, mut checks, provenance) = runner.into_parts();
    let u_list = match enumerate_realizations_for_base_with_limit(
        family,
        task.base_value(),
        &point_domain,
        limits.max_obs_realizations,
        "max_obs_realizations",
    ) {
        Ok((RealizationFiberEnum::Finite(us), _)) => us,
        Ok((RealizationFiberEnum::NonFiniteScheme { .. }, _)) => {
            let reason = SilenceReason::FiniteEnumerationOutOfScope {
                detail: "minimal observation enumeration requires a finitely enumerable realization fiber U_b".to_owned(),
            };
            checks.push(ApplicabilityCheck::failed(
                "realization_fiber_finite",
                MathClause::G142G6,
                reason.code(),
            ));
            return undetermined_obs(coeff_domain, point_domain, checks, provenance, reason);
        }
        Err(reason) => {
            checks.push(ApplicabilityCheck::failed(
                "realization_fiber_finite",
                MathClause::G142G6,
                reason.code(),
            ));
            return undetermined_obs(coeff_domain, point_domain, checks, provenance, reason);
        }
    };

    let c_list = match enumerate_candidates_for_base_with_limit(
        family,
        task.base_value(),
        &point_domain,
        limits.max_obs_candidates,
        "max_obs_candidates",
    ) {
        Ok(CandidateFiberEnum::Finite(cs)) => cs,
        Ok(CandidateFiberEnum::NonFiniteScheme) => {
            let reason = SilenceReason::FiniteEnumerationOutOfScope {
                detail: "minimal observation enumeration requires a finitely enumerable candidate fiber C_b".to_owned(),
            };
            checks.push(ApplicabilityCheck::failed(
                "candidate_fiber_finite",
                MathClause::G142G6,
                reason.code(),
            ));
            return undetermined_obs(coeff_domain, point_domain, checks, provenance, reason);
        }
        Err(reason) => {
            checks.push(ApplicabilityCheck::failed(
                "candidate_fiber_finite",
                MathClause::G142G6,
                reason.code(),
            ));
            return undetermined_obs(coeff_domain, point_domain, checks, provenance, reason);
        }
    };
    checks.push(ApplicabilityCheck::passed(
        "finite_enumeration_within_limit",
        MathClause::G142G6,
    ));

    let u_vars = match VarOrder::new(family.u_vars().to_vec()) {
        Ok(v) => v,
        Err(e) => {
            return undetermined_obs(
                coeff_domain,
                point_domain,
                checks,
                provenance,
                map_algebra_silence(e),
            );
        }
    };

    let raw_obs_decls = task.observations();
    let mut raw_obs_matrix: Vec<Vec<Vec<ScalarVal>>> = Vec::with_capacity(u_list.len());
    for u in &u_list {
        if let Err(reason) = crate::control::check_cancelled_silence("observation_matrix") {
            return undetermined_obs(coeff_domain, point_domain, checks, provenance, reason);
        }
        let mut row = Vec::with_capacity(raw_obs_decls.len());
        for decl in raw_obs_decls {
            let vals = match decl
                .components
                .iter()
                .map(|c| eval_expr_at(&c.expr, &u_vars, &u.values, &coeff_domain))
                .collect::<Result<Vec<_>, _>>()
            {
                Ok(v) => v,
                Err(reason) => {
                    return undetermined_obs(
                        coeff_domain,
                        point_domain,
                        checks,
                        provenance,
                        reason,
                    );
                }
            };
            row.push(vals);
        }
        raw_obs_matrix.push(row);
    }

    let (obs_decls, obs_matrix): (
        Vec<&crate::ir::observation::CandidateObservationDecl>,
        Vec<Vec<Vec<ScalarVal>>>,
    ) = if dedup_queries {
        let mut groups: BTreeMap<Vec<Vec<usize>>, Vec<usize>> = BTreeMap::new();
        for oi in 0..raw_obs_decls.len() {
            let mut buckets: BTreeMap<Vec<String>, Vec<usize>> = BTreeMap::new();
            for (ui, row) in raw_obs_matrix.iter().enumerate() {
                let key: Vec<String> = row[oi].iter().map(ScalarVal::to_display).collect();
                buckets.entry(key).or_default().push(ui);
            }
            if buckets.len() <= 1 {
                continue;
            }
            let mut part: Vec<Vec<usize>> = buckets.into_values().collect();
            part.sort();
            groups.entry(part).or_default().push(oi);
        }
        let mut kept: Vec<usize> = Vec::with_capacity(groups.len());
        for mut members in groups.into_values() {
            members.sort_by(|&a, &b| {
                let ca = raw_obs_decls[a]
                    .cost
                    .clone()
                    .unwrap_or_else(|| BigInt::from(1));
                let cb = raw_obs_decls[b]
                    .cost
                    .clone()
                    .unwrap_or_else(|| BigInt::from(1));
                ca.cmp(&cb).then(a.cmp(&b))
            });
            kept.push(members[0]);
        }
        kept.sort_unstable();
        if kept.len() > max_obs_indices {
            let reason = SilenceReason::ResourceLimitExceeded {
                limit_name: "max_obs_indices".to_owned(),
                limit: max_obs_indices as u64,
                observed: kept.len() as u64,
                detail: format!(
                    "deduplicated candidate observation count {} (from {}) exceeds enumeration index limit ({max_obs_indices})",
                    kept.len(),
                    raw_obs_decls.len()
                ),
            };
            checks.push(ApplicabilityCheck::failed(
                "observation_indices_within_limit",
                MathClause::G142G6,
                reason.code(),
            ));
            return undetermined_obs(coeff_domain, point_domain, checks, provenance, reason);
        }
        if kept.len() > u64::BITS as usize {
            let reason = SilenceReason::FiniteEnumerationOutOfScope {
                detail: format!(
                    "deduplicated candidate observation count {} exceeds 64-bit observation index mask",
                    kept.len()
                ),
            };
            checks.push(ApplicabilityCheck::failed(
                "observation_indices_within_limit",
                MathClause::G142G6,
                reason.code(),
            ));
            return undetermined_obs(coeff_domain, point_domain, checks, provenance, reason);
        }
        checks.push(ApplicabilityCheck::passed(
            "observation_indices_within_limit",
            MathClause::G142G6,
        ));
        let decls: Vec<_> = kept.iter().map(|&oi| &raw_obs_decls[oi]).collect();
        let mat: Vec<Vec<Vec<ScalarVal>>> = raw_obs_matrix
            .into_iter()
            .map(|row| kept.iter().map(|&oi| row[oi].clone()).collect())
            .collect();
        (decls, mat)
    } else {
        (raw_obs_decls.iter().collect(), raw_obs_matrix)
    };
    let m_obs = obs_decls.len();

    let mut chi_table: Vec<Vec<bool>> = vec![vec![false; c_list.len()]; u_list.len()];
    for (ui, u) in u_list.iter().enumerate() {
        if let Err(reason) = crate::control::check_cancelled_silence("observation_chi_table") {
            return undetermined_obs(coeff_domain, point_domain, checks, provenance, reason);
        }
        for (ci, c) in c_list.iter().enumerate() {
            match evaluate_goodness_at_point(family, u, c, &point_domain) {
                Ok(w) => chi_table[ui][ci] = w.passed,
                Err(reason) => {
                    return undetermined_obs(
                        coeff_domain,
                        point_domain,
                        checks,
                        provenance,
                        reason,
                    );
                }
            }
        }
    }

    // 異判定対 D_R と各対の分離添字ビットマスク D_d を軽量インデックスで収集する。
    // `max_pairs` 指定時は先頭 `max_pairs` 件のインデックスのみ保持し、総件数は `pair_count` で集計する。
    let mut pair_count: usize = 0;
    let mut pair_records: Vec<(u64, usize, usize, usize)> = match max_pairs {
        Some(cap) => Vec::with_capacity(cap.min(64)),
        None => Vec::new(),
    };
    let mut mask_to_rep: BTreeMap<u64, (usize, usize, usize)> = BTreeMap::new();
    let mut first_insuff: Option<(usize, usize, usize)> = None;
    for (ci, _) in c_list.iter().enumerate() {
        if let Err(reason) = crate::control::check_cancelled_silence("observation_diff_pairs") {
            return undetermined_obs(coeff_domain, point_domain, checks, provenance, reason);
        }
        for ua in 0..u_list.len() {
            if ua & 31 == 0
                && let Err(reason) =
                    crate::control::check_cancelled_silence("observation_diff_pairs")
            {
                return undetermined_obs(coeff_domain, point_domain, checks, provenance, reason);
            }
            for ub in (ua + 1)..u_list.len() {
                if chi_table[ua][ci] == chi_table[ub][ci] {
                    continue;
                }
                let (pass_idx, fail_idx) = if chi_table[ua][ci] {
                    (ua, ub)
                } else {
                    (ub, ua)
                };
                let mut d_mask: u64 = 0;
                for (oi, (vp, vf)) in obs_matrix[pass_idx]
                    .iter()
                    .zip(&obs_matrix[fail_idx])
                    .enumerate()
                {
                    if vp != vf {
                        d_mask |= 1u64 << oi;
                    }
                }
                if d_mask == 0 && first_insuff.is_none() {
                    first_insuff = Some((ci, pass_idx, fail_idx));
                }
                mask_to_rep
                    .entry(d_mask)
                    .or_insert((ci, pass_idx, fail_idx));
                pair_count += 1;
                if max_pairs.is_none_or(|cap| pair_records.len() < cap) {
                    pair_records.push((d_mask, ci, pass_idx, fail_idx));
                }
            }
        }
    }

    let law_readout_cmp = match compute_law_readout_comparison(
        task,
        &u_vars,
        &u_list,
        &coeff_domain,
        pair_count == 0,
    ) {
        Ok(cmp) => cmp,
        Err(reason) => {
            return undetermined_obs(coeff_domain, point_domain, checks, provenance, reason);
        }
    };

    let u_witnesses: Vec<_> = u_list.iter().map(EnumRealization::to_witness).collect();
    let sep_ids_by_mask: BTreeMap<u64, Vec<String>> = mask_to_rep
        .keys()
        .map(|&mask| {
            let ids = obs_decls
                .iter()
                .enumerate()
                .filter(|(oi, _)| (mask & (1u64 << oi)) != 0)
                .map(|(_, decl)| decl.id.clone())
                .collect();
            (mask, ids)
        })
        .collect();
    let build_summary =
        |d_mask: u64, ci: usize, pass_idx: usize, fail_idx: usize| DistinguishingPairSummary {
            u_pass: u_witnesses[pass_idx].clone(),
            u_fail: u_witnesses[fail_idx].clone(),
            candidate_id: c_list[ci].candidate_id.clone(),
            candidate_assignments: c_list[ci].assignments.clone(),
            separating_observations: sep_ids_by_mask.get(&d_mask).cloned().unwrap_or_default(),
        };

    if let Some((ins_ci, pass_idx, fail_idx)) = first_insuff {
        let ins_pair = build_summary(0, ins_ci, pass_idx, fail_idx);
        let pair_summaries: Vec<DistinguishingPairSummary> = pair_records
            .iter()
            .take(max_pairs.unwrap_or(usize::MAX))
            .map(|&(dm, ci, p, f)| build_summary(dm, ci, p, f))
            .collect();
        let identical = obs_decls
            .iter()
            .enumerate()
            .map(|(oi, decl)| {
                let strs = obs_matrix[pass_idx][oi]
                    .iter()
                    .map(ScalarVal::to_display)
                    .collect();
                (decl.id.clone(), strs)
            })
            .collect();
        return SolverOutcome {
            verdict: Verdict::Refuted,
            coeff_domain,
            point_domain,
            applicability: checks,
            provenance,
            residual_ideal: vec![],
            empty_witness: None,
            restored: None,
            interaction: None,
            detail: SolverDetail::Observations(Box::new(ObservationOutcomeDetail {
                sufficient: false,
                distinguishing_pair_count: pair_count,
                distinguishing_pairs: pair_summaries,
                insufficiency_witness: Some(InsufficiencyWitness {
                    pair: ins_pair,
                    identical_observation_values: identical,
                }),
                minimal_sufficient_sets: vec![],
                cost_ranked_sets: vec![],
                law_readout_comparison: law_readout_cmp,
            })),
        };
    }

    let has_costs = !obs_decls.is_empty() && obs_decls.iter().all(|o| o.cost.is_some());
    if pair_count == 0 {
        let zero_cost = has_costs.then(|| "0".to_owned());
        let empty_set = MinimalObservationSet {
            observations: vec![],
            total_cost: zero_cost.clone(),
            removal_counterexamples: vec![],
        };
        let ranked = zero_cost
            .map(|c| {
                vec![CostRankedObservationSet {
                    rank: 1,
                    observations: vec![],
                    total_cost: c,
                }]
            })
            .unwrap_or_default();
        return SolverOutcome {
            verdict: Verdict::Established,
            coeff_domain,
            point_domain,
            applicability: checks,
            provenance,
            residual_ideal: vec![],
            empty_witness: None,
            restored: None,
            interaction: None,
            detail: SolverDetail::Observations(Box::new(ObservationOutcomeDetail {
                sufficient: true,
                distinguishing_pair_count: 0,
                distinguishing_pairs: vec![],
                insufficiency_witness: None,
                minimal_sufficient_sets: vec![empty_set],
                cost_ranked_sets: ranked,
                law_readout_comparison: law_readout_cmp,
            })),
        };
    }

    // 重複分離集合ビットマスクを圧縮し、代表の異判定対インデックスから必要時にのみ展開する。
    let unique_masks: Vec<u64> = mask_to_rep.keys().copied().collect();

    let minimal_masks = match enumerate_all_minimal_hitting_sets(m_obs, &unique_masks) {
        Ok(ms) => ms,
        Err(reason) => {
            checks.push(ApplicabilityCheck::failed(
                "subset_enumeration_within_limit",
                MathClause::G142G6,
                reason.code(),
            ));
            return undetermined_obs(coeff_domain, point_domain, checks, provenance, reason);
        }
    };

    let mut minimal_sets = Vec::with_capacity(minimal_masks.len());
    let mut ranked_entries: Vec<(BigInt, Vec<String>)> = Vec::new();
    for &mask in &minimal_masks {
        let mut obs_ids = Vec::new();
        let mut removals = Vec::new();
        let mut cost_sum = BigInt::zero();
        for (oi, decl) in obs_decls.iter().enumerate() {
            let bit = 1u64 << oi;
            if (mask & bit) == 0 {
                continue;
            }
            obs_ids.push(decl.id.clone());
            if let Some(c) = &decl.cost {
                cost_sum += c;
            }
            let reduced = mask & !bit;
            let (&unsep_mask, &(rep_ci, rep_pass, rep_fail)) = unique_masks
                .iter()
                .find(|&&dm| (dm & reduced) == 0)
                .and_then(|dm| mask_to_rep.get_key_value(dm))
                .expect("minimality guarantees at least one unseparated pair upon single removal");
            let unsep = build_summary(unsep_mask, rep_ci, rep_pass, rep_fail);
            removals.push(RemovalCounterexample {
                removed_observation: decl.id.clone(),
                unseparated_pair: unsep,
            });
        }
        let total_cost_str = has_costs.then(|| cost_sum.to_string());
        if has_costs {
            ranked_entries.push((cost_sum, obs_ids.clone()));
        }
        minimal_sets.push(MinimalObservationSet {
            observations: obs_ids,
            total_cost: total_cost_str,
            removal_counterexamples: removals,
        });
    }

    ranked_entries.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    let cost_ranked_sets = ranked_entries
        .into_iter()
        .enumerate()
        .map(|(idx, (cost, obs_ids))| CostRankedObservationSet {
            rank: idx + 1,
            observations: obs_ids,
            total_cost: cost.to_string(),
        })
        .collect();

    let pair_summaries: Vec<DistinguishingPairSummary> = pair_records
        .iter()
        .take(max_pairs.unwrap_or(usize::MAX))
        .map(|&(dm, ci, p, f)| build_summary(dm, ci, p, f))
        .collect();

    SolverOutcome {
        verdict: Verdict::Established,
        coeff_domain,
        point_domain,
        applicability: checks,
        provenance,
        residual_ideal: vec![],
        empty_witness: None,
        restored: None,
        interaction: None,
        detail: SolverDetail::Observations(Box::new(ObservationOutcomeDetail {
            sufficient: true,
            distinguishing_pair_count: pair_count,
            distinguishing_pairs: pair_summaries,
            insufficiency_witness: None,
            minimal_sufficient_sets: minimal_sets,
            cost_ranked_sets,
            law_readout_comparison: law_readout_cmp,
        })),
    }
}

fn enumerate_all_minimal_hitting_sets(
    m_obs: usize,
    unique_masks: &[u64],
) -> Result<Vec<u64>, SilenceReason> {
    let mut minimal_masks: Vec<u64> = Vec::new();
    let mut visited = 0usize;
    for size in 1..=m_obs {
        let mut indices: Vec<usize> = (0..size).collect();
        loop {
            visited += 1;
            if visited & 63 == 0 {
                crate::control::check_cancelled_silence("minimal observation subset search")?;
            }
            let max_subset_steps = crate::control::limit_get(|l| l.max_subset_steps);
            if visited > max_subset_steps {
                return Err(SilenceReason::ResourceLimitExceeded {
                    limit_name: "max_subset_steps".to_owned(),
                    limit: max_subset_steps as u64,
                    observed: visited as u64,
                    detail: format!(
                        "minimal observation subset search exceeded step limit ({max_subset_steps})"
                    ),
                });
            }
            let mut mask: u64 = 0;
            for &idx in &indices {
                mask |= 1u64 << idx;
            }
            if minimal_masks.iter().all(|&min| (mask & min) != min)
                && unique_masks.iter().all(|&dm| (dm & mask) != 0)
            {
                minimal_masks.push(mask);
            }
            if !next_combination(&mut indices, m_obs) {
                break;
            }
        }
    }
    Ok(minimal_masks)
}

fn next_combination(indices: &mut [usize], n: usize) -> bool {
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

fn compute_law_readout_comparison(
    task: &CheckedObservationTask,
    u_vars: &VarOrder,
    u_list: &[EnumRealization],
    domain: &CoeffDomain,
    no_distinguishing_pairs: bool,
) -> Result<Option<LawReadoutAdequacyComparison>, SilenceReason> {
    let Some(lr) = task.law_readout() else {
        return Ok(None);
    };
    let mut first_val: Option<Vec<ScalarVal>> = None;
    let mut constant_on_fiber = true;
    for u in u_list {
        let val: Vec<ScalarVal> = lr
            .components
            .iter()
            .map(|c| eval_expr_at(&c.expr, u_vars, &u.values, domain))
            .collect::<Result<Vec<_>, _>>()?;
        if let Some(prev) = &first_val {
            if prev != &val {
                constant_on_fiber = false;
                break;
            }
        } else {
            first_val = Some(val);
        }
    }
    let detail = if constant_on_fiber && !no_distinguishing_pairs {
        format!(
            "coarse reading is adequate for constant Law readout `{}` on U_b, but insufficient for shared decision chi_E without separating observations",
            lr.name
        )
    } else if constant_on_fiber && no_distinguishing_pairs {
        format!(
            "coarse reading is adequate for both Law readout `{}` and decision chi_E on U_b",
            lr.name
        )
    } else {
        format!(
            "coarse reading is NOT constant on Law readout `{}` across U_b",
            lr.name
        )
    };
    Ok(Some(LawReadoutAdequacyComparison {
        readout_name: lr.name.clone(),
        coarse_adequate_for_law_readout: constant_on_fiber,
        coarse_adequate_for_decision: no_distinguishing_pairs,
        detail,
    }))
}

fn build_obs_provenance(task: &CheckedObservationTask, family: &CheckedFamilySpec) -> Provenance {
    let mut origins = collect_family_origins(family);
    for src in &task.provenance().origins {
        if !origins.contains(src) {
            origins.push(src.clone());
        }
    }
    for o in task.observations() {
        if !origins.contains(&o.origin) {
            origins.push(o.origin.clone());
        }
    }
    Provenance::new(origins, vec![MathClause::G142G5, MathClause::G142G6])
}

fn undetermined_obs(
    coeff_domain: CoeffDomain,
    point_domain: PointDomain,
    applicability: Vec<ApplicabilityCheck>,
    provenance: Provenance,
    reason: SilenceReason,
) -> SolverOutcome {
    SolverOutcome {
        verdict: Verdict::Undetermined(reason),
        coeff_domain,
        point_domain,
        applicability,
        provenance,
        residual_ideal: vec![],
        empty_witness: None,
        restored: None,
        interaction: None,
        detail: SolverDetail::None,
    }
}
