//! AAT 第19章後半（多源統合と高次構造衝突・最小由来支持・費用最小化・採用後安定性・検証不一致再評価）
//! の計算核（`shigure_multisource`）。

use crate::algebra::hitting_set::{
    HittingSetInput, HittingSetOutcome, enumerate_minimal_hitting_sets, verify_minimal_hitting_sets,
};
use crate::algebra::scalar::{Rat, RingCoeff};
use crate::ir::multisource::{
    CandidateRecordSpec, CheckedMultisourceTask, SupportGoalFormula, SupportGoalSpec,
};
use crate::ir::provenance::{MathClause, OriginKind, Provenance};
use crate::ir::result::revision_multisource::{
    MultisourceOutcomeDetail, MultisourceTriageItem, SupportCostEntry, SupportGoalDetail,
};
use crate::ir::result::{
    ApplicabilityCheck, ReevalCheck, SilenceReason, SolverDetail, SolverOutcome, Verdict,
};
use crate::ir::revision::{RevisionConstraintSpec, RevisionCoordSpec};
use crate::ir::term::CoeffDomain;
use crate::solver::coord_completions::{
    CompiledCoordSpace, enumerate_coord_completions_with_limit, has_coord_completion,
};
use crate::solver::partial_affine::scalar_to_rat;
use crate::solver::revision::{NormScalar, point_domain_for};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn map_hitting_set_algebra_error(
    err: crate::algebra::poly::AlgebraError,
) -> SilenceReason {
    SilenceReason::from_algebra_with(err, |other| SilenceReason::FiniteEnumerationOutOfScope {
        detail: format!("{other:?}"),
    })
}

/// `shigure_multisource`（第19章後半）の計算核入口。
pub fn solve_multisource_task(task: &CheckedMultisourceTask) -> SolverOutcome {
    let provenance = with_ch19_multi_clauses(task.provenance());
    let coeff_domain = task.coeff_domain().clone();
    let point_domain = point_domain_for(&coeff_domain);
    let runner = crate::solver::runner::TaskRunner::from_provenance(
        "multisource",
        coeff_domain.clone(),
        point_domain,
        provenance,
    );
    runner.run(|r| {
        r.require_observed(
            task.undeclared_unobserved_slots(),
            MathClause::AatCh19Thm19Dot9,
        )?;
        let (verdict, detail) = solve_multisource_inner(task, &coeff_domain, r.checks_mut())?;
        Ok((verdict, SolverDetail::Multisource(Box::new(detail))))
    })
}

struct NormalizedSource {
    id: String,
    assignments: Vec<(String, NormScalar)>,
    forbidden: Vec<(String, NormScalar)>,
    extra_constraints: Vec<RevisionConstraintSpec>,
}

fn solve_multisource_inner(
    task: &CheckedMultisourceTask,
    domain: &CoeffDomain,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<(Verdict, MultisourceOutcomeDetail), SilenceReason> {
    let mut norm_sources = Vec::with_capacity(task.sources().len());
    for src in task.sources() {
        let assignments = src
            .assignments
            .iter()
            .map(|(k, v)| Ok((k.clone(), NormScalar::from_lit(v, domain)?)))
            .collect::<Result<Vec<_>, SilenceReason>>()?;
        let forbidden = src
            .forbidden_values
            .iter()
            .map(|(k, v)| Ok((k.clone(), NormScalar::from_lit(v, domain)?)))
            .collect::<Result<Vec<_>, SilenceReason>>()?;
        norm_sources.push(NormalizedSource {
            id: src.source_id.clone(),
            assignments,
            forbidden,
            extra_constraints: src.extra_constraints.clone(),
        });
    }

    let compiled_space = CompiledCoordSpace::compile(task.coords(), domain)?;

    let check_subset_consistent = |indices: &[usize]| -> Result<bool, SilenceReason> {
        let mut assigns = Vec::new();
        let mut forbids = Vec::new();
        let mut cons: Vec<&RevisionConstraintSpec> = task.background_constraints().iter().collect();
        for &idx in indices {
            let s = &norm_sources[idx];
            assigns.extend(s.assignments.iter().cloned());
            forbids.extend(s.forbidden.iter().cloned());
            cons.extend(s.extra_constraints.iter());
        }
        has_coord_completion(
            &compiled_space,
            &assigns,
            &forbids,
            &cons,
            domain,
            crate::control::limit_get(|l| l.max_support_completions),
            "max_support_completions",
        )
    };

    // 定理 19.9: サイズ昇順（k = 0..=m）で包含極小衝突集合を有限列挙する
    let m = norm_sources.len();
    let limits = crate::limits::active_limits();
    let max_steps = crate::solver::runner::resolve_limit(
        task.max_sources_subset_steps(),
        limits.max_hitting_set_steps,
    );
    let max_results =
        crate::solver::runner::resolve_limit(task.max_results(), limits.max_hitting_set_results);
    let mut steps = 0usize;
    let mut minimal_conflict_idx: Vec<Vec<usize>> = Vec::new();
    let all_indices: Vec<usize> = (0..m).collect();
    let mut eligible_indices: Vec<usize> = (0..m).collect();

    for size in 0..=m {
        if size == 0 || size == 1 {
            let mut current = Vec::with_capacity(size);
            let mut size_conflicts = Vec::new();
            let mut state = SubsetEnumState {
                cur: &mut current,
                steps: &mut steps,
                out: &mut size_conflicts,
            };
            enumerate_size_subsets(
                &SubsetEnumCfg {
                    universe: &all_indices,
                    max_steps,
                    max_results,
                    discovered: &minimal_conflict_idx,
                    is_consistent: &check_subset_consistent,
                },
                0,
                size,
                &mut state,
            )?;
            minimal_conflict_idx.extend(size_conflicts);
            if size == 0 && !minimal_conflict_idx.is_empty() {
                // 空部分集合が既に不整合なら他のどの非空部分集合も極小でない
                break;
            }
            if size == 1 {
                let singletons: BTreeSet<usize> = minimal_conflict_idx
                    .iter()
                    .filter(|c| c.len() == 1)
                    .map(|c| c[0])
                    .collect();
                eligible_indices.retain(|idx| !singletons.contains(idx));
            }
        } else {
            if size > eligible_indices.len() {
                break;
            }
            let mut current = Vec::with_capacity(size);
            let mut size_conflicts = Vec::new();
            let mut state = SubsetEnumState {
                cur: &mut current,
                steps: &mut steps,
                out: &mut size_conflicts,
            };
            enumerate_size_subsets(
                &SubsetEnumCfg {
                    universe: &eligible_indices,
                    max_steps,
                    max_results,
                    discovered: &minimal_conflict_idx,
                    is_consistent: &check_subset_consistent,
                },
                0,
                size,
                &mut state,
            )?;
            minimal_conflict_idx.extend(size_conflicts);
        }
    }

    let mut minimal_conflict_sets: Vec<Vec<String>> = minimal_conflict_idx
        .iter()
        .map(|idxs| {
            let mut ids: Vec<String> = idxs.iter().map(|&i| norm_sources[i].id.clone()).collect();
            ids.sort();
            ids
        })
        .collect();
    minimal_conflict_sets.sort();

    // 独立検証: 全報告衝突集合は不整合であり、各 1 要素除去は整合する
    let mut minimal_conflicts_verified = true;
    for c_idx in &minimal_conflict_idx {
        if check_subset_consistent(c_idx)? {
            minimal_conflicts_verified = false;
            break;
        }
        for pos in 0..c_idx.len() {
            let sub: Vec<usize> = c_idx
                .iter()
                .enumerate()
                .filter(|(p, _)| *p != pos)
                .map(|(_, &v)| v)
                .collect();
            if !check_subset_consistent(&sub)? {
                minimal_conflicts_verified = false;
                break;
            }
        }
    }

    let all_sources_consistent = minimal_conflict_idx.is_empty();
    let pairwise_consistent = !minimal_conflict_idx.iter().any(|c| c.len() <= 2);

    checks.push(ApplicabilityCheck::passed(
        "multisource_minimal_conflicts_enumerated",
        MathClause::AatCh19Thm19Dot9,
    ));

    let support_goal = match task.support_goal() {
        Some(sg) => Some(analyze_support_goal(task, sg, domain, checks)?),
        None => None,
    };

    let support_failed = support_goal.as_ref().is_some_and(|sg| {
        sg.minimal_supports.is_empty() || !sg.reevaluation.as_ref().is_none_or(|r| r.matched)
    });

    let triage_items = build_triage_items(task, &minimal_conflict_sets, support_goal.as_ref());

    let verdict = if !all_sources_consistent || !minimal_conflicts_verified || support_failed {
        Verdict::Refuted
    } else {
        Verdict::Established
    };

    Ok((
        verdict,
        MultisourceOutcomeDetail {
            pairwise_consistent,
            all_sources_consistent,
            minimal_conflict_sets,
            minimal_conflicts_verified,
            support_goal,
            triage_items,
        },
    ))
}

fn is_sorted_subset(needle: &[usize], haystack: &[usize]) -> bool {
    let mut hi = 0usize;
    for &x in needle {
        while hi < haystack.len() && haystack[hi] < x {
            hi += 1;
        }
        if hi == haystack.len() || haystack[hi] != x {
            return false;
        }
        hi += 1;
    }
    true
}

struct SubsetEnumCfg<'a, F> {
    universe: &'a [usize],
    max_steps: usize,
    max_results: usize,
    discovered: &'a [Vec<usize>],
    is_consistent: &'a F,
}

struct SubsetEnumState<'a> {
    cur: &'a mut Vec<usize>,
    steps: &'a mut usize,
    out: &'a mut Vec<Vec<usize>>,
}

fn enumerate_size_subsets<F>(
    cfg: &SubsetEnumCfg<'_, F>,
    start: usize,
    remaining: usize,
    state: &mut SubsetEnumState<'_>,
) -> Result<(), SilenceReason>
where
    F: Fn(&[usize]) -> Result<bool, SilenceReason>,
{
    // 既出の極小衝突集合を含む部分木はすべて非極小のため即枝刈り（ヒープ確保なし）
    if cfg
        .discovered
        .iter()
        .any(|prev| is_sorted_subset(prev, state.cur))
    {
        return Ok(());
    }
    *state.steps += 1;
    if *state.steps & 63 == 0 {
        crate::control::check_cancelled_silence("source subset enumeration")?;
    }
    if *state.steps > cfg.max_steps {
        return Err(SilenceReason::ResourceLimitExceeded {
            limit_name: "max_hitting_set_steps".to_owned(),
            limit: cfg.max_steps as u64,
            observed: *state.steps as u64,
            detail: format!(
                "source subset enumeration exceeded max_steps ({})",
                cfg.max_steps
            ),
        });
    }
    if remaining == 0 {
        if !(cfg.is_consistent)(state.cur)? {
            if cfg.discovered.len() + state.out.len() >= cfg.max_results {
                return Err(SilenceReason::ResourceLimitExceeded {
                    limit_name: "max_hitting_set_results".to_owned(),
                    limit: cfg.max_results as u64,
                    observed: (cfg.discovered.len() + state.out.len() + 1) as u64,
                    detail: format!(
                        "minimal conflict sets exceeded max_results ({})",
                        cfg.max_results
                    ),
                });
            }
            state.out.push(state.cur.clone());
        }
        return Ok(());
    }
    if start + remaining > cfg.universe.len() {
        return Ok(());
    }
    for i in start..=(cfg.universe.len() - remaining) {
        state.cur.push(cfg.universe[i]);
        enumerate_size_subsets(cfg, i + 1, remaining - 1, state)?;
        state.cur.pop();
    }
    Ok(())
}

struct NormalizedCandidate {
    spec: CandidateRecordSpec,
    norm_val: NormScalar,
    cost_rat: Option<Rat>,
}

fn analyze_support_goal(
    task: &CheckedMultisourceTask,
    sg: &SupportGoalSpec,
    domain: &CoeffDomain,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<SupportGoalDetail, SilenceReason> {
    let limits = crate::limits::active_limits();
    let max_steps = crate::solver::runner::resolve_limit(
        task.max_sources_subset_steps(),
        limits.max_hitting_set_steps,
    );
    let max_results =
        crate::solver::runner::resolve_limit(task.max_results(), limits.max_hitting_set_results);
    let trusted: Vec<(String, NormScalar)> = sg
        .trusted_assignments
        .iter()
        .map(|(k, v)| Ok((k.clone(), NormScalar::from_lit(v, domain)?)))
        .collect::<Result<_, SilenceReason>>()?;

    let cands: Vec<NormalizedCandidate> = sg
        .candidates
        .iter()
        .map(|c| {
            let norm_val = NormScalar::from_lit(&c.value, domain)?;
            let cost_rat = c.cost.as_ref().map(scalar_to_rat);
            Ok(NormalizedCandidate {
                spec: c.clone(),
                norm_val,
                cost_rat,
            })
        })
        .collect::<Result<_, SilenceReason>>()?;

    let (
        all_candidates_consistent,
        minimal_supports,
        min_cost_supports,
        insufficiency_witness,
        reeval_matched,
        reeval_detail,
    ) = solve_support_instance(SupportInstanceInput {
        coords: task.coords(),
        bg_constraints: task.background_constraints(),
        trusted: &trusted,
        cands: &cands,
        goal: &sg.goal,
        expected_truth: sg.expected_truth,
        check_stability: sg.check_post_adoption_stability,
        domain,
        max_steps,
        max_results,
    })?;

    checks.push(ApplicabilityCheck::passed(
        "minimal_provenance_support_computed",
        MathClause::AatCh19Thm19Dot11,
    ));

    // 命題 19.12: verified_actual_value が候補と異なる場合は実測値で改訂再計算
    let mut post_verification_reeval_needed = false;
    let mut revised_trusted = trusted.clone();
    let mut remaining_cands = Vec::new();
    for nc in &cands {
        if let Some(actual) = &nc.spec.verified_actual_value {
            let actual_norm = NormScalar::from_lit(actual, domain)?;
            if actual_norm != nc.norm_val {
                post_verification_reeval_needed = true;
                revised_trusted.push((nc.spec.coord.clone(), actual_norm));
            } else {
                // 一致して検証済みとなった候補も改訂後 T' へ固定
                revised_trusted.push((nc.spec.coord.clone(), actual_norm));
            }
        } else {
            remaining_cands.push(NormalizedCandidate {
                spec: nc.spec.clone(),
                norm_val: nc.norm_val.clone(),
                cost_rat: nc.cost_rat.clone(),
            });
        }
    }

    let post_verification_minimal_supports = if post_verification_reeval_needed {
        let (_, post_min, _, _, _, _) = solve_support_instance(SupportInstanceInput {
            coords: task.coords(),
            bg_constraints: task.background_constraints(),
            trusted: &revised_trusted,
            cands: &remaining_cands,
            goal: &sg.goal,
            expected_truth: sg.expected_truth,
            check_stability: sg.check_post_adoption_stability,
            domain,
            max_steps,
            max_results,
        })?;
        Some(post_min)
    } else {
        None
    };

    Ok(SupportGoalDetail {
        all_candidates_consistent,
        minimal_supports,
        min_cost_supports,
        insufficiency_witness,
        post_verification_reeval_needed,
        post_verification_minimal_supports,
        reevaluation: Some(ReevalCheck {
            checked: true,
            matched: reeval_matched,
            detail: reeval_detail,
        }),
    })
}

type SupportRunOutput = (
    bool,
    Vec<SupportCostEntry>,
    Vec<SupportCostEntry>,
    Option<BTreeMap<String, String>>,
    bool,
    String,
);

struct SupportInstanceInput<'a> {
    coords: &'a [RevisionCoordSpec],
    bg_constraints: &'a [RevisionConstraintSpec],
    trusted: &'a [(String, NormScalar)],
    cands: &'a [NormalizedCandidate],
    goal: &'a SupportGoalFormula,
    expected_truth: bool,
    check_stability: bool,
    domain: &'a CoeffDomain,
    max_steps: usize,
    max_results: usize,
}

fn solve_support_instance(
    input: SupportInstanceInput<'_>,
) -> Result<SupportRunOutput, SilenceReason> {
    let SupportInstanceInput {
        coords,
        bg_constraints,
        trusted,
        cands,
        goal,
        expected_truth,
        check_stability,
        domain,
        max_steps,
        max_results,
    } = input;
    let cons_refs: Vec<&RevisionConstraintSpec> = bg_constraints.iter().collect();

    let comp_bg: &[&RevisionConstraintSpec] = match goal {
        SupportGoalFormula::AllConstraints(_) => &[],
        _ => &cons_refs,
    };

    let mut all_assigns = trusted.to_vec();
    for c in cands {
        all_assigns.push((c.spec.coord.clone(), c.norm_val.clone()));
    }
    let max_support_completions = crate::control::limit_get(|l| l.max_support_completions);
    let comp_ti = enumerate_coord_completions_with_limit(
        coords,
        &all_assigns,
        &[],
        comp_bg,
        domain,
        max_support_completions,
        "max_support_completions",
    )?;
    let all_candidates_consistent = !comp_ti.is_empty();

    let comp_t = enumerate_coord_completions_with_limit(
        coords,
        trusted,
        &[],
        comp_bg,
        domain,
        max_support_completions,
        "max_support_completions",
    )?;
    if comp_t.is_empty() {
        return Ok((
            all_candidates_consistent,
            vec![],
            vec![],
            None,
            true,
            "trusted base presentation is inconsistent; goal holds vacuously".to_owned(),
        ));
    }

    let mut hyperedges = Vec::new();
    let mut insufficiency_witness = None;
    for a in &comp_t {
        if eval_goal(goal, a, domain)? != expected_truth {
            let edge: Vec<String> = cands
                .iter()
                .filter(|c| a.get(&c.spec.coord) != Some(&c.norm_val))
                .map(|c| c.spec.id.clone())
                .collect();
            if edge.is_empty() && insufficiency_witness.is_none() {
                insufficiency_witness = Some(
                    a.iter()
                        .map(|(k, v)| (k.clone(), v.display_str()))
                        .collect(),
                );
            }
            hyperedges.push(edge);
        }
    }

    let universe: Vec<String> = cands.iter().map(|c| c.spec.id.clone()).collect();
    let hs = enumerate_minimal_hitting_sets(&HittingSetInput {
        universe,
        hyperedges: hyperedges.clone(),
        weights: None,
        max_steps,
        max_results,
    })
    .map_err(map_hitting_set_algebra_error)?;

    let raw_sets = match hs {
        HittingSetOutcome::EmptyHyperedge { .. } => vec![],
        HittingSetOutcome::Enumerated {
            minimal_sets,
            verified,
            ..
        } => {
            if !verified || !verify_minimal_hitting_sets(&hyperedges, &minimal_sets) {
                return Err(SilenceReason::FiniteEnumerationOutOfScope {
                    detail: "minimal hitting sets verification failed for support goal".to_owned(),
                });
            }
            minimal_sets
        }
    };

    let cand_by_id: BTreeMap<&str, &NormalizedCandidate> =
        cands.iter().map(|c| (c.spec.id.as_str(), c)).collect();

    let eval_support = |support: &[String]| -> Result<(bool, bool), SilenceReason> {
        let mut s_assigns = trusted.to_vec();
        for sid in support {
            let nc = cand_by_id[sid.as_str()];
            s_assigns.push((nc.spec.coord.clone(), nc.norm_val.clone()));
        }
        let comps = enumerate_coord_completions_with_limit(
            coords,
            &s_assigns,
            &[],
            comp_bg,
            domain,
            max_support_completions,
            "max_support_completions",
        )?;
        if comps.is_empty() {
            return Ok((false, false));
        }
        for a in &comps {
            if eval_goal(goal, a, domain)? != expected_truth {
                return Ok((true, false));
            }
        }
        Ok((true, true))
    };

    let mut minimal_supports = Vec::new();
    let mut cost_pairs: Vec<(Option<Rat>, usize)> = Vec::new();
    let mut reeval_matched = true;

    for s in raw_sets {
        let (nonempty, goal_ok) = eval_support(&s)?;
        if !nonempty {
            // 候補全体が非整合のとき、空補完となる支持は採用しない（第19章 式 19.7 ただし書き）
            continue;
        }
        if !goal_ok {
            reeval_matched = false;
        }
        // 包含極小性の独立検算: いずれの 1 要素削除でも目標確定性が崩れること
        for pos in 0..s.len() {
            let reduced: Vec<String> = s
                .iter()
                .enumerate()
                .filter(|(p, _)| *p != pos)
                .map(|(_, id)| id.clone())
                .collect();
            let (r_nonempty, r_goal) = eval_support(&reduced)?;
            if r_nonempty && r_goal {
                reeval_matched = false;
            }
        }

        let stability_verified = if check_stability {
            verify_post_adoption_stability(
                &StabilityCheckCtx {
                    coords,
                    cons_refs: comp_bg,
                    goal,
                    expected_truth,
                    domain,
                    max_steps,
                },
                trusted,
                cands,
                &cand_by_id,
                &s,
            )?
        } else {
            goal_ok
        };
        if check_stability && !stability_verified {
            reeval_matched = false;
        }

        let total_cost_rat = if !cands.is_empty() && cands.iter().all(|c| c.cost_rat.is_some()) {
            let mut sum = Rat::zero();
            for sid in &s {
                if let Some(r) = &cand_by_id[sid.as_str()].cost_rat {
                    sum = sum.add_ref(r);
                }
            }
            Some(sum)
        } else {
            None
        };
        let total_cost = total_cost_rat.as_ref().map(ToString::to_string);
        cost_pairs.push((total_cost_rat, minimal_supports.len()));
        minimal_supports.push(SupportCostEntry {
            support: s,
            total_cost,
            stability_verified,
        });
    }

    let min_cost_supports = if let Some(min_r) = cost_pairs
        .iter()
        .filter_map(|(r, _)| r.as_ref())
        .min()
        .cloned()
    {
        cost_pairs
            .iter()
            .filter_map(|(r, idx)| {
                r.as_ref()
                    .filter(|v| **v == min_r)
                    .map(|_| minimal_supports[*idx].clone())
            })
            .collect()
    } else {
        minimal_supports.clone()
    };

    let detail = format!(
        "minimal_supports={}, all_candidates_consistent={all_candidates_consistent}, reeval_matched={reeval_matched}",
        minimal_supports.len()
    );
    Ok((
        all_candidates_consistent,
        minimal_supports,
        min_cost_supports,
        insufficiency_witness,
        reeval_matched,
        detail,
    ))
}

struct StabilityCheckCtx<'a> {
    coords: &'a [RevisionCoordSpec],
    cons_refs: &'a [&'a RevisionConstraintSpec],
    goal: &'a SupportGoalFormula,
    expected_truth: bool,
    domain: &'a CoeffDomain,
    max_steps: usize,
}

struct StabilityRecState<'a> {
    states_checked: usize,
    extra_pos: Vec<(String, NormScalar)>,
    extra_neg: Vec<(String, NormScalar)>,
    base_assigns: &'a [(String, NormScalar)],
}

fn verify_post_adoption_stability(
    ctx: &StabilityCheckCtx<'_>,
    trusted: &[(String, NormScalar)],
    cands: &[NormalizedCandidate],
    cand_by_id: &BTreeMap<&str, &NormalizedCandidate>,
    support: &[String],
) -> Result<bool, SilenceReason> {
    let support_set: BTreeSet<&str> = support.iter().map(String::as_str).collect();
    let mut base_assigns = trusted.to_vec();
    for sid in support {
        let nc = cand_by_id[sid.as_str()];
        base_assigns.push((nc.spec.coord.clone(), nc.norm_val.clone()));
    }
    let rem: Vec<&NormalizedCandidate> = cands
        .iter()
        .filter(|c| !support_set.contains(c.spec.id.as_str()))
        .collect();

    // 残余候補の 3 状態（不問 / 成立採用 / 不成立反証）について整合する範囲ですべて安定性を検証
    let mut state = StabilityRecState {
        states_checked: 0,
        extra_pos: Vec::new(),
        extra_neg: Vec::new(),
        base_assigns: &base_assigns,
    };
    check_stability_rec(ctx, 0, &rem, &mut state)
}

fn check_stability_rec(
    ctx: &StabilityCheckCtx<'_>,
    idx: usize,
    rem: &[&NormalizedCandidate],
    state: &mut StabilityRecState<'_>,
) -> Result<bool, SilenceReason> {
    state.states_checked += 1;
    if state.states_checked > ctx.max_steps {
        return Err(SilenceReason::ResourceLimitExceeded {
            limit_name: "max_hitting_set_steps".to_owned(),
            limit: ctx.max_steps as u64,
            observed: state.states_checked as u64,
            detail: format!(
                "post-adoption stability checks exceeded max_steps ({})",
                ctx.max_steps
            ),
        });
    }
    if idx == rem.len() {
        let mut assigns = state.base_assigns.to_vec();
        assigns.extend(state.extra_pos.iter().cloned());
        let comps = enumerate_coord_completions_with_limit(
            ctx.coords,
            &assigns,
            &state.extra_neg,
            ctx.cons_refs,
            ctx.domain,
            crate::control::limit_get(|l| l.max_support_completions),
            "max_support_completions",
        )?;
        for a in &comps {
            if eval_goal(ctx.goal, a, ctx.domain)? != ctx.expected_truth {
                return Ok(false);
            }
        }
        return Ok(true);
    }

    // 0: 撤回・不問, 1: 成立確認, 2: 不成立反証
    if !check_stability_rec(ctx, idx + 1, rem, state)? {
        return Ok(false);
    }
    let c = rem[idx];
    state
        .extra_pos
        .push((c.spec.coord.clone(), c.norm_val.clone()));
    let pos_ok = check_stability_rec(ctx, idx + 1, rem, state)?;
    state.extra_pos.pop();
    if !pos_ok {
        return Ok(false);
    }

    state
        .extra_neg
        .push((c.spec.coord.clone(), c.norm_val.clone()));
    let neg_ok = check_stability_rec(ctx, idx + 1, rem, state)?;
    state.extra_neg.pop();
    Ok(neg_ok)
}

fn eval_goal(
    goal: &SupportGoalFormula,
    env: &BTreeMap<String, NormScalar>,
    domain: &CoeffDomain,
) -> Result<bool, SilenceReason> {
    match goal {
        SupportGoalFormula::CoordEquality(a, b) => Ok(env.get(a) == env.get(b)),
        SupportGoalFormula::CoordEqualsConst(c, lit) => {
            Ok(env.get(c) == Some(&NormScalar::from_lit(lit, domain)?))
        }
        SupportGoalFormula::AllConstraints(cons) => {
            for c in cons {
                if !crate::solver::revision::constraint_holds(c, env, domain)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
    }
}

fn with_ch19_multi_clauses(base: &Provenance) -> Provenance {
    let mut prov = base.clone();
    for clause in [MathClause::AatCh19Thm19Dot9, MathClause::AatCh19Thm19Dot11] {
        if !prov.clauses.contains(&clause) {
            prov.clauses.push(clause);
        }
    }
    prov
}

fn build_triage_items(
    task: &CheckedMultisourceTask,
    minimal_conflict_sets: &[Vec<String>],
    support_goal: Option<&SupportGoalDetail>,
) -> Vec<MultisourceTriageItem> {
    let source_kind: BTreeMap<&str, OriginKind> = task
        .sources()
        .iter()
        .map(|s| (s.source_id.as_str(), s.origin.kind))
        .collect();
    let mut cand_by_id: BTreeMap<&str, (&str, OriginKind)> = BTreeMap::new();
    let mut cands_by_origin: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    if let Some(sg_spec) = task.support_goal() {
        for c in &sg_spec.candidates {
            cand_by_id.insert(c.id.as_str(), (c.origin.origin_id.as_str(), c.origin.kind));
            cands_by_origin
                .entry(c.origin.origin_id.as_str())
                .or_default()
                .push(c.id.as_str());
        }
    }

    let mut items = Vec::new();
    for cset in minimal_conflict_sets {
        let mut kinds = BTreeSet::new();
        let mut cand_ids = BTreeSet::new();
        for sid in cset {
            if let Some(&k) = source_kind.get(sid.as_str()) {
                kinds.insert(k);
            }
            if let Some(list) = cands_by_origin.get(sid.as_str()) {
                for &cid in list {
                    cand_ids.insert(cid.to_owned());
                }
            } else if cand_by_id.contains_key(sid.as_str()) {
                cand_ids.insert(sid.clone());
            }
        }
        let has_llm = kinds.contains(&OriginKind::LlmCandidate);
        let priority = if has_llm {
            "high_llm_candidate"
        } else {
            "medium_conflict"
        };
        let reason = if has_llm {
            format!(
                "minimal conflict set involves unverified LLM candidate origin(s): {}",
                cset.join(", ")
            )
        } else {
            format!("minimal conflict set across sources: {}", cset.join(", "))
        };
        items.push(MultisourceTriageItem {
            priority: priority.to_owned(),
            kind: "conflict_set".to_owned(),
            source_ids: cset.clone(),
            candidate_ids: cand_ids.into_iter().collect(),
            origin_kinds: kinds.into_iter().collect(),
            reason,
            locations: Vec::new(),
        });
    }

    if let Some(sg) = support_goal {
        for sup in &sg.minimal_supports {
            if sup.support.is_empty() {
                continue;
            }
            let mut origins = BTreeSet::new();
            let mut kinds = BTreeSet::new();
            for cid in &sup.support {
                if let Some(&(oid, kind)) = cand_by_id.get(cid.as_str()) {
                    origins.insert(oid.to_owned());
                    kinds.insert(kind);
                }
            }
            let has_llm = kinds.contains(&OriginKind::LlmCandidate);
            let priority = if has_llm {
                "high_llm_candidate"
            } else {
                "low_unverified"
            };
            items.push(MultisourceTriageItem {
                priority: priority.to_owned(),
                kind: "support_candidate".to_owned(),
                source_ids: origins.into_iter().collect(),
                candidate_ids: sup.support.clone(),
                origin_kinds: kinds.into_iter().collect(),
                reason: format!(
                    "minimal candidate support requires verification: {}",
                    sup.support.join(", ")
                ),
                locations: Vec::new(),
            });
        }
        if let Some(witness) = &sg.insufficiency_witness {
            let mut all_cand_ids = Vec::new();
            let mut origins = BTreeSet::new();
            let mut kinds = BTreeSet::new();
            for (cid, (oid, kind)) in &cand_by_id {
                all_cand_ids.push((*cid).to_owned());
                origins.insert((*oid).to_owned());
                kinds.insert(*kind);
            }
            let has_llm = kinds.contains(&OriginKind::LlmCandidate);
            items.push(MultisourceTriageItem {
                priority: if has_llm {
                    "high_llm_candidate"
                } else {
                    "medium_conflict"
                }
                .to_owned(),
                kind: "insufficient_candidates".to_owned(),
                source_ids: origins.into_iter().collect(),
                candidate_ids: all_cand_ids,
                origin_kinds: kinds.into_iter().collect(),
                reason: format!(
                    "candidates are insufficient to support goal (witness has {} coord(s))",
                    witness.len()
                ),
                locations: Vec::new(),
            });
        }
    }

    fn prio_rank(p: &str) -> u8 {
        match p {
            "high_llm_candidate" => 0,
            "medium_conflict" => 1,
            _ => 2,
        }
    }
    items.sort_by(|a, b| {
        (
            prio_rank(&a.priority),
            &a.kind,
            &a.source_ids,
            &a.candidate_ids,
        )
            .cmp(&(
                prio_rank(&b.priority),
                &b.kind,
                &b.source_ids,
                &b.candidate_ids,
            ))
    });
    items
}
