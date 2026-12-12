//! AAT 第20章後半（§20.9–20.11）許容変更下の局所可視性・共有照合忠実性・最小公開補完
//! （`shigure_visibility`）計算核統合入口。

use super::visibility_affine::solve_affine;
use crate::algebra::hitting_set::{
    HittingSetInput, HittingSetOutcome, enumerate_minimal_hitting_sets,
};
use crate::algebra::scalar::{Rat, RingCoeff};
use crate::ir::provenance::{MathClause, Provenance};
use crate::ir::result::visibility::{
    FalseMatchCounterexample, ImageFactorizationSummary, PatchVisibilityResult,
    UnresolvedVisibilityCounterexample, VisibilityCounterexample, VisibilityOutcomeDetail,
    WeightedCompletionEntry,
};
use crate::ir::result::{
    ApplicabilityCheck, ReevalCheck, SilenceReason, SolverDetail, SolverOutcome, Verdict,
};
use crate::ir::visibility::{
    CheckedVisibilityTask, VisibilityTableCandidateKind, VisibilityTableCandidateSpec,
    VisibilityTablePatchSpec, VisibilityTableSharedSpec, VisibilityTableSpec,
};
use crate::solver::runner::TaskRunner;
use std::collections::{BTreeMap, HashMap};

/// `shigure_visibility` の計算核入口（AAT 第20章 §20.9–20.11）。
pub fn solve_visibility_task(task: &CheckedVisibilityTask) -> SolverOutcome {
    let domain = task.coeff_domain().clone();
    let spec = task.spec();
    let runner = TaskRunner::with_empty_clauses("visibility", domain.clone(), task.provenance());
    runner.run(|r| {
        r.require_observed(&spec.unobserved_slots, MathClause::G140P0Dot1)?;

        if spec.nonlinear_out_of_scope {
            r.fail(
                "affine_or_finite_visibility_scope",
                MathClause::AatCh20Set20Dot18,
                "nonlinear_out_of_scope",
            );
            return Err(SilenceReason::NonLinearRationalOrIntegerExistence {
                point_domain: r.point_domain().clone(),
                detail: "visibility completion handles finite tables and affine families; nonlinear infinite domain is outside decidable scope"
                    .to_owned(),
            });
        }
        r.check_passed(
            "affine_or_finite_visibility_scope",
            MathClause::AatCh20Set20Dot18,
        );

        let (checks, clauses) = r.checks_clauses_mut();
        let (detail, established) = if let Some(ft) = &spec.finite_table {
            solve_finite_table(ft, clauses, checks)?
        } else if let Some(af) = &spec.affine {
            solve_affine(af, &domain, clauses, checks)?
        } else {
            unreachable!("CheckedVisibilityTask guarantees exactly one of finite_table or affine")
        };

        let origins = collect_visibility_origins(task, &detail);
        r.add_origins(origins);
        let verdict = if established && detail.completion_exists && detail.reevaluation.matched {
            Verdict::Established
        } else {
            Verdict::Refuted
        };
        Ok((verdict, SolverDetail::Visibility(Box::new(detail))))
    })
}

fn collect_visibility_origins(
    task: &CheckedVisibilityTask,
    detail: &VisibilityOutcomeDetail,
) -> Vec<crate::ir::provenance::SourceRef> {
    let mut origins = task.provenance().origins.clone();
    if detail.initial_locally_visible && detail.initial_shared_faithful {
        return origins;
    }
    let selected: std::collections::HashSet<&str> = if detail.completion_exists {
        detail
            .minimal_completions
            .iter()
            .flat_map(|subset| subset.iter().map(String::as_str))
            .collect()
    } else {
        std::collections::HashSet::new()
    };
    let push_if_used =
        |id: &str, origin: &Provenance, origins: &mut Vec<crate::ir::provenance::SourceRef>| {
            let used = !detail.completion_exists || selected.contains(id);
            if used {
                for src in &origin.origins {
                    if !origins.contains(src) {
                        origins.push(src.clone());
                    }
                }
            }
        };
    let spec = task.spec();
    if let Some(ft) = &spec.finite_table {
        for cand in &ft.candidates {
            push_if_used(&cand.id, &cand.origin, &mut origins);
        }
    }
    if let Some(af) = &spec.affine {
        for cand in &af.candidates {
            push_if_used(&cand.id, &cand.origin, &mut origins);
        }
    }
    origins
}

// =========================================================================
// 有限表モードの厳密解法
// =========================================================================

pub(super) fn solve_finite_table(
    ft: &VisibilityTableSpec,
    clauses: &mut Vec<MathClause>,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<(VisibilityOutcomeDetail, bool), SilenceReason> {
    clauses.push(MathClause::AatCh20Set20Dot18);
    clauses.push(MathClause::AatCh20Const20Dot21);
    clauses.push(MathClause::AatCh20Set20Dot24);
    clauses.push(MathClause::AatCh20Thm20Dot25);

    let limits = crate::control::active_limits_rc();
    let total_rows: usize = ft.patches.iter().map(|p| p.rows.len()).sum();
    if total_rows > limits.max_visibility_table_rows {
        let detail = format!(
            "finite_table total rows {total_rows} exceeds max_visibility_table_rows ({})",
            limits.max_visibility_table_rows
        );
        checks.push(ApplicabilityCheck::failed(
            "visibility_table_row_cap",
            MathClause::AatCh20Set20Dot18,
            &detail,
        ));
        return Err(SilenceReason::ResourceLimitExceeded {
            limit_name: "max_visibility_table_rows".to_owned(),
            limit: limits.max_visibility_table_rows as u64,
            observed: total_rows as u64,
            detail,
        });
    }
    if ft.candidates.len() > limits.max_visibility_candidates {
        let detail = format!(
            "candidate count {} exceeds max_visibility_candidates ({})",
            ft.candidates.len(),
            limits.max_visibility_candidates
        );
        checks.push(ApplicabilityCheck::failed(
            "visibility_candidate_cap",
            MathClause::AatCh20Set20Dot24,
            &detail,
        ));
        return Err(SilenceReason::ResourceLimitExceeded {
            limit_name: "max_visibility_candidates".to_owned(),
            limit: limits.max_visibility_candidates as u64,
            observed: ft.candidates.len() as u64,
            detail,
        });
    }
    checks.push(ApplicabilityCheck::passed(
        "visibility_table_bounds",
        MathClause::AatCh20Set20Dot24,
    ));

    let empty_mask = vec![false; ft.candidates.len()];
    let (init_vis_results, init_vis_cxs) = eval_all_patches_visibility(ft, &empty_mask);
    let initial_locally_visible = init_vis_cxs.is_empty();

    let (empty_patches, init_false_matches) = eval_table_shared_matching(ft, &empty_mask)?;
    let initial_shared_faithful = init_false_matches.is_empty();
    let false_match_counterexample = init_false_matches.first().map(|(cx, _)| cx.clone());

    if !empty_patches.is_empty() {
        clauses.push(MathClause::AatCh20Prop20Dot26);
    }

    // 超グラフ構成: 不成立事象 b ごとに、分離する候補超辺 E_b を構築する。
    let mut hyperedges: Vec<Vec<String>> = Vec::new();
    let mut unresolved: Option<UnresolvedVisibilityCounterexample> = None;
    for (cx, edge) in &init_vis_cxs {
        if edge.is_empty() && unresolved.is_none() {
            unresolved = Some(UnresolvedVisibilityCounterexample::Visibility(cx.clone()));
        }
        hyperedges.push(edge.clone());
    }
    for (cx, edge) in &init_false_matches {
        if edge.is_empty() && unresolved.is_none() {
            unresolved = Some(UnresolvedVisibilityCounterexample::FalseMatch(cx.clone()));
        }
        hyperedges.push(edge.clone());
    }

    let weighted = ft.candidates.iter().all(|c| c.cost.is_some());

    if let Some(ucx) = unresolved {
        clauses.push(MathClause::AatCh20Ex20Dot27);
        let detail = VisibilityOutcomeDetail {
            mode: "finite_table".to_owned(),
            initial_locally_visible,
            initial_shared_faithful,
            patches: init_vis_results,
            empty_local_solution_patches: empty_patches,
            false_match_counterexample,
            completion_exists: false,
            minimal_completions: Vec::new(),
            min_cost_completions: Vec::new(),
            unresolved_counterexample: Some(ucx),
            reevaluation: ReevalCheck {
                checked: true,
                matched: true,
                detail: "verified empty hyperedge (unresolved counterexample under all candidates)"
                    .to_owned(),
            },
        };
        return Ok((detail, false));
    }

    if hyperedges.is_empty() {
        let min_cost_completions = if weighted {
            vec![WeightedCompletionEntry {
                candidates: Vec::new(),
                total_cost: "0".to_owned(),
            }]
        } else {
            Vec::new()
        };
        let detail = VisibilityOutcomeDetail {
            mode: "finite_table".to_owned(),
            initial_locally_visible,
            initial_shared_faithful,
            patches: init_vis_results,
            empty_local_solution_patches: empty_patches,
            false_match_counterexample,
            completion_exists: true,
            minimal_completions: vec![Vec::new()],
            min_cost_completions,
            unresolved_counterexample: None,
            reevaluation: ReevalCheck {
                checked: true,
                matched: true,
                detail:
                    "verified empty completion satisfies local visibility and shared faithfulness"
                        .to_owned(),
            },
        };
        return Ok((detail, true));
    }

    let universe: Vec<String> = ft.candidates.iter().map(|c| c.id.clone()).collect();
    let weights = if weighted {
        Some(
            ft.candidates
                .iter()
                .map(|c| (c.id.clone(), c.cost.clone().unwrap()))
                .collect::<BTreeMap<String, Rat>>(),
        )
    } else {
        None
    };

    let hs = enumerate_minimal_hitting_sets(&HittingSetInput {
        universe,
        hyperedges,
        weights,
        max_steps: limits.max_hitting_set_steps,
        max_results: limits.max_hitting_set_results,
    })
    .map_err(super::visibility_affine::map_algebra_err)?;

    let (minimal_sets, min_cost_sets) = match hs {
        HittingSetOutcome::EmptyHyperedge { edge_index } => {
            return Err(SilenceReason::FiniteEnumerationOutOfScope {
                detail: format!("unexpected empty hyperedge at index {edge_index}"),
            });
        }
        HittingSetOutcome::Enumerated {
            minimal_sets,
            min_cost_sets,
            ..
        } => (minimal_sets, min_cost_sets),
    };

    // 独立再評価検算: 全極小解 J が両条件を満たし、かつ任意の単元除去 J \ {j} で破綻することを確認。
    let reeval = verify_table_completions(ft, &minimal_sets)?;
    let min_cost_completions = min_cost_sets
        .into_iter()
        .map(|(candidates, total_cost)| WeightedCompletionEntry {
            candidates,
            total_cost: total_cost.to_string(),
        })
        .collect();

    let detail = VisibilityOutcomeDetail {
        mode: "finite_table".to_owned(),
        initial_locally_visible,
        initial_shared_faithful,
        patches: init_vis_results,
        empty_local_solution_patches: empty_patches,
        false_match_counterexample,
        completion_exists: true,
        minimal_completions: minimal_sets,
        min_cost_completions,
        unresolved_counterexample: None,
        reevaluation: reeval,
    };
    let matched = detail.reevaluation.matched;
    Ok((detail, matched))
}

fn row_local_readout(
    patch: &VisibilityTablePatchSpec,
    row_id: &str,
    base_pub_vals: &[String],
    shared: &[VisibilityTableSharedSpec],
    candidates: &[VisibilityTableCandidateSpec],
    active: &[bool],
) -> Vec<String> {
    let mut out = base_pub_vals.to_vec();
    for sr in shared {
        if sr.p1 == patch.id {
            out.extend(sr.left_map[row_id].iter().cloned());
        } else if sr.p2 == patch.id {
            out.extend(sr.right_map[row_id].iter().cloned());
        }
    }
    for (idx, cand) in candidates.iter().enumerate() {
        if !active[idx] {
            continue;
        }
        match &cand.kind {
            VisibilityTableCandidateKind::Local { patch: cp, map } if cp == &patch.id => {
                out.extend(map[row_id].iter().cloned());
            }
            VisibilityTableCandidateKind::Shared {
                p1,
                p2,
                left_map,
                right_map,
            } => {
                if p1 == &patch.id {
                    out.extend(left_map[row_id].iter().cloned());
                } else if p2 == &patch.id {
                    out.extend(right_map[row_id].iter().cloned());
                }
            }
            _ => {}
        }
    }
    out
}

fn candidate_touches_row_diff(
    cand: &VisibilityTableCandidateSpec,
    patch_id: &str,
    row_a: &str,
    row_b: &str,
) -> bool {
    match &cand.kind {
        VisibilityTableCandidateKind::Local { patch, map } if patch == patch_id => {
            map[row_a] != map[row_b]
        }
        VisibilityTableCandidateKind::Shared {
            p1,
            p2,
            left_map,
            right_map,
        } => {
            if p1 == patch_id {
                left_map[row_a] != left_map[row_b]
            } else if p2 == patch_id {
                right_map[row_a] != right_map[row_b]
            } else {
                false
            }
        }
        _ => false,
    }
}

fn eval_all_patches_visibility(
    ft: &VisibilityTableSpec,
    active: &[bool],
) -> (
    Vec<PatchVisibilityResult>,
    Vec<(VisibilityCounterexample, Vec<String>)>,
) {
    let mut patch_results = Vec::with_capacity(ft.patches.len());
    let mut failures = Vec::new();
    for patch in &ft.patches {
        let mut buckets: BTreeMap<Vec<String>, Vec<usize>> = BTreeMap::new();
        for (r_idx, row) in patch.rows.iter().enumerate() {
            let key = row_local_readout(
                patch,
                &row.id,
                &row.pub_vals,
                &ft.shared_readouts,
                &ft.candidates,
                active,
            );
            buckets.entry(key).or_default().push(r_idx);
        }

        let mut first_cx: Option<VisibilityCounterexample> = None;
        let mut table_map = Vec::with_capacity(buckets.len());
        let mut visible = true;

        for (key, idxs) in &buckets {
            let base_eval = &patch.rows[idxs[0]].eval;
            table_map.push((key.clone(), base_eval.clone()));
            for a_pos in 0..idxs.len() {
                for b_pos in (a_pos + 1)..idxs.len() {
                    let r1 = &patch.rows[idxs[a_pos]];
                    let r2 = &patch.rows[idxs[b_pos]];
                    if r1.eval == r2.eval {
                        continue;
                    }
                    visible = false;
                    let cx = VisibilityCounterexample {
                        patch_id: patch.id.clone(),
                        first_label: r1.id.clone(),
                        first_point: r1.values.clone(),
                        second_label: r2.id.clone(),
                        second_point: r2.values.clone(),
                        shared_readout_values: key.clone(),
                        first_eval: r1.eval.clone(),
                        second_eval: r2.eval.clone(),
                        verified: true,
                    };
                    if first_cx.is_none() {
                        first_cx = Some(cx.clone());
                    }
                    let sep: Vec<String> = ft
                        .candidates
                        .iter()
                        .enumerate()
                        .filter(|(c_idx, c)| {
                            !active[*c_idx]
                                && candidate_touches_row_diff(c, &patch.id, &r1.id, &r2.id)
                        })
                        .map(|(_, c)| c.id.clone())
                        .collect();
                    failures.push((cx, sep));
                }
            }
        }

        let local_solution_empty = patch.rows.iter().all(|r| !r.ok);
        patch_results.push(PatchVisibilityResult {
            patch_id: patch.id.clone(),
            locally_visible: visible,
            ambient_z_extension_exists: None,
            image_factorization: visible.then(|| ImageFactorizationSummary {
                ambient_linear: None,
                offset: Vec::new(),
                formula_rows: Vec::new(),
                table_map: Some(table_map),
                verified: true,
            }),
            visibility_counterexample: first_cx,
            local_solution_empty,
        });
    }
    (patch_results, failures)
}

struct TableSharedCheck {
    left_idx: usize,
    right_idx: usize,
    left_map: BTreeMap<String, Vec<String>>,
    right_map: BTreeMap<String, Vec<String>>,
}

type TableMatchingResult = (Vec<String>, Vec<(FalseMatchCounterexample, Vec<String>)>);

fn eval_table_shared_matching(
    ft: &VisibilityTableSpec,
    active: &[bool],
) -> Result<TableMatchingResult, SilenceReason> {
    let mut patch_pos: HashMap<&str, usize> = HashMap::new();
    let mut local_sols: Vec<Vec<usize>> = Vec::with_capacity(ft.patches.len());
    let mut empty_patches = Vec::new();
    for (p_idx, p) in ft.patches.iter().enumerate() {
        patch_pos.insert(&p.id, p_idx);
        let oks: Vec<usize> = p
            .rows
            .iter()
            .enumerate()
            .filter_map(|(r_idx, r)| r.ok.then_some(r_idx))
            .collect();
        if oks.is_empty() {
            empty_patches.push(p.id.clone());
        }
        local_sols.push(oks);
    }

    if !empty_patches.is_empty() {
        return Ok((empty_patches, Vec::new()));
    }

    let limits = crate::control::active_limits_rc();
    let mut prod: usize = 1;
    for oks in &local_sols {
        let Some(next) = prod.checked_mul(oks.len()) else {
            return Err(SilenceReason::ResourceLimitExceeded {
                limit_name: "max_enum_points".to_owned(),
                limit: limits.max_enum_points as u64,
                observed: u64::MAX,
                detail: "finite_table local solution product overflows usize".to_owned(),
            });
        };
        if next > limits.max_enum_points {
            return Err(SilenceReason::ResourceLimitExceeded {
                limit_name: "max_enum_points".to_owned(),
                limit: limits.max_enum_points as u64,
                observed: next as u64,
                detail: format!(
                    "finite_table local solution product {next} exceeds max_enum_points ({})",
                    limits.max_enum_points
                ),
            });
        }
        prod = next;
    }

    // 重なりインデックスを事前計算。
    let mut overlaps = Vec::new();
    for i in 0..ft.patches.len() {
        for j in (i + 1)..ft.patches.len() {
            for (ci, c) in ft.patches[i].coords.iter().enumerate() {
                if let Some(cj) = ft.patches[j].coords.iter().position(|x| x == c) {
                    overlaps.push((i, ci, j, cj, c.clone()));
                }
            }
        }
    }

    let mut active_checks: Vec<TableSharedCheck> = ft
        .shared_readouts
        .iter()
        .map(|sr| TableSharedCheck {
            left_idx: patch_pos[sr.p1.as_str()],
            right_idx: patch_pos[sr.p2.as_str()],
            left_map: sr.left_map.clone(),
            right_map: sr.right_map.clone(),
        })
        .collect();
    let mut shared_cands: Vec<(usize, String, TableSharedCheck)> = Vec::new();
    for (c_idx, cand) in ft.candidates.iter().enumerate() {
        if let VisibilityTableCandidateKind::Shared {
            p1,
            p2,
            left_map,
            right_map,
        } = &cand.kind
        {
            let chk = TableSharedCheck {
                left_idx: patch_pos[p1.as_str()],
                right_idx: patch_pos[p2.as_str()],
                left_map: left_map.clone(),
                right_map: right_map.clone(),
            };
            if active[c_idx] {
                active_checks.push(chk);
            } else {
                shared_cands.push((c_idx, cand.id.clone(), chk));
            }
        }
    }

    if ft.patches.is_empty() || local_sols.iter().any(Vec::is_empty) {
        return Ok((empty_patches, Vec::new()));
    }
    let mut indices = vec![0usize; ft.patches.len()];
    let mut false_matches = Vec::new();
    loop {
        let mut pub_ok = true;
        for chk in &active_checks {
            let l_rid =
                &ft.patches[chk.left_idx].rows[local_sols[chk.left_idx][indices[chk.left_idx]]].id;
            let r_rid = &ft.patches[chk.right_idx].rows
                [local_sols[chk.right_idx][indices[chk.right_idx]]]
                .id;
            if chk.left_map[l_rid] != chk.right_map[r_rid] {
                pub_ok = false;
                break;
            }
        }
        if pub_ok {
            let mut mismatch = None;
            for (i, ci, j, cj, coord) in &overlaps {
                let r_i = &ft.patches[*i].rows[local_sols[*i][indices[*i]]];
                let r_j = &ft.patches[*j].rows[local_sols[*j][indices[*j]]];
                if r_i.values[*ci] != r_j.values[*cj] {
                    mismatch = Some((
                        *i,
                        r_i.values[*ci].clone(),
                        *j,
                        r_j.values[*cj].clone(),
                        coord,
                    ));
                    break;
                }
            }
            if let Some((i, l_val, j, r_val, coord)) = mismatch {
                let mut selections = BTreeMap::new();
                let mut row_ids = BTreeMap::new();
                for (p_idx, p) in ft.patches.iter().enumerate() {
                    let row = &p.rows[local_sols[p_idx][indices[p_idx]]];
                    selections.insert(p.id.clone(), row.values.clone());
                    row_ids.insert(p.id.clone(), row.id.clone());
                }
                let sep: Vec<String> = shared_cands
                    .iter()
                    .filter(|(_, _, chk)| {
                        let l_rid = &ft.patches[chk.left_idx].rows
                            [local_sols[chk.left_idx][indices[chk.left_idx]]]
                            .id;
                        let r_rid = &ft.patches[chk.right_idx].rows
                            [local_sols[chk.right_idx][indices[chk.right_idx]]]
                            .id;
                        chk.left_map[l_rid] != chk.right_map[r_rid]
                    })
                    .map(|(_, cid, _)| cid.clone())
                    .collect();
                false_matches.push((
                    FalseMatchCounterexample {
                        local_selections: selections,
                        row_ids: Some(row_ids),
                        mismatched_coord: coord.clone(),
                        left_patch: ft.patches[i].id.clone(),
                        left_value: l_val,
                        right_patch: ft.patches[j].id.clone(),
                        right_value: r_val,
                        verified: true,
                    },
                    sep,
                ));
            }
        }

        // 辞書順で次タプルへ進める。
        let mut pos = ft.patches.len();
        while pos > 0 {
            pos -= 1;
            indices[pos] += 1;
            if indices[pos] < local_sols[pos].len() {
                break;
            }
            indices[pos] = 0;
            if pos == 0 {
                return Ok((empty_patches, false_matches));
            }
        }
    }
}

fn verify_table_completions(
    ft: &VisibilityTableSpec,
    minimal_sets: &[Vec<String>],
) -> Result<ReevalCheck, SilenceReason> {
    let cand_pos: HashMap<&str, usize> = ft
        .candidates
        .iter()
        .enumerate()
        .map(|(i, c)| (c.id.as_str(), i))
        .collect();
    for set in minimal_sets {
        let mut mask = vec![false; ft.candidates.len()];
        for cid in set {
            mask[cand_pos[cid.as_str()]] = true;
        }
        let (_, vis_cx) = eval_all_patches_visibility(ft, &mask);
        let (_, fm_cx) = eval_table_shared_matching(ft, &mask)?;
        if !vis_cx.is_empty() || !fm_cx.is_empty() {
            return Ok(ReevalCheck {
                checked: true,
                matched: false,
                detail: format!("completion {:?} failed independent sufficiency check", set),
            });
        }
        for drop_id in set {
            let mut sub_mask = mask.clone();
            sub_mask[cand_pos[drop_id.as_str()]] = false;
            let (_, sub_vis) = eval_all_patches_visibility(ft, &sub_mask);
            let (_, sub_fm) = eval_table_shared_matching(ft, &sub_mask)?;
            if sub_vis.is_empty() && sub_fm.is_empty() {
                return Ok(ReevalCheck {
                    checked: true,
                    matched: false,
                    detail: format!("completion {:?} is not minimal (can drop `{drop_id}`)", set),
                });
            }
        }
    }
    let _ = Rat::zero().coeff_is_zero();
    Ok(ReevalCheck {
        checked: true,
        matched: true,
        detail: format!(
            "independently verified {} minimal completion(s) for sufficiency and strict minimality",
            minimal_sets.len()
        ),
    })
}
