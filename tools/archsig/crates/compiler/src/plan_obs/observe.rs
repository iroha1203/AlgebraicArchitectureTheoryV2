//! Group B1・B2・B4: `--interpretation` に対する `--goal` 比較・`--observe` ファイバー絞り込み・
//! `--from <plan-obs-handle>` 多段連鎖・2 手目適応選択・共通最小修復復号。

use crate::plan_obs::goal::{
    CandidateGoalState, ConditionEvalReport, GoalCandidate, GoalCondition, GoalConditionKind,
    GoalEvalStop, GoalStateBuildSpec, GoalStopCtx, build_candidate_goal_states, check_fiber_goal,
    common_repair_keys, decode_and_verify_common_minimal_repairs, eval_condition_on_candidate,
    evaluate_conditions_for_goal, expose_observe_cost, format_ir_rat, handle_goal_stop,
    observed_value_matches, parse_typed_literal, select_min_cost_satisfying, slot_observe_cost,
    type_qname_matches, view_observe_cost,
};
use crate::plan_obs::interp_lower::{resolve_entity_type_name, resolve_interp_targets};
use crate::plan_obs::{PlanObsGoal, PlanObsMode, PlanObsRequest};
use crate::poly_lower::provenance_to_source_ref;
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, UndeterminedOutcomeArgs, collect_field_observe_costs,
    eval_err_to_ir, finalize_compute_outcome, finalize_interrupted, finalize_undetermined_outcome,
    run_shigure_guarded, run_shigure_validated, slot_keys_to_missing_slots,
};
use archsig_eval::expr::{EvalCtx, eval_expr};
use archsig_eval::value_ops::EvalTrace;
use archsig_eval::{EvalVal, SlotKey};
use archsig_ir::model::{FieldState, IrChange, IrInterpretation, IrRat, IrSnapshot, IrValue};
use archsig_ir::overlay::SnapshotOverlay;
use archsig_ir::provenance::provenance_to_location;
use archsig_ir::store::{CommandCacheKey, HandleRef, LoadedHandle, load_evidence};
use archsig_ir::{
    BackendKind, CandidateEntry, CheckedBranchVal, EvidenceDoc, Finding, FindingCode, FindingKind,
    HumanGate, IrError, IrExposeClause, IrResult, NextAction, ProofScopeKind, ResourceLimitInfo,
    ResponseEnvelope, Severity, SourceLocation, UndeterminedCode, Verdict, WireJson, WireJsonExt,
    resolve_named_decl,
};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::algebra::scalar::{Rat, RingCoeff};
use archsig_shigure::ir::provenance::{MathClause, Provenance};
use archsig_shigure::ir::repair_obs::{
    AdaptiveCandidateSpec, AdaptiveQuerySpec, AdaptiveSpec, CheckedRepairObsTask, RepairObsTaskSpec,
};
use archsig_shigure::ir::result::repair_obs::{AdaptiveTreeNode, EquivalentQueryGroup};
use archsig_shigure::ir::term::CoeffDomain;
use archsig_shigure::solver::solve_repair_obs_task_with_max_strata;
use std::collections::{BTreeMap, BTreeSet};

/// `plan-obs --from <handle>` が先行する解釈 `plan-obs` ハンドルを指す場合、
/// 状態（interpretation / snapshot / change / targets / goal / exposes / adaptive / prior observations）
/// を復元して `--observe` / 2 手目選択を継続実行する（B2）。
pub(crate) fn try_run_plan_obs_from_interp_handle(
    ctx: &CompileCtx<'_>,
    req: &PlanObsRequest,
    href: &HandleRef,
    loaded: &LoadedHandle,
    cache_key: &CommandCacheKey,
    canonical_args: &str,
) -> IrResult<Option<(ResponseEnvelope, EvidenceDoc)>> {
    let sd = ctx.state_dir.ok_or_else(|| {
        IrError::usage(
            "missing_state_dir",
            "`plan-obs --from` requires a state directory containing handles",
        )
    })?;
    let ev = load_evidence(sd, &href.handle)?;
    let inputs_obj = ev.inputs.as_obj("evidence.inputs").ok();
    let interp_from_handle = inputs_obj
        .and_then(|m| m.get("interpretation"))
        .and_then(|v| v.as_str("evidence.inputs.interpretation").ok())
        .map(str::to_owned);

    let Some(interp_id) = interp_from_handle else {
        if !req.observations.is_empty()
            || req.goal.is_some()
            || req.adaptive
            || !req.exposes.is_empty()
        {
            return Err(IrError::usage(
                "invalid_handle_for_observe",
                format!(
                    "handle `{}` is not an interpretation `plan-obs` handle and cannot be narrowed with `--observe`, `--goal`, `--adaptive`, or `--expose`",
                    href.handle
                ),
            ));
        }
        return Ok(None);
    };

    if !ctx
        .ir
        .candidate_family
        .interpretations
        .contains_key(&interp_id)
    {
        return Err(IrError::usage(
            "unknown_interpretation",
            format!(
                "interpretation `{interp_id}` recorded in handle `{}` no longer exists in workspace",
                href.handle
            ),
        ));
    }

    let get_opt_str = |key: &str| -> Option<String> {
        inputs_obj
            .and_then(|m| m.get(key))
            .and_then(|v| v.as_str(key).ok())
            .map(str::to_owned)
    };
    let get_str_vec = |key: &str| -> Vec<String> {
        inputs_obj
            .and_then(|m| m.get(key))
            .and_then(|v| match v {
                WireJson::Arr(items) => Some(
                    items
                        .iter()
                        .filter_map(|x| x.as_str(key).ok().map(str::to_owned))
                        .collect(),
                ),
                _ => None,
            })
            .unwrap_or_default()
    };

    let prior_obs_raw = get_str_vec("observations");
    let mut merged_obs: Vec<(String, String)> = Vec::new();
    for raw in prior_obs_raw {
        if let Some((k, v)) = raw.split_once('=') {
            merged_obs.push((k.trim().to_owned(), v.trim().to_owned()));
        }
    }
    merged_obs.extend(req.observations.iter().cloned());

    let prior_goal = match get_opt_str("goal") {
        Some(g) => Some(PlanObsGoal::parse(&g)?),
        None => None,
    };
    let prior_adaptive = inputs_obj
        .and_then(|m| m.get("adaptive"))
        .and_then(|v| match v {
            WireJson::Bool(b) => Some(*b),
            _ => None,
        })
        .unwrap_or(false);

    let merged_req = PlanObsRequest {
        mode: PlanObsMode::Interpretation,
        from_handle: Some(href.handle.clone()),
        snapshot: req.snapshot.clone().or_else(|| get_opt_str("snapshot")),
        targets: if !req.targets.is_empty() {
            req.targets.clone()
        } else {
            get_str_vec("targets")
        },
        interpretation: Some(interp_id),
        change: req.change.clone().or_else(|| get_opt_str("change")),
        adaptive: req.adaptive || prior_adaptive,
        trace: None,
        max_state_dims: BTreeMap::new(),
        default_max_state_dim: None,
        compare: None,
        check_minimality: false,
        exposes: if !req.exposes.is_empty() {
            req.exposes.clone()
        } else {
            get_str_vec("exposes")
        },
        goal: req.goal.or(prior_goal),
        observations: merged_obs,
        max_strata: req.max_strata,
        predict_words: Vec::new(),
        law_module: None,
        from_diff: None,
        from_tla: None,
        on_handle: None,
    };

    if loaded.stored.command != "plan-obs" {
        return Err(IrError::usage(
            "invalid_handle_for_observe",
            format!(
                "handle `{}` was produced by `{}` rather than `plan-obs`",
                href.handle, loaded.stored.command
            ),
        ));
    }

    run_plan_obs_interp_goal_or_observe(ctx, &merged_req, cache_key, canonical_args).map(Some)
}

/// `--interpretation` 上の `--goal` 比較・`--observe` 絞り込み・2 手目適応選択・B4 共通最小修復復号。
pub(crate) fn run_plan_obs_interp_goal_or_observe(
    ctx: &CompileCtx<'_>,
    req: &PlanObsRequest,
    cache_key: &CommandCacheKey,
    canonical_args: &str,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let interp_id = req.interpretation.as_deref().ok_or_else(|| {
        IrError::usage(
            "missing_interpretation",
            "`plan-obs --interpretation` requires an interpretation ID",
        )
    })?;
    let interp = ctx
        .ir
        .candidate_family
        .interpretations
        .get(interp_id)
        .ok_or_else(|| {
            IrError::usage(
                "unknown_interpretation",
                format!("interpretation `{interp_id}` not found"),
            )
        })?;
    let change_decl: Option<&IrChange> = match &req.change {
        Some(c) => Some(resolve_named_decl(&ctx.ir.change_model.changes, c, "change")?.1),
        None => None,
    };
    let goal = req.goal.unwrap_or(if change_decl.is_some() {
        PlanObsGoal::Repair
    } else {
        PlanObsGoal::Decide
    });
    if goal == PlanObsGoal::Repair && change_decl.is_none() {
        return Err(IrError::usage(
            "missing_change",
            "`--goal repair` on `plan-obs` requires `--change <ChangeQName>`",
        ));
    }
    let snap_id = req.snapshot.as_deref().unwrap_or(&interp.on_snapshot);
    let snap = ctx.ir.object_model.snapshots.get(snap_id).ok_or_else(|| {
        IrError::usage("unknown_snapshot", format!("snapshot `{snap_id}` missing"))
    })?;
    let target_invs = resolve_interp_targets(ctx.ir, snap, interp, change_decl, req)?;
    if matches!(goal, PlanObsGoal::Detect | PlanObsGoal::Decide) && target_invs.is_empty() {
        return Err(IrError::usage(
            "missing_target",
            format!(
                "`plan-obs --interpretation {interp_id} --goal {}` requires at least one applicable target invariant",
                goal.as_str()
            ),
        ));
    }

    let mut input_pairs = vec![
        ("interpretation", WireJson::Str(interp_id.to_owned())),
        ("snapshot", WireJson::Str(snap_id.to_owned())),
        ("adaptive", WireJson::Bool(req.adaptive)),
        ("goal", WireJson::Str(goal.as_str().to_owned())),
        (
            "change",
            change_decl.map_or(WireJson::Null, |c| WireJson::Str(c.qname.clone())),
        ),
        (
            "targets",
            WireJson::Arr(
                target_invs
                    .iter()
                    .map(|i| WireJson::Str(i.qname.clone()))
                    .collect(),
            ),
        ),
        (
            "exposes",
            WireJson::Arr(req.exposes.iter().cloned().map(WireJson::Str).collect()),
        ),
        (
            "observations",
            WireJson::Arr(
                req.observations
                    .iter()
                    .map(|(k, v)| WireJson::Str(format!("{k}={v}")))
                    .collect(),
            ),
        ),
    ];
    if let Some(fh) = &req.from_handle {
        input_pairs.push(("from", WireJson::Str(fh.clone())));
    }
    let inputs_doc = WireJson::obj(input_pairs);

    if interp.branches.is_empty() {
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "plan-obs",
                canonical_args,
                code: UndeterminedCode::EmptyInterpretationFiber,
                detail: format!("interpretation `{interp_id}` has an empty fiber (0 branches)"),
                backends_used: vec![BackendKind::Observations],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: true,
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
                limit_info: None,
            },
        );
    }

    // 1. 解釈分岐を有限候補（SnapshotOverlay）へ実体化する。
    let (all_candidates, mat_missing) =
        match materialize_interp_branches(ctx, snap_id, snap, interp) {
            Ok(res) => res,
            Err(stop) => {
                return handle_goal_stop(
                    ctx,
                    GoalStopCtx {
                        cache_key,
                        canonical_args,
                        snap_id,
                        backends_used: vec![BackendKind::Observations],
                        scope_kind: ProofScopeKind::ExactAlgebraicModel,
                        inputs_doc,
                    },
                    stop,
                );
            }
        };
    if !mat_missing.is_empty() {
        let slots = slot_keys_to_missing_slots(ctx.ir, snap_id, &mat_missing);
        let actions: Vec<NextAction> = slots
            .iter()
            .map(|m| NextAction::RecordObservation {
                snapshot: m.snapshot.clone(),
                subject: m.subject.clone(),
                field: m.field.clone(),
                suggested_locations: m.suggested_locations.clone(),
                reason: format!(
                    "observe missing slot `{}.{}` referenced in interpretation `{interp_id}`",
                    m.subject, m.field
                ),
            })
            .collect();
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "plan-obs",
                canonical_args,
                code: UndeterminedCode::UnobservedDependency,
                detail: format!(
                    "interpretation `{interp_id}` branch expressions depend on unobserved slots"
                ),
                backends_used: vec![BackendKind::Observations],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: false,
                missing_slots: slots,
                next_actions: actions,
                inputs_doc,
                limit_info: None,
            },
        );
    }

    let initial_branch_count = all_candidates.len();
    let backends_used = vec![BackendKind::Observations];

    // 2. `--observe <key=val>` による観測ファイバー絞り込み（B2）。
    let remaining_candidates = if req.observations.is_empty() {
        all_candidates
    } else {
        let (filtered, obs_missing) = match filter_candidates_by_observations(
            ctx,
            snap_id,
            snap,
            &all_candidates,
            &req.observations,
        ) {
            Ok(res) => res,
            Err(stop) => {
                return handle_goal_stop(
                    ctx,
                    GoalStopCtx {
                        cache_key,
                        canonical_args,
                        snap_id,
                        backends_used,
                        scope_kind: ProofScopeKind::ExactAlgebraicModel,
                        inputs_doc,
                    },
                    stop,
                );
            }
        };
        if !obs_missing.is_empty() {
            let slots = slot_keys_to_missing_slots(ctx.ir, snap_id, &obs_missing);
            let actions: Vec<NextAction> = slots
                .iter()
                .map(|m| NextAction::RecordObservation {
                    snapshot: m.snapshot.clone(),
                    subject: m.subject.clone(),
                    field: m.field.clone(),
                    suggested_locations: m.suggested_locations.clone(),
                    reason: format!(
                        "observe missing slot `{}.{}` required to evaluate `--observe`",
                        m.subject, m.field
                    ),
                })
                .collect();
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "plan-obs",
                    canonical_args,
                    code: UndeterminedCode::UnobservedDependency,
                    detail: "`--observe` evaluation depends on unobserved snapshot slot(s)"
                        .to_owned(),
                    backends_used,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    vacuously_true_empty_fiber: false,
                    missing_slots: slots,
                    next_actions: actions,
                    inputs_doc,
                    limit_info: None,
                },
            );
        }
        if filtered.is_empty() {
            let obs_str = req
                .observations
                .iter()
                .map(|(k, v)| format!("{k}={v}"))
                .collect::<Vec<_>>()
                .join(", ");
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "plan-obs",
                    canonical_args,
                    code: UndeterminedCode::EmptyInterpretationFiber,
                    detail: format!(
                        "observation fiber for interpretation `{interp_id}` is empty after applying `--observe {obs_str}` (0 of {initial_branch_count} branch(es) match)"
                    ),
                    backends_used,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    vacuously_true_empty_fiber: true,
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                    limit_info: None,
                },
            );
        }
        filtered
    };

    let remaining_ids: Vec<String> = remaining_candidates.iter().map(|c| c.id.clone()).collect();

    // 3. 各残存候補について目標状態（不変条件真偽 / 有効修復集合）を通常 Evaluator 経由で計算する。
    let (states, goal_missing) = match build_candidate_goal_states(
        ctx,
        &GoalStateBuildSpec {
            snap_id,
            candidates: &remaining_candidates,
            target_invs: &target_invs,
            goal,
            change_decl,
            relative_repair_keys: false,
            law_module: None,
        },
    ) {
        Ok(res) => res,
        Err(stop) => {
            return handle_goal_stop(
                ctx,
                GoalStopCtx {
                    cache_key,
                    canonical_args,
                    snap_id,
                    backends_used,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    inputs_doc,
                },
                stop,
            );
        }
    };
    if !goal_missing.is_empty() {
        let slots = slot_keys_to_missing_slots(ctx.ir, snap_id, &goal_missing);
        let actions: Vec<NextAction> = slots
            .iter()
            .map(|m| NextAction::RecordObservation {
                snapshot: m.snapshot.clone(),
                subject: m.subject.clone(),
                field: m.field.clone(),
                suggested_locations: m.suggested_locations.clone(),
                reason: format!(
                    "observe missing slot `{}.{}` required for `--goal {}`",
                    m.subject,
                    m.field,
                    goal.as_str()
                ),
            })
            .collect();
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "plan-obs",
                canonical_args,
                code: UndeterminedCode::UnobservedDependency,
                detail: format!(
                    "evaluating `--goal {}` on interpretation `{interp_id}` depends on unobserved slot(s)",
                    goal.as_str()
                ),
                backends_used,
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: false,
                missing_slots: slots,
                next_actions: actions,
                inputs_doc,
                limit_info: None,
            },
        );
    }

    let all_idx: Vec<usize> = (0..remaining_candidates.len()).collect();
    let goal_decided_now = check_fiber_goal(
        goal,
        &all_idx,
        &remaining_candidates,
        &states,
        "<observed_fiber>",
    )
    .is_ok();

    let mut certificates = BTreeMap::new();
    let mut findings = Vec::new();
    let mut candidates_out = Vec::new();
    let next_actions = Vec::new();

    // M2: 明示 `--expose` がある場合は早期リターンより前に厳密検証する（不正・ガード付き `--expose` のバイパス防止）。
    let prevalidated_conditions = if !req.exposes.is_empty() {
        match build_interp_conditions(ctx, snap_id, snap, &remaining_candidates, &req.exposes) {
            Ok(c) => Some(c),
            Err(stop) => {
                return handle_goal_stop(
                    ctx,
                    GoalStopCtx {
                        cache_key,
                        canonical_args,
                        snap_id,
                        backends_used,
                        scope_kind: ProofScopeKind::ExactAlgebraicModel,
                        inputs_doc,
                    },
                    stop,
                );
            }
        }
    } else {
        None
    };

    // 4a. すでに残存ファイバー上で目標が確定している場合（追加観測 0 手で完了）。
    // `--goal repair` なら共通最小修復を復号＋独立再評価し、`verify --on <handle>#0` 直結ハンドルを出力（B4）。
    if goal_decided_now && (!req.observations.is_empty() || req.exposes.is_empty()) {
        let mut reeval_ok = true;
        if goal == PlanObsGoal::Repair {
            let decoded = match decode_and_verify_common_minimal_repairs(
                ctx,
                snap_id,
                &remaining_candidates,
                &states,
                &target_invs,
            ) {
                Ok(d) => d,
                Err(stop) => {
                    return handle_goal_stop(
                        ctx,
                        GoalStopCtx {
                            cache_key,
                            canonical_args,
                            snap_id,
                            backends_used,
                            scope_kind: ProofScopeKind::ExactAlgebraicModel,
                            inputs_doc,
                        },
                        stop,
                    );
                }
            };
            if decoded.is_empty() {
                reeval_ok = false;
            } else {
                let mut repair_items = Vec::with_capacity(decoded.len());
                for dec in &decoded {
                    let entry =
                        dec.to_candidate_entry(candidates_out.len(), snap_id, &remaining_ids);
                    repair_items.push(entry.payload.clone());
                    candidates_out.push(entry);
                }
                certificates.insert(
                    "common_minimal_repairs".to_owned(),
                    WireJson::obj([
                        ("snapshot", WireJson::Str(snap_id.to_owned())),
                        (
                            "remaining_branches",
                            WireJson::Arr(
                                remaining_ids.iter().cloned().map(WireJson::Str).collect(),
                            ),
                        ),
                        (
                            "min_cost",
                            WireJson::Str(format_ir_rat(&decoded[0].total_cost)),
                        ),
                        ("repairs", WireJson::Arr(repair_items)),
                        ("reevaluation_verified", WireJson::Bool(true)),
                    ]),
                );
            }
        }

        let obs_fiber_cert = WireJson::obj([
            ("interpretation", WireJson::Str(interp_id.to_owned())),
            ("snapshot", WireJson::Str(snap_id.to_owned())),
            ("goal", WireJson::Str(goal.as_str().to_owned())),
            (
                "initial_branch_count",
                WireJson::Nat(initial_branch_count as u64),
            ),
            (
                "remaining_branch_count",
                WireJson::Nat(remaining_ids.len() as u64),
            ),
            (
                "remaining_branches",
                WireJson::Arr(remaining_ids.iter().cloned().map(WireJson::Str).collect()),
            ),
            (
                "applied_observations",
                WireJson::Arr(
                    req.observations
                        .iter()
                        .map(|(k, v)| WireJson::Str(format!("{k}={v}")))
                        .collect(),
                ),
            ),
            ("goal_decided", WireJson::Bool(reeval_ok)),
            ("recommended_next_query", WireJson::Null),
            (
                "common_minimal_repair_count",
                WireJson::Nat(candidates_out.len() as u64),
            ),
        ]);
        certificates.insert("observed_fiber".to_owned(), obs_fiber_cert);

        let verdict = if reeval_ok {
            Verdict::Established
        } else {
            Verdict::Refuted
        };
        if !reeval_ok {
            findings.push(Finding {
                id: format!("plan-obs.repair.reeval_failed.{interp_id}"),
                kind: FindingKind::Counterexample,
                severity: Severity::Blocking,
                code: FindingCode::Domain(
                    archsig_ir::DomainFindingCode::InterpretationRobustnessRefuted,
                ),
                title: "common repair candidate failed independent Evaluator re-verification"
                    .to_owned(),
                detail: archsig_ir::finding_detail::composite_certificate_detail(
                    "common repair failed Evaluator re-verification across remaining branches",
                    None,
                ),
                locations: Vec::new(),
            });
        }
        let summary = if goal == PlanObsGoal::Repair && !candidates_out.is_empty() {
            format!(
                "plan-obs --interpretation {interp_id} --goal repair: decided on {} remaining branch(es) with {} verified common minimal edit(s) (cost={})",
                remaining_ids.len(),
                candidates_out.len(),
                candidates_out[0].cost.as_deref().unwrap_or("0")
            )
        } else {
            format!(
                "plan-obs --interpretation {interp_id} --goal {}: already decided on {} remaining branch(es) (0 additional observations needed)",
                goal.as_str(),
                remaining_ids.len()
            )
        };
        return finalize_compute_outcome(
            ctx,
            Some(cache_key),
            ComputeOutcomeArgs {
                command: "plan-obs",
                canonical_args,
                verdict,
                interrupt_kind: None,
                summary,
                findings,
                candidates: candidates_out,
                missing_slots: Vec::new(),
                next_actions,
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                backends_used,
                applicability_satisfied: true,
                bounded: false,
                vacuously_true_empty_fiber: false,
                reevaluation_verified: reeval_ok,
                caveat: "exact evaluation over finite interpretation fiber with independent Evaluator verification".to_owned(),
                applicability_checks: Vec::new(),
                certificates,
                reevaluation_doc: WireJson::obj([
                    ("goal_decided", WireJson::Bool(reeval_ok)),
                    ("checked", WireJson::Bool(reeval_ok)),
                ]),
                inputs_doc,
            },
        );
    }

    run_interp_goal_condition_planning(
        ctx,
        req,
        cache_key,
        canonical_args,
        InterpGoalPlanArgs {
            snap_id,
            snap,
            interp_id,
            goal,
            target_invs: &target_invs,
            initial_branch_count,
            remaining_candidates,
            remaining_ids,
            states,
            goal_decided_now,
            prevalidated_conditions,
            backends_used,
            inputs_doc,
        },
    )
}

struct InterpGoalPlanArgs<'a> {
    snap_id: &'a str,
    snap: &'a IrSnapshot,
    interp_id: &'a str,
    goal: PlanObsGoal,
    target_invs: &'a [&'a archsig_ir::model::IrInvariant],
    initial_branch_count: usize,
    remaining_candidates: Vec<GoalCandidate>,
    remaining_ids: Vec<String>,
    states: Vec<CandidateGoalState>,
    goal_decided_now: bool,
    prevalidated_conditions: Option<Vec<GoalCondition<'a>>>,
    backends_used: Vec<BackendKind>,
    inputs_doc: WireJson,
}

fn run_interp_goal_condition_planning(
    ctx: &CompileCtx<'_>,
    req: &PlanObsRequest,
    cache_key: &CommandCacheKey,
    canonical_args: &str,
    args: InterpGoalPlanArgs<'_>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let InterpGoalPlanArgs {
        snap_id,
        snap,
        interp_id,
        goal,
        target_invs,
        initial_branch_count,
        remaining_candidates,
        remaining_ids,
        states,
        goal_decided_now,
        prevalidated_conditions,
        mut backends_used,
        inputs_doc,
    } = args;
    // 4b. 候補観測条件を構築し、残存ファイバー上で各条件（個別＋結合）を比較評価する（B1・B2）。
    let conditions = match prevalidated_conditions {
        Some(c) => c,
        None => {
            match build_interp_conditions(ctx, snap_id, snap, &remaining_candidates, &req.exposes) {
                Ok(c) => c,
                Err(stop) => {
                    return handle_goal_stop(
                        ctx,
                        GoalStopCtx {
                            cache_key,
                            canonical_args,
                            snap_id,
                            backends_used: vec![BackendKind::RepairObs, BackendKind::BasicEval],
                            scope_kind: ProofScopeKind::ExactAlgebraicModel,
                            inputs_doc,
                        },
                        stop,
                    );
                }
            }
        }
    };
    let (reports, cond_missing) = match evaluate_conditions_for_goal(
        ctx,
        snap_id,
        snap,
        &remaining_candidates,
        &states,
        &conditions,
        goal,
    ) {
        Ok(res) => res,
        Err(stop) => {
            return handle_goal_stop(
                ctx,
                GoalStopCtx {
                    cache_key,
                    canonical_args,
                    snap_id,
                    backends_used,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    inputs_doc,
                },
                stop,
            );
        }
    };
    if !cond_missing.is_empty() {
        let slots = slot_keys_to_missing_slots(ctx.ir, snap_id, &cond_missing);
        let actions: Vec<NextAction> = slots
            .iter()
            .map(|m| NextAction::RecordObservation {
                snapshot: m.snapshot.clone(),
                subject: m.subject.clone(),
                field: m.field.clone(),
                suggested_locations: m.suggested_locations.clone(),
                reason: format!("observe missing slot `{}.{}`", m.subject, m.field),
            })
            .collect();
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "plan-obs",
                canonical_args,
                code: UndeterminedCode::UnobservedDependency,
                detail: "candidate observation condition depends on unobserved snapshot slot(s)"
                    .to_owned(),
                backends_used,
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: false,
                missing_slots: slots,
                next_actions: actions,
                inputs_doc,
                limit_info: None,
            },
        );
    }

    let best_conditions = select_min_cost_satisfying(&reports);
    let single_or_combined_ok = !best_conditions.is_empty();

    // 5. 適応決定木（2 手目以降の最適次手探索）：
    //    `--adaptive` または `--observe` 継続時、あるいは単一条件で解けない多段問題で計算する。
    let run_adaptive_tree = req.adaptive || !req.observations.is_empty() || !single_or_combined_ok;
    let adaptive_info = if run_adaptive_tree && !conditions.is_empty() {
        let single_reports: Vec<&ConditionEvalReport> =
            reports.iter().filter(|r| !r.is_combined).collect();
        match run_goal_adaptive_tree(
            ctx,
            &AdaptiveTreeSpec {
                snap,
                interp_id,
                goal,
                candidates: &remaining_candidates,
                states: &states,
                single_reports: &single_reports,
                max_strata: req.max_strata,
            },
        ) {
            Ok(Some(info)) => {
                backends_used.push(BackendKind::RepairObs);
                Some(info)
            }
            Ok(None) => None,
            Err(AdaptiveTreeStop::Interrupted { signal, detail }) => {
                return finalize_interrupted(
                    ctx,
                    "plan-obs",
                    canonical_args,
                    signal,
                    detail,
                    backends_used,
                    inputs_doc,
                );
            }
            Err(AdaptiveTreeStop::Undetermined {
                code,
                detail,
                limit_info,
            }) => {
                return finalize_undetermined_outcome(
                    ctx,
                    Some(cache_key),
                    UndeterminedOutcomeArgs {
                        command: "plan-obs",
                        canonical_args,
                        code,
                        detail,
                        backends_used,
                        scope_kind: ProofScopeKind::ExactAlgebraicModel,
                        vacuously_true_empty_fiber: false,
                        missing_slots: Vec::new(),
                        next_actions: Vec::new(),
                        inputs_doc,
                        limit_info,
                    },
                );
            }
            Err(AdaptiveTreeStop::Fatal(e)) => return Err(e),
        }
    } else {
        None
    };

    finalize_interp_goal_plan_outcome(
        ctx,
        req,
        cache_key,
        canonical_args,
        InterpGoalPlanFinalArgs {
            snap_id,
            snap,
            interp_id,
            goal,
            target_invs,
            initial_branch_count,
            remaining_candidates: &remaining_candidates,
            remaining_ids,
            goal_decided_now,
            reports: &reports,
            best_conditions: &best_conditions,
            single_or_combined_ok,
            adaptive_info,
            backends_used,
            inputs_doc,
        },
    )
}

struct InterpGoalPlanFinalArgs<'a> {
    snap_id: &'a str,
    snap: &'a IrSnapshot,
    interp_id: &'a str,
    goal: PlanObsGoal,
    target_invs: &'a [&'a archsig_ir::model::IrInvariant],
    initial_branch_count: usize,
    remaining_candidates: &'a [GoalCandidate],
    remaining_ids: Vec<String>,
    goal_decided_now: bool,
    reports: &'a [ConditionEvalReport],
    best_conditions: &'a [&'a ConditionEvalReport],
    single_or_combined_ok: bool,
    adaptive_info: Option<GoalAdaptiveTreeInfo>,
    backends_used: Vec<BackendKind>,
    inputs_doc: WireJson,
}

fn finalize_interp_goal_plan_outcome(
    ctx: &CompileCtx<'_>,
    req: &PlanObsRequest,
    cache_key: &CommandCacheKey,
    canonical_args: &str,
    args: InterpGoalPlanFinalArgs<'_>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let InterpGoalPlanFinalArgs {
        snap_id,
        snap,
        interp_id,
        goal,
        target_invs,
        initial_branch_count,
        remaining_candidates,
        remaining_ids,
        goal_decided_now,
        reports,
        best_conditions,
        single_or_combined_ok,
        adaptive_info,
        backends_used,
        inputs_doc,
    } = args;
    let mut certificates = BTreeMap::new();
    let mut findings = Vec::new();
    let mut candidates_out = Vec::new();
    let mut next_actions = Vec::new();

    let adaptive_decidable = adaptive_info.as_ref().is_some_and(|a| a.decidable);
    let satisfied = goal_decided_now || single_or_combined_ok || adaptive_decidable;

    // 推奨次手クエリ（適応木があればルートクエリ優先、なければ最小費用単一条件）。
    let recommended_next: Option<(String, Option<String>)> = adaptive_info
        .as_ref()
        .and_then(|a| {
            a.first_query
                .as_ref()
                .map(|q| (q.clone(), a.first_query_cost.clone()))
        })
        .or_else(|| {
            best_conditions.first().filter(|b| !b.is_combined).map(|b| {
                (
                    b.condition.clone(),
                    Some(format_ir_rat(&b.observation_cost)),
                )
            })
        });

    for bc in best_conditions {
        let cost_str = format_ir_rat(&bc.observation_cost);
        candidates_out.push(CandidateEntry {
            index: candidates_out.len(),
            kind: "goal_optimal_condition".to_owned(),
            label: format!(
                "{} (goal={}, cost={cost_str}, fibers={})",
                bc.condition,
                goal.as_str(),
                bc.fiber_count
            ),
            cost: Some(cost_str),
            payload: bc.to_json(),
        });
    }

    if let Some(ad) = &adaptive_info {
        let summary_payload = ad.to_json(goal_decided_now);
        certificates.insert("adaptive_summary".to_owned(), summary_payload.clone());
        if ad.tree.is_some() {
            let ac = ad.adaptive_optimal_cost.as_deref().unwrap_or("0");
            let sc = ad.static_optimal_cost.as_deref().unwrap_or(ac);
            let label = match &ad.first_query {
                Some(fq) => format!(
                    "first_query={fq}, adaptive_cost={ac} vs static_cost={sc} (goal={}, remaining={})",
                    goal.as_str(),
                    remaining_ids.len()
                ),
                None => format!(
                    "no query needed, adaptive_cost={ac} (goal={}, remaining={})",
                    goal.as_str(),
                    remaining_ids.len()
                ),
            };
            candidates_out.push(CandidateEntry {
                index: candidates_out.len(),
                kind: "adaptive_decision_tree".to_owned(),
                label,
                cost: ad.adaptive_optimal_cost.clone(),
                payload: summary_payload,
            });
        }
    }

    let best_names: Vec<WireJson> = best_conditions
        .iter()
        .map(|b| WireJson::Str(b.condition.clone()))
        .collect();
    let min_cost_wire = best_conditions.first().map_or(WireJson::Null, |b| {
        WireJson::Str(format_ir_rat(&b.observation_cost))
    });
    certificates.insert(
        "goal_comparison".to_owned(),
        WireJson::obj([
            ("interpretation", WireJson::Str(interp_id.to_owned())),
            ("snapshot", WireJson::Str(snap_id.to_owned())),
            ("goal", WireJson::Str(goal.as_str().to_owned())),
            (
                "candidate_count",
                WireJson::Nat(remaining_candidates.len() as u64),
            ),
            ("goal_satisfied", WireJson::Bool(satisfied)),
            ("min_cost", min_cost_wire),
            ("optimal_conditions", WireJson::Arr(best_names)),
            (
                "conditions",
                WireJson::Arr(reports.iter().map(ConditionEvalReport::to_json).collect()),
            ),
        ]),
    );

    if !req.observations.is_empty() || req.from_handle.is_some() {
        certificates.insert(
            "observed_fiber".to_owned(),
            WireJson::obj([
                ("interpretation", WireJson::Str(interp_id.to_owned())),
                ("snapshot", WireJson::Str(snap_id.to_owned())),
                ("goal", WireJson::Str(goal.as_str().to_owned())),
                (
                    "initial_branch_count",
                    WireJson::Nat(initial_branch_count as u64),
                ),
                (
                    "remaining_branch_count",
                    WireJson::Nat(remaining_ids.len() as u64),
                ),
                (
                    "remaining_branches",
                    WireJson::Arr(remaining_ids.iter().cloned().map(WireJson::Str).collect()),
                ),
                (
                    "applied_observations",
                    WireJson::Arr(
                        req.observations
                            .iter()
                            .map(|(k, v)| WireJson::Str(format!("{k}={v}")))
                            .collect(),
                    ),
                ),
                ("goal_decided", WireJson::Bool(goal_decided_now)),
                (
                    "recommended_next_query",
                    recommended_next
                        .as_ref()
                        .map_or(WireJson::Null, |(q, _)| WireJson::Str(q.clone())),
                ),
                (
                    "recommended_next_query_cost",
                    recommended_next
                        .as_ref()
                        .and_then(|(_, c)| c.as_ref())
                        .map_or(WireJson::Null, |c| WireJson::Str(c.clone())),
                ),
                (
                    "adaptive_optimal_cost",
                    adaptive_info
                        .as_ref()
                        .and_then(|a| a.adaptive_optimal_cost.as_ref())
                        .map_or(WireJson::Null, |c| WireJson::Str(c.clone())),
                ),
                (
                    "tree",
                    adaptive_info
                        .as_ref()
                        .and_then(|a| a.tree.as_ref())
                        .map_or(WireJson::Null, AdaptiveTreeNode::to_json),
                ),
            ]),
        );
    }

    if let Some((next_q, _)) = &recommended_next {
        if let Some((subj_id, fld)) = next_q.split_once('.')
            && snap.subjects.contains_key(subj_id)
        {
            let sugg_locs: Vec<SourceLocation> = snap
                .subjects
                .get(subj_id)
                .and_then(|s| provenance_to_location(&s.provenance))
                .into_iter()
                .collect();
            next_actions.push(NextAction::RecordObservation {
                snapshot: snap_id.to_owned(),
                subject: subj_id.to_owned(),
                field: fld.to_owned(),
                suggested_locations: sugg_locs,
                reason: format!(
                    "observe `{next_q}` next (then narrow via `--observe {next_q}=<VAL>`) for `--goal {}`",
                    goal.as_str()
                ),
            });
        } else {
            next_actions.push(NextAction::AskHuman {
                gate: HumanGate::ConfirmObservation,
                options: vec![next_q.clone()],
                reason: format!(
                    "run observation `{next_q}` next and narrow via `--observe {next_q}=<VAL>` for `--goal {}`",
                    goal.as_str()
                ),
            });
        }
    }

    let target_label = if target_invs.is_empty() {
        interp_id.to_owned()
    } else {
        target_invs
            .iter()
            .map(|i| i.qname.as_str())
            .collect::<Vec<_>>()
            .join(",")
    };
    if !satisfied {
        for (ri, r) in reports.iter().enumerate() {
            for (ci, cx) in r.counterexample_pairs.iter().enumerate() {
                let mut obs_map = BTreeMap::new();
                obs_map.insert(
                    r.condition.clone(),
                    WireJson::Str(cx.observation_display.clone()),
                );
                findings.push(Finding {
                    id: format!("plan-obs.interp.goal.{}.cx.{ri}.{ci}", goal.as_str()),
                    kind: FindingKind::VisibilityGap,
                    severity: Severity::Blocking,
                    code: FindingCode::Domain(
                        archsig_ir::DomainFindingCode::FiberSeparationCounterexample,
                    ),
                    title: format!(
                        "[goal={}] condition `{}` split fiber: {}",
                        goal.as_str(),
                        r.condition,
                        cx.reason
                    ),
                    detail: WireJson::obj([
                        ("target", WireJson::Str(target_label.clone())),
                        ("goal", WireJson::Str(goal.as_str().to_owned())),
                        ("condition", WireJson::Str(r.condition.clone())),
                        ("true_subject", WireJson::Str(cx.first_id.clone())),
                        ("false_subject", WireJson::Str(cx.second_id.clone())),
                        ("expose_values", WireJson::Obj(obs_map.into())),
                        ("reason", WireJson::Str(cx.reason.clone())),
                    ]),
                    locations: cx.locations.clone(),
                });
            }
        }
        if findings.is_empty() {
            findings.push(Finding {
                id: format!("plan-obs.interp.goal.refuted.{interp_id}"),
                kind: FindingKind::Counterexample,
                severity: Severity::Blocking,
                code: FindingCode::Domain(
                    archsig_ir::DomainFindingCode::InterpretationRobustnessRefuted,
                ),
                title: format!(
                    "interpretation `{interp_id}` cannot satisfy `--goal {}` with available observations",
                    goal.as_str()
                ),
                detail: archsig_ir::finding_detail::composite_certificate_detail(
                    format!(
                        "no available observation condition satisfies `--goal {}` on remaining {} branch(es)",
                        goal.as_str(),
                        remaining_ids.len()
                    ),
                    certificates.get("goal_comparison").cloned(),
                ),
                locations: Vec::new(),
            });
        }
        if next_actions.is_empty() {
            next_actions.push(NextAction::AskHuman {
                gate: HumanGate::AdoptRequiredLaw,
                options: vec![
                    "add_view_observation".to_owned(),
                    "narrow_branches".to_owned(),
                ],
                reason: format!(
                    "available observations cannot satisfy `--goal {}` on interpretation `{interp_id}`",
                    goal.as_str()
                ),
            });
        }
    }

    let verdict = if satisfied {
        Verdict::Established
    } else {
        Verdict::Refuted
    };
    let summary = if let Some((nq, cost)) = &recommended_next {
        let cost_note = cost
            .as_deref()
            .map_or_else(String::new, |c| format!(" (cost={c})"));
        format!(
            "plan-obs --interpretation {interp_id} --goal {}: next observation `{nq}`{cost_note} on {} remaining branch(es)",
            goal.as_str(),
            remaining_ids.len()
        )
    } else if let Some(bc) = best_conditions.first() {
        format!(
            "plan-obs --interpretation {interp_id} --goal {}: optimal condition `{}` (cost={}) across {} branch(es)",
            goal.as_str(),
            bc.condition,
            format_ir_rat(&bc.observation_cost),
            remaining_ids.len()
        )
    } else {
        format!(
            "plan-obs --interpretation {interp_id} --goal {}: {} across {} remaining branch(es)",
            goal.as_str(),
            verdict.as_str(),
            remaining_ids.len()
        )
    };

    finalize_compute_outcome(
        ctx,
        Some(cache_key),
        ComputeOutcomeArgs {
            command: "plan-obs",
            canonical_args,
            verdict,
            interrupt_kind: None,
            summary,
            findings,
            candidates: candidates_out,
            missing_slots: Vec::new(),
            next_actions,
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used,
            applicability_satisfied: true,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: satisfied,
            caveat: "exact finite interpretation fiber goal comparison and adaptive next-observation selection".to_owned(),
            applicability_checks: Vec::new(),
            certificates,
            reevaluation_doc: WireJson::obj([
                ("goal_decided", WireJson::Bool(goal_decided_now)),
                ("adaptive_tree_decidable", WireJson::Bool(adaptive_decidable)),
                ("checked", WireJson::Bool(satisfied)),
            ]),
            inputs_doc,
        },
    )
}

fn materialize_interp_branches(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    snap: &IrSnapshot,
    interp: &IrInterpretation,
) -> Result<(Vec<GoalCandidate>, BTreeSet<SlotKey>), GoalEvalStop> {
    let mut missing_slots = BTreeSet::new();
    let mut out = Vec::with_capacity(interp.branches.len());
    let snap_loc = provenance_to_location(&snap.provenance);

    for br in &interp.branches {
        if !br.params.is_empty() || br.where_expr.is_some() {
            return Err(GoalEvalStop::Undetermined {
                code: UndeterminedCode::FiniteEnumerationOutOfScope,
                detail: format!(
                    "interpretation branch `{}` is parametric (`param`/`where`); `--goal` / `--observe` requires finite concrete branches",
                    br.id
                ),
                missing_slots: BTreeSet::new(),
                limit_info: None,
            });
        }
        let mut ov = SnapshotOverlay::for_snapshot(snap_id);
        for (sid, fld, bv, _, _) in &br.assigns {
            match bv {
                CheckedBranchVal::Value(opt_v) => {
                    ov.insert_opt((sid.clone(), fld.clone()), opt_v.clone());
                }
                CheckedBranchVal::Expr(te) => {
                    let ev_ctx = EvalCtx {
                        ir: ctx.ir,
                        snapshot_id: snap_id,
                        overlay: Some(&ov),
                        post_overlay: None,
                        control: Some(ctx.control),
                        excluded_subjects: None,
                    };
                    let mut trace = EvalTrace::default();
                    match eval_expr(&ev_ctx, te, &BTreeMap::new(), &mut trace, 0)
                        .map_err(GoalEvalStop::Eval)?
                    {
                        EvalVal::Unknown { missing_slots: ms } => {
                            missing_slots.extend(ms);
                        }
                        other => {
                            ov.insert_opt((sid.clone(), fld.clone()), other.into_ir_value());
                        }
                    }
                }
            }
        }
        let mut locs: Vec<SourceLocation> = interp
            .branch_origins
            .iter()
            .filter(|(id, _)| id == &br.id)
            .filter_map(|(_, p)| provenance_to_location(p))
            .collect();
        if locs.is_empty()
            && let Some(sl) = &snap_loc
        {
            locs.push(sl.clone());
        }
        out.push(GoalCandidate {
            id: br.id.clone(),
            subject_id: None,
            overlay: Some(ov),
            locations: locs,
        });
    }
    Ok((out, missing_slots))
}

/// `--observe <key=val>` を解決・評価して合致する候補だけを残す（B2）。
fn filter_candidates_by_observations(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    snap: &IrSnapshot,
    candidates: &[GoalCandidate],
    observations: &[(String, String)],
) -> Result<(Vec<GoalCandidate>, BTreeSet<SlotKey>), GoalEvalStop> {
    let field_costs = collect_field_observe_costs(ctx.ir);
    let mut resolved_obs: Vec<(GoalCondition<'_>, IrValue)> =
        Vec::with_capacity(observations.len());

    for (raw_key, raw_val) in observations {
        let (cond, val_ty) = resolve_observe_key(ctx, snap_id, snap, raw_key, &field_costs)?;
        let expected_val =
            parse_typed_literal(ctx.ir, &val_ty, raw_val).map_err(GoalEvalStop::Fatal)?;
        resolved_obs.push((cond, expected_val));
    }

    let mut missing_slots = BTreeSet::new();
    let mut kept = Vec::new();
    for cand in candidates {
        let mut all_match = true;
        for (cond, expected) in &resolved_obs {
            let prev_missing_len = missing_slots.len();
            let (opt_v, _) =
                eval_condition_on_candidate(ctx, snap_id, snap, cand, cond, &mut missing_slots)
                    .map_err(GoalEvalStop::Eval)?;
            let Some(actual) = opt_v else {
                if missing_slots.len() == prev_missing_len && missing_slots.is_empty() {
                    return Err(GoalEvalStop::Undetermined {
                        code: UndeterminedCode::UnobservedDependency,
                        detail: format!(
                            "observation condition `{}` could not be evaluated on candidate `{}`",
                            cond.name, cand.id
                        ),
                        missing_slots: BTreeSet::new(),
                        limit_info: None,
                    });
                }
                all_match = false;
                break;
            };
            if !observed_value_matches(&actual, expected) {
                all_match = false;
                break;
            }
        }
        if all_match {
            kept.push(cand.clone());
        }
    }
    Ok((kept, missing_slots))
}

fn validate_observe_decl_subject(
    snap: &IrSnapshot,
    snap_id: &str,
    sid: &str,
    params: &[(String, ResolvedType)],
    decl_qname: &str,
    decl_kind: &str,
) -> Result<(), GoalEvalStop> {
    if params.len() != 1 {
        return Err(GoalEvalStop::Fatal(IrError::usage(
            "invalid_observer_arity",
            format!(
                "`--observe` {decl_kind} `{decl_qname}` must take 1 entity parameter (got {})",
                params.len()
            ),
        )));
    }
    let Some(expected_tq) = resolve_entity_type_name(&params[0].1) else {
        return Err(GoalEvalStop::Fatal(IrError::usage(
            "invalid_observer_arity",
            format!("`--observe` {decl_kind} `{decl_qname}` parameter must be an entity type"),
        )));
    };
    let Some(subj) = snap.subjects.get(sid) else {
        return Err(GoalEvalStop::Fatal(IrError::usage(
            "unknown_observe_slot",
            format!("`--observe` subject `{sid}` not found in snapshot `{snap_id}`"),
        )));
    };
    if !type_qname_matches(&subj.type_qname, expected_tq) {
        return Err(GoalEvalStop::Fatal(IrError::usage(
            "observer_type_mismatch",
            format!(
                "`--observe` {decl_kind} `{decl_qname}` expects entity `{expected_tq}`, but subject `{sid}` has type `{}`",
                subj.type_qname
            ),
        )));
    }
    Ok(())
}

fn reject_guarded_expose_for_observe(ex: &archsig_ir::model::IrExpose) -> Result<(), GoalEvalStop> {
    if ex.when_expr.is_some() {
        return Err(GoalEvalStop::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            detail: format!(
                "expose `{}` has a `when` guard; guarded expose is outside `--observe` fiber narrowing",
                ex.qname
            ),
            missing_slots: BTreeSet::new(),
            limit_info: None,
        });
    }
    Ok(())
}

fn resolve_observe_key<'a>(
    ctx: &'a CompileCtx<'_>,
    snap_id: &str,
    snap: &IrSnapshot,
    raw_key: &str,
    field_costs: &crate::shigure_bridge::FieldObserveCosts,
) -> Result<(GoalCondition<'a>, ResolvedType), GoalEvalStop> {
    let key = raw_key.trim();

    // 1. `view:<ViewQName>:<subject>` 形式（`plan-obs --adaptive` のクエリ ID をそのまま受理）。
    if let Some(rest) = key.strip_prefix("view:")
        && let Some((vname, sid)) = rest.rsplit_once(':')
    {
        let (_, view) = resolve_named_decl(&ctx.ir.visibility_cover.views, vname, "view")
            .map_err(GoalEvalStop::Fatal)?;
        validate_observe_decl_subject(snap, snap_id, sid, &view.params, &view.qname, "view")?;
        let ty = view.ret_ty.clone();
        return Ok((
            GoalCondition {
                name: format!("view:{}:{sid}", view.qname),
                cost: view_observe_cost(view, field_costs),
                kind: GoalConditionKind::View {
                    view,
                    fixed_subject: Some(sid.to_owned()),
                },
            },
            ty,
        ));
    }

    // 2. `subject.field` 形式。
    if let Some((sid, fld)) = key.split_once('.')
        && let Some(subj) = snap.subjects.get(sid)
    {
        let fty = subj
            .fields
            .get(fld)
            .map(|fs| match fs {
                FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty.clone(),
            })
            .or_else(|| {
                ctx.ir
                    .object_model
                    .entities
                    .get(&subj.type_qname)
                    .and_then(|e| e.fields.iter().find(|f| f.name == fld))
                    .map(|f| f.ty.clone())
            })
            .ok_or_else(|| {
                GoalEvalStop::Fatal(IrError::usage(
                    "unknown_observe_slot",
                    format!(
                        "`--observe` field `{fld}` does not exist on subject `{sid}` (entity `{}`)",
                        subj.type_qname
                    ),
                ))
            })?;
        return Ok((
            GoalCondition {
                name: format!("{sid}.{fld}"),
                cost: slot_observe_cost(&subj.type_qname, fld, field_costs),
                kind: GoalConditionKind::Slot {
                    subject_id: sid.to_owned(),
                    field_name: fld.to_owned(),
                },
            },
            fty,
        ));
    }

    // 3. `<ViewOrExpose>:<subject>` 形式。
    if let Some((decl_name, sid)) = key.rsplit_once(':')
        && snap.subjects.contains_key(sid)
    {
        if let Ok((_, view)) = resolve_named_decl(&ctx.ir.visibility_cover.views, decl_name, "view")
        {
            validate_observe_decl_subject(snap, snap_id, sid, &view.params, &view.qname, "view")?;
            let ty = view.ret_ty.clone();
            return Ok((
                GoalCondition {
                    name: format!("view:{}:{sid}", view.qname),
                    cost: view_observe_cost(view, field_costs),
                    kind: GoalConditionKind::View {
                        view,
                        fixed_subject: Some(sid.to_owned()),
                    },
                },
                ty,
            ));
        }
        if let Ok((_, ex)) =
            resolve_named_decl(&ctx.ir.visibility_cover.exposes, decl_name, "expose")
        {
            validate_observe_decl_subject(snap, snap_id, sid, &ex.params, &ex.qname, "expose")?;
            reject_guarded_expose_for_observe(ex)?;
            let ty = expose_reads_type(ex);
            return Ok((
                GoalCondition {
                    name: format!("{}:{sid}", ex.qname),
                    cost: expose_observe_cost(ex, field_costs),
                    kind: GoalConditionKind::Expose {
                        expose: ex,
                        fixed_subject: Some(sid.to_owned()),
                    },
                },
                ty,
            ));
        }
    }

    // 4. 単一対象主体に一意対応する `view` / `expose`。
    if let Ok((_, view)) = resolve_named_decl(&ctx.ir.visibility_cover.views, key, "view") {
        if view.params.len() != 1 {
            return Err(GoalEvalStop::Fatal(IrError::usage(
                "invalid_observer_arity",
                format!(
                    "`--observe` view `{}` must take 1 entity parameter (got {})",
                    view.qname,
                    view.params.len()
                ),
            )));
        }
        let sid =
            resolve_unique_matching_subject(snap, view.params.first().map(|(_, t)| t), &view.qname)
                .map_err(GoalEvalStop::Fatal)?;
        let ty = view.ret_ty.clone();
        return Ok((
            GoalCondition {
                name: format!("view:{}:{sid}", view.qname),
                cost: view_observe_cost(view, field_costs),
                kind: GoalConditionKind::View {
                    view,
                    fixed_subject: Some(sid),
                },
            },
            ty,
        ));
    }
    if let Ok((_, ex)) = resolve_named_decl(&ctx.ir.visibility_cover.exposes, key, "expose") {
        if ex.params.len() != 1 {
            return Err(GoalEvalStop::Fatal(IrError::usage(
                "invalid_observer_arity",
                format!(
                    "`--observe` expose `{}` must take 1 entity parameter (got {})",
                    ex.qname,
                    ex.params.len()
                ),
            )));
        }
        let sid =
            resolve_unique_matching_subject(snap, ex.params.first().map(|(_, t)| t), &ex.qname)
                .map_err(GoalEvalStop::Fatal)?;
        reject_guarded_expose_for_observe(ex)?;
        let ty = expose_reads_type(ex);
        return Ok((
            GoalCondition {
                name: format!("{}:{sid}", ex.qname),
                cost: expose_observe_cost(ex, field_costs),
                kind: GoalConditionKind::Expose {
                    expose: ex,
                    fixed_subject: Some(sid),
                },
            },
            ty,
        ));
    }

    Err(GoalEvalStop::Fatal(IrError::usage(
        "unknown_observe_slot",
        format!(
            "`--observe` key `{raw_key}` did not match any `subject.field`, `view`, or `expose` in snapshot `{snap_id}`"
        ),
    )))
}

fn resolve_unique_matching_subject(
    snap: &IrSnapshot,
    param_ty: Option<&ResolvedType>,
    decl_qname: &str,
) -> IrResult<String> {
    let Some(tq) = param_ty.and_then(resolve_entity_type_name) else {
        return Err(IrError::usage(
            "invalid_observer_arity",
            format!("observer `{decl_qname}` must take 1 entity parameter"),
        ));
    };
    let matches: Vec<&str> = snap
        .subjects
        .iter()
        .filter(|(_, s)| type_qname_matches(&s.type_qname, tq))
        .map(|(id, _)| id.as_str())
        .collect();
    match matches.as_slice() {
        [only] => Ok((*only).to_owned()),
        [] => Err(IrError::usage(
            "unknown_observe_slot",
            format!("no subject of type `{tq}` found for observer `{decl_qname}`"),
        )),
        _ => Err(IrError::usage(
            "ambiguous_observe_slot",
            format!(
                "observer `{decl_qname}` matches multiple subjects [{}]; specify `{decl_qname}:<subject>`",
                matches.join(", ")
            ),
        )),
    }
}

fn expose_reads_type(ex: &archsig_ir::model::IrExpose) -> ResolvedType {
    let mut tys = Vec::new();
    for cl in &ex.clauses {
        if let IrExposeClause::Reads(exprs) = cl {
            for e in exprs {
                tys.push(e.ty.clone());
            }
        }
    }
    if tys.len() == 1 {
        tys.into_iter().next().unwrap()
    } else {
        ResolvedType::Tuple(tys)
    }
}

/// 解釈ファイバー上の候補観測条件群を構築する。
fn build_interp_conditions<'a>(
    ctx: &'a CompileCtx<'_>,
    snap_id: &str,
    snap: &IrSnapshot,
    candidates: &[GoalCandidate],
    explicit_exposes: &[String],
) -> Result<Vec<GoalCondition<'a>>, GoalEvalStop> {
    let field_costs = collect_field_observe_costs(ctx.ir);
    let mut out = Vec::new();
    let mut seen_names: BTreeSet<String> = BTreeSet::new();

    if !explicit_exposes.is_empty() {
        for raw in explicit_exposes {
            if let Ok((_, ex)) = resolve_named_decl(&ctx.ir.visibility_cover.exposes, raw, "expose")
            {
                if ex.params.len() != 1 {
                    return Err(GoalEvalStop::Fatal(IrError::usage(
                        "invalid_observer_arity",
                        format!(
                            "`--expose {}` must have a single entity parameter (got {})",
                            ex.qname,
                            ex.params.len()
                        ),
                    )));
                }
                if ex.when_expr.is_some() {
                    return Err(GoalEvalStop::Undetermined {
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        detail: format!(
                            "expose `{}` has a `when` guard; guarded expose is outside `--interpretation` goal comparison",
                            ex.qname
                        ),
                        missing_slots: BTreeSet::new(),
                        limit_info: None,
                    });
                }
                let Some(tq) = ex
                    .params
                    .first()
                    .and_then(|(_, t)| resolve_entity_type_name(t))
                else {
                    return Err(GoalEvalStop::Fatal(IrError::usage(
                        "invalid_observer_arity",
                        format!("`--expose {}` parameter must be an entity type", ex.qname),
                    )));
                };
                let matching_sids: Vec<&String> = snap
                    .subjects
                    .iter()
                    .filter(|(_, s)| type_qname_matches(&s.type_qname, tq))
                    .map(|(id, _)| id)
                    .collect();
                if matching_sids.is_empty() {
                    return Err(GoalEvalStop::Fatal(IrError::usage(
                        "unknown_expose",
                        format!(
                            "`--expose {}` targets entity `{tq}`, which has no subjects in snapshot `{snap_id}`",
                            ex.qname
                        ),
                    )));
                }
                for sid in matching_sids {
                    let name = if snap.subjects.len() == 1 {
                        ex.qname.clone()
                    } else {
                        format!("{}:{sid}", ex.qname)
                    };
                    if seen_names.insert(name.clone()) {
                        out.push(GoalCondition {
                            name,
                            cost: expose_observe_cost(ex, &field_costs),
                            kind: GoalConditionKind::Expose {
                                expose: ex,
                                fixed_subject: Some(sid.clone()),
                            },
                        });
                    }
                }
                continue;
            }
            if let Ok((_, v)) = resolve_named_decl(&ctx.ir.visibility_cover.views, raw, "view") {
                if v.params.len() != 1 {
                    return Err(GoalEvalStop::Fatal(IrError::usage(
                        "invalid_observer_arity",
                        format!(
                            "`--expose {}` (view) must have a single entity parameter (got {})",
                            v.qname,
                            v.params.len()
                        ),
                    )));
                }
                let Some(tq) = v
                    .params
                    .first()
                    .and_then(|(_, t)| resolve_entity_type_name(t))
                else {
                    return Err(GoalEvalStop::Fatal(IrError::usage(
                        "invalid_observer_arity",
                        format!(
                            "`--expose {}` (view) parameter must be an entity type",
                            v.qname
                        ),
                    )));
                };
                let mut matched = false;
                for (sid, s) in &snap.subjects {
                    if !type_qname_matches(&s.type_qname, tq) {
                        continue;
                    }
                    matched = true;
                    let name = format!("view:{}:{sid}", v.qname);
                    if seen_names.insert(name.clone()) {
                        out.push(GoalCondition {
                            name,
                            cost: view_observe_cost(v, &field_costs),
                            kind: GoalConditionKind::View {
                                view: v,
                                fixed_subject: Some(sid.clone()),
                            },
                        });
                    }
                }
                if !matched {
                    return Err(GoalEvalStop::Fatal(IrError::usage(
                        "unknown_expose",
                        format!(
                            "`--expose {}` (view) targets entity `{tq}`, which has no subjects in snapshot `{snap_id}`",
                            v.qname
                        ),
                    )));
                }
                continue;
            }
            if let Some((sid, fld)) = raw.split_once('.') {
                let Some(subj) = snap.subjects.get(sid) else {
                    return Err(GoalEvalStop::Fatal(IrError::usage(
                        "unknown_expose",
                        format!(
                            "`--expose {raw}` does not match any expose, view, or subject `{sid}` in snapshot `{snap_id}`"
                        ),
                    )));
                };
                let field_exists = subj.fields.contains_key(fld)
                    || ctx
                        .ir
                        .object_model
                        .entities
                        .get(&subj.type_qname)
                        .is_some_and(|e| e.fields.iter().any(|f| f.name == fld));
                if !field_exists {
                    return Err(GoalEvalStop::Fatal(IrError::usage(
                        "unknown_expose",
                        format!(
                            "`--expose {raw}` references unknown field `{fld}` on subject `{sid}` (`{}`)",
                            subj.type_qname
                        ),
                    )));
                }
                let name = format!("{sid}.{fld}");
                if seen_names.insert(name.clone()) {
                    out.push(GoalCondition {
                        name,
                        cost: slot_observe_cost(&subj.type_qname, fld, &field_costs),
                        kind: GoalConditionKind::Slot {
                            subject_id: sid.to_owned(),
                            field_name: fld.to_owned(),
                        },
                    });
                }
                continue;
            }
            return Err(GoalEvalStop::Fatal(IrError::usage(
                "unknown_expose",
                format!("`--expose {raw}` is not a known expose, view, or `subject.field` slot"),
            )));
        }
        return Ok(out);
    }

    // 自動収集：対象主体に一致する 1 引数 `view`、および分岐間で変動する `subject.field`。
    let mut active_subjects: BTreeSet<String> = BTreeSet::new();
    let mut branch_slots: BTreeSet<(String, String)> = BTreeSet::new();
    for cand in candidates {
        if let Some(ov) = &cand.overlay {
            for (sid, fld) in ov.override_keys() {
                active_subjects.insert(sid.clone());
                branch_slots.insert((sid.clone(), fld.clone()));
            }
        }
    }
    if active_subjects.is_empty() {
        active_subjects.extend(snap.subjects.keys().cloned());
    }

    for view in ctx.ir.visibility_cover.views.values() {
        if view.params.len() != 1 {
            continue;
        }
        let Some(tq) = view
            .params
            .first()
            .and_then(|(_, t)| resolve_entity_type_name(t))
        else {
            continue;
        };
        for sid in &active_subjects {
            let Some(subj) = snap.subjects.get(sid) else {
                continue;
            };
            if !type_qname_matches(&subj.type_qname, tq) {
                continue;
            }
            let name = format!("view:{}:{sid}", view.qname);
            if seen_names.insert(name.clone()) {
                out.push(GoalCondition {
                    name,
                    cost: view_observe_cost(view, &field_costs),
                    kind: GoalConditionKind::View {
                        view,
                        fixed_subject: Some(sid.clone()),
                    },
                });
            }
        }
    }

    for (sid, fld) in branch_slots {
        let Some(subj) = snap.subjects.get(&sid) else {
            continue;
        };
        let name = format!("{sid}.{fld}");
        if seen_names.insert(name.clone()) {
            out.push(GoalCondition {
                name,
                cost: slot_observe_cost(&subj.type_qname, &fld, &field_costs),
                kind: GoalConditionKind::Slot {
                    subject_id: sid,
                    field_name: fld,
                },
            });
        }
    }

    Ok(out)
}

struct GoalAdaptiveTreeInfo {
    decidable: bool,
    adaptive_optimal_cost: Option<String>,
    static_optimal_cost: Option<String>,
    first_query: Option<String>,
    first_query_cost: Option<String>,
    query_count: usize,
    deduplicated_query_count: usize,
    equivalent_query_groups: Vec<EquivalentQueryGroup>,
    pruned_constant_queries: Vec<String>,
    pruned_dp_equivalent_queries: usize,
    tree: Option<AdaptiveTreeNode>,
}

impl GoalAdaptiveTreeInfo {
    fn to_json(&self, pre_obs_common: bool) -> WireJson {
        WireJson::obj([
            (
                "pre_observation_common_solution",
                WireJson::Bool(pre_obs_common),
            ),
            ("adaptive_tree_decidable", WireJson::Bool(self.decidable)),
            (
                "adaptive_optimal_cost",
                self.adaptive_optimal_cost
                    .as_ref()
                    .map_or(WireJson::Null, |c| WireJson::Str(c.clone())),
            ),
            (
                "static_optimal_cost",
                self.static_optimal_cost
                    .as_ref()
                    .map_or(WireJson::Null, |c| WireJson::Str(c.clone())),
            ),
            (
                "first_query",
                self.first_query
                    .as_ref()
                    .map_or(WireJson::Null, |q| WireJson::Str(q.clone())),
            ),
            ("query_count", WireJson::Nat(self.query_count as u64)),
            (
                "deduplicated_query_count",
                WireJson::Nat(self.deduplicated_query_count as u64),
            ),
            (
                "equivalent_query_groups",
                WireJson::Arr(
                    self.equivalent_query_groups
                        .iter()
                        .map(EquivalentQueryGroup::to_json)
                        .collect(),
                ),
            ),
            (
                "pruned_constant_queries",
                WireJson::Arr(
                    self.pruned_constant_queries
                        .iter()
                        .cloned()
                        .map(WireJson::Str)
                        .collect(),
                ),
            ),
            (
                "pruned_dp_equivalent_queries",
                WireJson::Nat(self.pruned_dp_equivalent_queries as u64),
            ),
            (
                "tree",
                self.tree
                    .as_ref()
                    .map_or(WireJson::Null, AdaptiveTreeNode::to_json),
            ),
        ])
    }
}

enum AdaptiveTreeStop {
    Interrupted {
        signal: archsig_common::control::Signal,
        detail: String,
    },
    Undetermined {
        code: UndeterminedCode,
        detail: String,
        limit_info: Option<ResourceLimitInfo>,
    },
    Fatal(IrError),
}

fn ir_rat_to_shigure_rat(r: &IrRat) -> Rat {
    Rat::new(r.num().clone(), r.den().clone()).unwrap_or_else(Rat::one)
}

struct AdaptiveTreeSpec<'a> {
    snap: &'a IrSnapshot,
    interp_id: &'a str,
    goal: PlanObsGoal,
    candidates: &'a [GoalCandidate],
    states: &'a [CandidateGoalState],
    single_reports: &'a [&'a ConditionEvalReport],
    max_strata: Option<usize>,
}

fn run_goal_adaptive_tree(
    ctx: &CompileCtx<'_>,
    spec: &AdaptiveTreeSpec<'_>,
) -> Result<Option<GoalAdaptiveTreeInfo>, AdaptiveTreeStop> {
    let AdaptiveTreeSpec {
        snap,
        interp_id,
        goal,
        candidates,
        states,
        single_reports,
        max_strata,
    } = *spec;
    if single_reports.is_empty() || candidates.is_empty() {
        return Ok(None);
    }
    if goal == PlanObsGoal::Repair {
        return solve_repair_goal_adaptive_dp(ctx, candidates, states, single_reports, max_strata)
            .map(Some);
    }

    let default_origin = provenance_to_source_ref(&snap.provenance);
    let queries: Vec<AdaptiveQuerySpec> = single_reports
        .iter()
        .map(|r| AdaptiveQuerySpec {
            id: r.condition.clone(),
            cost: Some(ir_rat_to_shigure_rat(&r.observation_cost)),
            origin: default_origin.clone(),
        })
        .collect();
    let cand_specs: Vec<AdaptiveCandidateSpec> = candidates
        .iter()
        .enumerate()
        .map(|(ci, cand)| {
            let output = match goal {
                PlanObsGoal::Detect => {
                    if states[ci].all_pass {
                        "pass".to_owned()
                    } else {
                        "fail".to_owned()
                    }
                }
                PlanObsGoal::Decide => states[ci]
                    .target_verdicts
                    .iter()
                    .map(|(k, v)| format!("{k}={v}"))
                    .collect::<Vec<_>>()
                    .join(";"),
                PlanObsGoal::Identify => cand.id.clone(),
                PlanObsGoal::Repair => unreachable!(),
            };
            let responses: BTreeMap<String, String> = single_reports
                .iter()
                .map(|r| (r.condition.clone(), r.candidate_responses[ci].clone()))
                .collect();
            AdaptiveCandidateSpec {
                id: cand.id.clone(),
                output,
                responses,
            }
        })
        .collect();

    let prov = Provenance::new(vec![default_origin], vec![MathClause::AatCh21Thm21Dot20]);
    let spec = RepairObsTaskSpec {
        name: format!("goal_adaptive_{interp_id}"),
        coeff_domain: CoeffDomain::Q,
        adaptive: Some(AdaptiveSpec::Direct {
            queries,
            candidates: cand_specs,
        }),
        conservation: None,
        integer_sufficiency: None,
        overwrite_pareto: None,
        provenance: prov,
        undeclared_unobserved_slots: Vec::new(),
    };
    let checked =
        match run_shigure_validated(ctx.ir, ctx.control, "goal_adaptive_validation", || {
            CheckedRepairObsTask::validate(spec)
        }) {
            Ok(c) => c,
            Err(archsig_eval::EvalError::Interrupted { signal, detail }) => {
                return Err(AdaptiveTreeStop::Interrupted { signal, detail });
            }
            Err(e) => {
                return Err(AdaptiveTreeStop::Undetermined {
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail: format!("adaptive tree validation failed: {e}"),
                    limit_info: None,
                });
            }
        };
    let ro = match run_shigure_guarded(ctx.ir, ctx.control, || {
        solve_repair_obs_task_with_max_strata(&checked, max_strata)
    }) {
        Ok(o) => o,
        Err(archsig_eval::EvalError::Interrupted { signal, detail }) => {
            return Err(AdaptiveTreeStop::Interrupted { signal, detail });
        }
        Err(e) => return Err(AdaptiveTreeStop::Fatal(eval_err_to_ir(e))),
    };
    if let archsig_shigure::ir::result::Verdict::Undetermined(reason) = &ro.verdict {
        let (code, limit_info, detail) = match reason {
            archsig_shigure::ir::result::SilenceReason::ResourceLimitExceeded {
                limit_name,
                limit,
                observed,
                detail,
            } => (
                UndeterminedCode::ResourceLimitExceeded,
                Some(ResourceLimitInfo {
                    limit_name: limit_name.clone(),
                    limit: *limit,
                    observed: *observed,
                }),
                detail.clone(),
            ),
            other => (
                UndeterminedCode::ApplicabilityConditionNotMet,
                None,
                format!("{other:?}"),
            ),
        };
        return Err(AdaptiveTreeStop::Undetermined {
            code,
            detail,
            limit_info,
        });
    }
    let Some(ad) = ro.repair_obs().and_then(|r| r.adaptive.as_ref()) else {
        return Ok(None);
    };
    let (first_query, first_query_cost) = match &ad.tree {
        Some(AdaptiveTreeNode::Branch {
            query_id,
            query_cost,
            ..
        }) => (Some(query_id.clone()), Some(query_cost.clone())),
        _ => (None, None),
    };
    Ok(Some(GoalAdaptiveTreeInfo {
        decidable: ad.distinguishable && ad.tree_verified,
        adaptive_optimal_cost: ad.adaptive_optimal_cost.clone(),
        static_optimal_cost: ad.static_optimal_cost.clone(),
        first_query,
        first_query_cost,
        query_count: ad.query_count,
        deduplicated_query_count: ad.deduplicated_query_count,
        equivalent_query_groups: ad.equivalent_query_groups.clone(),
        pruned_constant_queries: ad.pruned_constant_queries.clone(),
        pruned_dp_equivalent_queries: ad.pruned_dp_equivalent_queries,
        tree: ad.tree.clone(),
    }))
}

/// SHIGURE 命題 1.15 に基づく `--goal repair` 専用適応決定木 DP：
/// 部分集合 `subset` が葉になる厳密条件は「全候補に共通の有効修復が存在すること
/// ($\bigcap_{u \in \text{subset}} \mathrm{Rep}(u) \neq \emptyset$)」。
/// 活性候補上の同値分割重複排除・定数クエリ枝刈り・到達不能応答枝刈り・`--max-strata` を完全実装する。
fn solve_repair_goal_adaptive_dp(
    ctx: &CompileCtx<'_>,
    candidates: &[GoalCandidate],
    states: &[CandidateGoalState],
    single_reports: &[&ConditionEvalReport],
    max_strata: Option<usize>,
) -> Result<GoalAdaptiveTreeInfo, AdaptiveTreeStop> {
    let n_cand = candidates.len();
    let orig_n_query = single_reports.len();

    // ルートでの同値分割重複排除・定数クエリ枝刈り。
    let mut groups: BTreeMap<Vec<Vec<usize>>, Vec<usize>> = BTreeMap::new();
    let mut pruned_constant_queries = Vec::new();
    for (qi, rep) in single_reports.iter().enumerate() {
        let mut buckets: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
        for ci in 0..n_cand {
            buckets
                .entry(rep.candidate_responses[ci].as_str())
                .or_default()
                .push(ci);
        }
        if buckets.len() <= 1 {
            pruned_constant_queries.push(rep.condition.clone());
            continue;
        }
        let mut part: Vec<Vec<usize>> = buckets.into_values().collect();
        part.sort();
        groups.entry(part).or_default().push(qi);
    }

    let mut kept_indices = Vec::with_capacity(groups.len());
    let mut equivalent_query_groups = Vec::new();
    for mut members in groups.into_values() {
        members.sort_by(|&a, &b| {
            single_reports[a]
                .observation_cost
                .cmp(&single_reports[b].observation_cost)
                .then(a.cmp(&b))
        });
        let rep_idx = members[0];
        kept_indices.push(rep_idx);
        if members.len() > 1 {
            equivalent_query_groups.push(EquivalentQueryGroup {
                representative: single_reports[rep_idx].condition.clone(),
                cost: format_ir_rat(&single_reports[rep_idx].observation_cost),
                aliases: members[1..]
                    .iter()
                    .map(|&i| single_reports[i].condition.clone())
                    .collect(),
            });
        }
    }
    kept_indices.sort_unstable();
    equivalent_query_groups.sort_by(|a, b| a.representative.cmp(&b.representative));

    let dedup_reports: Vec<&ConditionEvalReport> =
        kept_indices.iter().map(|&i| single_reports[i]).collect();
    let dedup_costs: Vec<Rat> = dedup_reports
        .iter()
        .map(|r| ir_rat_to_shigure_rat(&r.observation_cost))
        .collect();
    let dedup_n_query = dedup_reports.len();

    // 修復不可能な単一候補があれば木では解決不能。
    if states.iter().any(|s| s.valid_repairs.is_empty()) {
        return Ok(GoalAdaptiveTreeInfo {
            decidable: false,
            adaptive_optimal_cost: None,
            static_optimal_cost: None,
            first_query: None,
            first_query_cost: None,
            query_count: orig_n_query,
            deduplicated_query_count: dedup_n_query,
            equivalent_query_groups,
            pruned_constant_queries,
            pruned_dp_equivalent_queries: 0,
            tree: None,
        });
    }

    let limits = archsig_shigure::limits::active_limits();
    let (max_states, limit_name) = match max_strata {
        Some(ms) => (ms, "max_strata"),
        None => (limits.max_adaptive_states, "max_adaptive_states"),
    };

    let initial: Vec<usize> = (0..n_cand).collect();
    let dp_ctx = RepairDpCtx {
        ctx,
        candidates,
        states,
        reports: &dedup_reports,
        costs: &dedup_costs,
        max_states,
        limit_name,
    };
    let mut dp_state = RepairDpState {
        memo: BTreeMap::new(),
        pruned_dp_equiv: 0,
    };

    let result = repair_dp_recurse(&dp_ctx, &initial, &mut dp_state)?;
    let pruned_dp_equiv = dp_state.pruned_dp_equiv;

    match result {
        Some((cost, tree)) => {
            let (first_query, first_query_cost) = match &tree {
                AdaptiveTreeNode::Branch {
                    query_id,
                    query_cost,
                    ..
                } => (Some(query_id.clone()), Some(query_cost.clone())),
                AdaptiveTreeNode::Leaf { .. } => (None, None),
            };
            let static_best = dedup_reports
                .iter()
                .filter(|r| r.goal_satisfied)
                .map(|r| ir_rat_to_shigure_rat(&r.observation_cost))
                .min()
                .unwrap_or_else(|| cost.clone());
            Ok(GoalAdaptiveTreeInfo {
                decidable: true,
                adaptive_optimal_cost: Some(cost.to_string()),
                static_optimal_cost: Some(static_best.to_string()),
                first_query,
                first_query_cost,
                query_count: orig_n_query,
                deduplicated_query_count: dedup_n_query,
                equivalent_query_groups,
                pruned_constant_queries,
                pruned_dp_equivalent_queries: pruned_dp_equiv,
                tree: Some(tree),
            })
        }
        None => Ok(GoalAdaptiveTreeInfo {
            decidable: false,
            adaptive_optimal_cost: None,
            static_optimal_cost: None,
            first_query: None,
            first_query_cost: None,
            query_count: orig_n_query,
            deduplicated_query_count: dedup_n_query,
            equivalent_query_groups,
            pruned_constant_queries,
            pruned_dp_equivalent_queries: pruned_dp_equiv,
            tree: None,
        }),
    }
}

struct RepairDpCtx<'a> {
    ctx: &'a CompileCtx<'a>,
    candidates: &'a [GoalCandidate],
    states: &'a [CandidateGoalState],
    reports: &'a [&'a ConditionEvalReport],
    costs: &'a [Rat],
    max_states: usize,
    limit_name: &'a str,
}

struct RepairDpState {
    memo: BTreeMap<Vec<usize>, Option<(Rat, AdaptiveTreeNode)>>,
    pruned_dp_equiv: usize,
}

fn repair_dp_recurse(
    dp: &RepairDpCtx<'_>,
    subset: &[usize],
    state: &mut RepairDpState,
) -> Result<Option<(Rat, AdaptiveTreeNode)>, AdaptiveTreeStop> {
    let RepairDpCtx {
        ctx,
        candidates,
        states,
        reports,
        costs,
        max_states,
        limit_name,
    } = *dp;
    if let Some(cached) = state.memo.get(subset) {
        return Ok(cached.clone());
    }
    if state.memo.len() >= max_states {
        return Err(AdaptiveTreeStop::Undetermined {
            code: UndeterminedCode::ResourceLimitExceeded,
            detail: format!(
                "repair adaptive decision tree DP state count exceeds `{limit_name}` ({max_states})"
            ),
            limit_info: Some(ResourceLimitInfo {
                limit_name: limit_name.to_owned(),
                limit: max_states as u64,
                observed: (state.memo.len() + 1) as u64,
            }),
        });
    }
    if state.memo.len() & 63 == 0
        && let Err(sig) = ctx
            .control
            .checkpoint(archsig_common::control::Checkpoint::Work)
    {
        return Err(AdaptiveTreeStop::Interrupted {
            signal: sig,
            detail: "repair adaptive DP interrupted".to_owned(),
        });
    }

    let common = common_repair_keys(subset, states);
    if !common.is_empty() {
        let rep_label = common[0]
            .iter()
            .map(|(k, v)| format!("{k}={v}"))
            .collect::<Vec<_>>()
            .join(", ");
        let leaf = AdaptiveTreeNode::Leaf {
            output: format!("common_repair({rep_label})"),
            candidates: subset.iter().map(|&i| candidates[i].id.clone()).collect(),
        };
        let res = Some((Rat::zero(), leaf));
        state.memo.insert(subset.to_vec(), res.clone());
        return Ok(res);
    }

    // 活性候補上の同値分割重複排除 + 到達不能応答の枝刈り。
    type PartEntry<'a> = (usize, BTreeMap<&'a str, Vec<usize>>);
    let mut best_by_part: BTreeMap<Vec<Vec<usize>>, PartEntry<'_>> = BTreeMap::new();
    for (qi, rep) in reports.iter().enumerate() {
        let mut buckets: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
        for &ci in subset {
            buckets
                .entry(rep.candidate_responses[ci].as_str())
                .or_default()
                .push(ci);
        }
        if buckets.len() < 2 {
            continue;
        }
        let mut key: Vec<Vec<usize>> = buckets.values().cloned().collect();
        key.sort();
        match best_by_part.entry(key) {
            std::collections::btree_map::Entry::Vacant(e) => {
                e.insert((qi, buckets));
            }
            std::collections::btree_map::Entry::Occupied(mut e) => {
                state.pruned_dp_equiv += 1;
                if costs[qi] < costs[e.get().0] {
                    e.insert((qi, buckets));
                }
            }
        }
    }

    let mut ordered: Vec<PartEntry<'_>> = best_by_part.into_values().collect();
    ordered.sort_by(|(a, _), (b, _)| costs[*a].cmp(&costs[*b]).then(a.cmp(b)));

    let mut best: Option<(Rat, AdaptiveTreeNode)> = None;
    for (qi, buckets) in ordered {
        if let Some((cur_best, _)) = &best
            && costs[qi] >= *cur_best
        {
            continue;
        }
        let mut max_child_cost = Rat::zero();
        let mut children = BTreeMap::new();
        let mut all_ok = true;
        for (val, child_subset) in buckets {
            match repair_dp_recurse(dp, &child_subset, state)? {
                Some((cc, cn)) => {
                    if cc > max_child_cost {
                        max_child_cost = cc;
                    }
                    children.insert(val.to_owned(), cn);
                }
                None => {
                    all_ok = false;
                    break;
                }
            }
        }
        if !all_ok {
            continue;
        }
        let total = costs[qi].add_ref(&max_child_cost);
        let replace = match &best {
            None => true,
            Some((cur, _)) => total < *cur,
        };
        if replace {
            let node = AdaptiveTreeNode::Branch {
                query_id: reports[qi].condition.clone(),
                query_cost: costs[qi].to_string(),
                worst_subtree_cost: total.to_string(),
                children,
            };
            best = Some((total, node));
        }
    }

    if state.memo.len() >= max_states {
        return Err(AdaptiveTreeStop::Undetermined {
            code: UndeterminedCode::ResourceLimitExceeded,
            detail: format!(
                "repair adaptive decision tree DP state count exceeds `{limit_name}` ({max_states})"
            ),
            limit_info: Some(ResourceLimitInfo {
                limit_name: limit_name.to_owned(),
                limit: max_states as u64,
                observed: (state.memo.len() + 1) as u64,
            }),
        });
    }
    state.memo.insert(subset.to_vec(), best.clone());
    Ok(best)
}
