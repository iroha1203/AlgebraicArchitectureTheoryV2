//! Group B9: `plan-obs --coverage`（仕様［Law］識別カバレッジ診断とテスト漏れ検出）。
//!
//! 現在定義された観測条件（明示 `--expose`、未指定時はワークスペース内の単一エンティティ `expose` / `view`）
//! に対して、各 `invariant required`・`operation` の `when` ガード分岐・故障仮説（`interpretation`）が
//! 「未観測 (`unobserved`)」または「正常と観測ファイバーが割れていない (`fiber_unseparated`)」かを
//! 数学的に診断し、未カバー項目と追加すべき最小費用のテスト／観測条件を返す。

use crate::plan_obs::goal::{
    GoalCandidate, GoalCondition, GoalConditionKind, GoalEvalStop, GoalStateBuildSpec, GoalStopCtx,
    build_candidate_goal_states, check_fiber_goal, eval_condition_on_candidate,
    evaluate_conditions_for_goal, expose_observe_cost, format_ir_rat, handle_goal_stop,
    select_min_cost_satisfying, slot_observe_cost, type_qname_matches, view_observe_cost,
};
use crate::plan_obs::interp_lower::resolve_entity_type_name;
use crate::plan_obs::test_cases::{
    DerivedTestCase, GuardEval, collect_when_guard_fields, derive_law_test_suite,
    eval_operation_guard, evaluate_entity_invariants_for_subject,
};
use crate::plan_obs::{PlanObsGoal, PlanObsRequest};
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, EvalErrorHandleArgs, UndeterminedOutcomeArgs,
    collect_field_observe_costs, finalize_compute_outcome, finalize_undetermined_outcome,
    handle_eval_error, slot_keys_to_missing_slots,
};
use archsig_common::control::Checkpoint;
use archsig_eval::value_ops::format_ir_value;
use archsig_eval::verify_eval::InvariantStatus;
use archsig_eval::{SlotKey, resolve_target_snapshot};
use archsig_ir::model::{IrInvariant, IrOperation, IrRat, IrSnapshot, IrValue};
use archsig_ir::overlay::SnapshotOverlay;
use archsig_ir::provenance::provenance_to_location;
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    ApplicabilityCheck, BackendKind, CandidateEntry, EvidenceDoc, Finding, FindingCode,
    FindingKind, InvariantRole, IrError, IrResult, NextAction, ProofScopeKind, ResponseEnvelope,
    Severity, UndeterminedCode, Verdict, WireJson, resolve_named_decl,
};
use archsig_lang::check::schema::ResolvedType;
use std::collections::{BTreeMap, BTreeSet};

type UnseparatedGap = (String, String, String, Option<(String, IrRat)>);

#[derive(Clone, Debug)]
struct CoverageItem {
    dimension: &'static str,
    target: String,
    status: &'static str,
    detail: String,
    recommended_addition: Option<(String, IrRat)>,
}

impl CoverageItem {
    fn to_wire_json(&self) -> WireJson {
        let mut pairs = vec![
            ("dimension", WireJson::Str(self.dimension.to_owned())),
            ("target", WireJson::Str(self.target.clone())),
            ("status", WireJson::Str(self.status.to_owned())),
            ("detail", WireJson::Str(self.detail.clone())),
        ];
        if let Some((ref cond, ref cost)) = self.recommended_addition {
            pairs.push(("recommended_addition", WireJson::Str(cond.clone())));
            pairs.push((
                "recommended_addition_cost",
                WireJson::Str(format_ir_rat(cost)),
            ));
        } else {
            pairs.push(("recommended_addition", WireJson::Null));
            pairs.push(("recommended_addition_cost", WireJson::Null));
        }
        WireJson::obj(pairs)
    }
}

/// `plan-obs --coverage` 実行エントリポイント（B9）。
pub(crate) fn run_plan_obs_coverage(
    ctx: &CompileCtx<'_>,
    req: &PlanObsRequest,
    cache_key: &CommandCacheKey,
    canonical_args: &str,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let goal = req.goal.unwrap_or(PlanObsGoal::Detect);
    if req.change.is_some() && goal != PlanObsGoal::Repair {
        return Err(IrError::usage(
            "unexpected_change",
            "`--change` on `plan-obs --coverage` is only valid with `--goal repair`",
        ));
    }
    let change_decl = match &req.change {
        Some(c) => Some(resolve_named_decl(&ctx.ir.change_model.changes, c, "change")?.1),
        None => None,
    };
    if goal == PlanObsGoal::Repair && change_decl.is_none() {
        return Err(IrError::usage(
            "missing_change",
            "`plan-obs --coverage --goal repair` requires `--change <ChangeQName>`",
        ));
    }

    if let Some(lm) = req.law_module.as_deref() {
        let known_mod = ctx
            .ir
            .constraint_system
            .invariants
            .values()
            .any(|i| i.module == lm)
            || ctx
                .ir
                .operation_system
                .operations
                .values()
                .any(|o| o.module == lm);
        if !known_mod {
            return Err(IrError::usage(
                "unknown_law_module",
                format!(
                    "unknown `--law-module` `{lm}`: no invariant or operation declared in module"
                ),
            ));
        }
    }

    // 解釈指定があればその基底スナップショットを使用
    let interp_opt = match &req.interpretation {
        Some(id) => {
            let it = ctx
                .ir
                .candidate_family
                .interpretations
                .get(id)
                .ok_or_else(|| {
                    IrError::usage(
                        "unknown_interpretation",
                        format!("interpretation `{id}` not found"),
                    )
                })?;
            if let Some(explicit_snap) = req.snapshot.as_deref()
                && explicit_snap != it.on_snapshot
            {
                return Err(IrError::usage(
                    "snapshot_mismatch",
                    format!(
                        "`--snapshot {explicit_snap}` does not match interpretation `{id}` base snapshot `{}`",
                        it.on_snapshot
                    ),
                ));
            }
            Some(it)
        }
        None => None,
    };
    let snap_hint = req
        .snapshot
        .as_deref()
        .or_else(|| interp_opt.map(|it| it.on_snapshot.as_str()));

    let snap_id = match resolve_target_snapshot(ctx.ir, snap_hint) {
        Ok(s) => s,
        Err(e) => {
            return handle_eval_error(
                ctx,
                EvalErrorHandleArgs {
                    command: "plan-obs",
                    canonical_args,
                    cache_key: Some(cache_key),
                    snap_id: snap_hint,
                    backends_used: vec![BackendKind::BasicEval, BackendKind::CheckFibers],
                    inputs_doc: build_coverage_inputs_doc(req, None),
                },
                e,
            );
        }
    };
    let snap = ctx.ir.object_model.snapshots.get(&snap_id).ok_or_else(|| {
        IrError::usage("unknown_snapshot", format!("snapshot `{snap_id}` missing"))
    })?;
    let inputs_doc = build_coverage_inputs_doc(req, Some(&snap_id));

    // 対象不変条件・操作を解決
    let mut target_invs: Vec<&IrInvariant> = if !req.targets.is_empty() {
        let mut list = Vec::with_capacity(req.targets.len());
        for t in &req.targets {
            let (_, inv) = resolve_named_decl(&ctx.ir.constraint_system.invariants, t, "target")?;
            if let Some(lm) = req.law_module.as_deref()
                && inv.module != lm
            {
                return Err(IrError::usage(
                    "conflicting_flags",
                    format!(
                        "`--target {}` belongs to module `{}`, which conflicts with `--law-module {lm}`",
                        inv.qname, inv.module
                    ),
                ));
            }
            list.push(inv);
        }
        list
    } else {
        ctx.ir
            .constraint_system
            .invariants
            .values()
            .filter(|inv| {
                inv.role == InvariantRole::Required
                    && req.law_module.as_deref().is_none_or(|lm| inv.module == lm)
            })
            .collect()
    };
    target_invs.sort_by(|a, b| a.qname.cmp(&b.qname));

    let target_ent_types: BTreeSet<&str> = target_invs
        .iter()
        .flat_map(|inv| {
            inv.entity_params
                .iter()
                .filter_map(|(_, ty)| resolve_entity_type_name(ty))
        })
        .collect();
    let mut target_ops: Vec<&IrOperation> = ctx
        .ir
        .operation_system
        .operations
        .values()
        .filter(|op| {
            req.law_module.as_deref().is_none_or(|lm| op.module == lm)
                && (req.targets.is_empty()
                    || op.params.iter().any(|(_, ty)| {
                        resolve_entity_type_name(ty).is_some_and(|tq| {
                            target_ent_types.iter().any(|et| type_qname_matches(tq, et))
                        })
                    }))
        })
        .collect();
    target_ops.sort_by(|a, b| a.qname.cmp(&b.qname));

    // 現在の観測条件集合（明示 `--expose`、未指定時は対象モジュール内の非ガード単一エンティティ `expose` / `view`）を構築
    let field_costs = collect_field_observe_costs(ctx.ir);
    let active_conditions = match collect_active_coverage_conditions(
        ctx,
        &snap_id,
        snap,
        &req.exposes,
        req.law_module.as_deref(),
        &field_costs,
    ) {
        Ok(c) => c,
        Err(stop) => {
            return handle_goal_stop(
                ctx,
                GoalStopCtx {
                    cache_key,
                    canonical_args,
                    snap_id: &snap_id,
                    backends_used: vec![BackendKind::BasicEval, BackendKind::CheckFibers],
                    scope_kind: ProofScopeKind::BoundedModelCheck,
                    inputs_doc,
                },
                stop,
            );
        }
    };

    // 追加候補の観測条件プール（対象モジュール内の非ガード単一エンティティ `view`/`expose` + 全 `subject.field` スロット）
    let candidate_pool =
        collect_candidate_addition_pool(ctx, snap, req.law_module.as_deref(), &field_costs);

    // Law からの Evaluator 検証済み境界・負例・ガード分岐テストスイートを導出してカバレッジ判定の具体例に利用
    let mut oracle_map: BTreeMap<String, &IrInvariant> = ctx
        .ir
        .constraint_system
        .invariants
        .values()
        .filter(|inv| {
            inv.role == InvariantRole::Required
                && req.law_module.as_deref().is_none_or(|lm| inv.module == lm)
        })
        .map(|inv| (inv.qname.clone(), inv))
        .collect();
    for inv in &target_invs {
        oracle_map.entry(inv.qname.clone()).or_insert(*inv);
    }
    let oracle_invs: Vec<&IrInvariant> = oracle_map.into_values().collect();

    let suite = match derive_law_test_suite(
        ctx,
        &snap_id,
        snap,
        &target_invs,
        &oracle_invs,
        &target_ops,
        true,
    ) {
        Ok(s) => s,
        Err(e) => {
            return handle_eval_error(
                ctx,
                EvalErrorHandleArgs {
                    command: "plan-obs",
                    canonical_args,
                    cache_key: Some(cache_key),
                    snap_id: Some(&snap_id),
                    backends_used: vec![BackendKind::BasicEval, BackendKind::CheckFibers],
                    inputs_doc,
                },
                e,
            );
        }
    };

    let env = CoverageEnv {
        ctx,
        cache_key,
        canonical_args,
        snap_id: &snap_id,
        snap,
        goal,
        active_conditions: &active_conditions,
        candidate_pool: &candidate_pool,
        inputs_doc: &inputs_doc,
    };
    let mut acc = CoverageAcc {
        items: Vec::new(),
        missing_slots: suite.missing_slots.clone(),
        rec_additions: BTreeMap::new(),
    };

    if let Err(early) = diagnose_invariant_coverage(&env, &target_invs, &suite, &mut acc) {
        return *early;
    }
    if let Err(early) = diagnose_operation_guard_coverage(&env, &target_ops, &suite, &mut acc) {
        return *early;
    }
    if let Err(early) = diagnose_fault_hypothesis_coverage(
        &env,
        interp_opt,
        &target_invs,
        change_decl,
        req.law_module.as_deref(),
        &mut acc,
    ) {
        return *early;
    }

    finalize_coverage_outcome(&env, acc)
}

type CoverageStepResult = Result<(), Box<IrResult<(ResponseEnvelope, EvidenceDoc)>>>;

struct CoverageEnv<'a> {
    ctx: &'a CompileCtx<'a>,
    cache_key: &'a CommandCacheKey,
    canonical_args: &'a str,
    snap_id: &'a str,
    snap: &'a IrSnapshot,
    goal: PlanObsGoal,
    active_conditions: &'a [GoalCondition<'a>],
    candidate_pool: &'a [GoalCondition<'a>],
    inputs_doc: &'a WireJson,
}

impl CoverageEnv<'_> {
    fn eval_err(
        &self,
        e: archsig_eval::EvalError,
    ) -> Box<IrResult<(ResponseEnvelope, EvidenceDoc)>> {
        Box::new(handle_eval_error(
            self.ctx,
            EvalErrorHandleArgs {
                command: "plan-obs",
                canonical_args: self.canonical_args,
                cache_key: Some(self.cache_key),
                snap_id: Some(self.snap_id),
                backends_used: vec![BackendKind::BasicEval, BackendKind::CheckFibers],
                inputs_doc: self.inputs_doc.clone(),
            },
            e,
        ))
    }

    fn goal_stop(&self, stop: GoalEvalStop) -> Box<IrResult<(ResponseEnvelope, EvidenceDoc)>> {
        Box::new(handle_goal_stop(
            self.ctx,
            GoalStopCtx {
                cache_key: self.cache_key,
                canonical_args: self.canonical_args,
                snap_id: self.snap_id,
                backends_used: vec![BackendKind::BasicEval, BackendKind::CheckFibers],
                scope_kind: ProofScopeKind::BoundedModelCheck,
                inputs_doc: self.inputs_doc.clone(),
            },
            stop,
        ))
    }
}

struct CoverageAcc {
    items: Vec<CoverageItem>,
    missing_slots: BTreeSet<SlotKey>,
    rec_additions: BTreeMap<String, (IrRat, Vec<String>)>,
}

fn diagnose_invariant_coverage(
    env: &CoverageEnv<'_>,
    target_invs: &[&IrInvariant],
    suite: &crate::plan_obs::test_cases::DerivedTestSuite,
    acc: &mut CoverageAcc,
) -> CoverageStepResult {
    let CoverageEnv {
        ctx,
        snap_id,
        snap,
        active_conditions,
        candidate_pool,
        ..
    } = *env;
    let CoverageAcc {
        items,
        missing_slots,
        rec_additions,
    } = acc;
    // --- 次元 1: `invariant required` 識別カバレッジ（エンティティ全 subject ごとに基底スナップショットを含めて検査） ---
    for inv in target_invs {
        let Some(ent_tq) = (inv.entity_params.len() == 1 && inv.scalar_params.is_empty())
            .then(|| resolve_entity_type_name(&inv.entity_params[0].1))
            .flatten()
        else {
            items.push(CoverageItem {
                dimension: "invariant",
                target: inv.qname.clone(),
                status: "untested_boundary",
                detail: format!(
                    "invariant `{}` has {} entity param(s) and {} scalar param(s); single-entity finite witness derivation out of scope",
                    inv.qname,
                    inv.entity_params.len(),
                    inv.scalar_params.len()
                ),
                recommended_addition: None,
            });
            continue;
        };

        let matching_sids: Vec<&String> = snap
            .subjects
            .iter()
            .filter(|(_, s)| type_qname_matches(&s.type_qname, ent_tq))
            .map(|(sid, _)| sid)
            .collect();
        if matching_sids.is_empty() {
            items.push(CoverageItem {
                dimension: "invariant",
                target: inv.qname.clone(),
                status: "untested_boundary",
                detail: format!(
                    "invariant `{}` has no subject of type `{ent_tq}` in snapshot `{snap_id}`",
                    inv.qname
                ),
                recommended_addition: None,
            });
            continue;
        }

        let mut first_unseparated: Option<UnseparatedGap> = None;
        let mut any_unobserved = false;
        let mut any_applicable_covered = false;
        let mut first_untested_applicable: Option<String> = None;
        let mut first_untested_inapplicable: Option<String> = None;

        for sid in &matching_sids {
            let (mut pass_cands, mut fail_cands) =
                match collect_invariant_pass_fail_states_for_subject(
                    env,
                    inv,
                    ent_tq,
                    sid,
                    &suite.cases,
                    missing_slots,
                ) {
                    Ok(v) => v,
                    Err(e) => return Err(env.eval_err(e)),
                };

            // 基底スナップショット状態 `base:{sid}` も Evaluator で評価して pass/fail プールに含める
            let base_eval =
                match evaluate_entity_invariants_for_subject(ctx, snap_id, sid, &[*inv], None) {
                    Ok(v) => v,
                    Err(e) => return Err(env.eval_err(e)),
                };
            let mut base_applicable = inv.when_expr.is_none();
            if let Some(rec) = base_eval.into_iter().find(|r| r.qname == inv.qname) {
                let base_cand = GoalCandidate {
                    id: format!("base:{sid}"),
                    subject_id: Some((*sid).clone()),
                    overlay: None,
                    locations: Vec::new(),
                };
                match rec.status {
                    InvariantStatus::Established { checked_tuples, .. } => {
                        if checked_tuples > 0 {
                            base_applicable = true;
                        }
                        pass_cands.push(base_cand);
                    }
                    InvariantStatus::Refuted { .. } => {
                        base_applicable = true;
                        fail_cands.push(base_cand);
                    }
                    InvariantStatus::Undetermined {
                        missing_slots: ms, ..
                    } => {
                        missing_slots.extend(ms);
                        any_unobserved = true;
                    }
                }
            }

            if inv.when_expr.is_some() && !fail_cands.is_empty() {
                if let Err(e) = augment_when_guard_flip_witnesses(
                    env,
                    inv,
                    sid,
                    &mut pass_cands,
                    &mut fail_cands,
                    missing_slots,
                    &mut any_unobserved,
                ) {
                    return Err(env.eval_err(e));
                }
            }

            if pass_cands.is_empty() || fail_cands.is_empty() {
                let msg = format!(
                    "invariant `{}` on `{sid}` lacks both passing ({}) and violating ({}) concrete witness states under current Law/snapshot",
                    inv.qname,
                    pass_cands.len(),
                    fail_cands.len()
                );
                if base_applicable {
                    if first_untested_applicable.is_none() {
                        first_untested_applicable = Some(msg);
                    }
                } else if first_untested_inapplicable.is_none() {
                    first_untested_inapplicable = Some(msg);
                }
                continue;
            }

            let active_for_ent = filter_conditions_for_candidates(
                snap_id,
                snap,
                &ctx.ir.visibility_cover.views,
                active_conditions,
                &pass_cands,
                &fail_cands,
            );
            let split = match find_unseparated_pair(
                ctx,
                snap_id,
                snap,
                &pass_cands,
                &fail_cands,
                &active_for_ent,
                missing_slots,
            ) {
                Ok(s) => s,
                Err(e) => return Err(env.eval_err(e)),
            };

            match split {
                FiberCheckOutcome::Unobserved => {
                    any_unobserved = true;
                }
                FiberCheckOutcome::Unseparated(p_id, f_id, obs_disp) => {
                    let pool_for_ent = filter_conditions_for_candidates(
                        snap_id,
                        snap,
                        &ctx.ir.visibility_cover.views,
                        candidate_pool,
                        &pass_cands,
                        &fail_cands,
                    );
                    let best_add = match find_min_cost_separating_addition(
                        ctx,
                        snap_id,
                        snap,
                        &pass_cands,
                        &fail_cands,
                        &active_for_ent,
                        &pool_for_ent,
                    ) {
                        Ok(v) => v,
                        Err(e) => return Err(env.eval_err(e)),
                    };
                    if let Some((ref cond_name, ref cost)) = best_add {
                        let entry = rec_additions
                            .entry(cond_name.clone())
                            .or_insert_with(|| (cost.clone(), Vec::new()));
                        if !entry.1.contains(&inv.qname) {
                            entry.1.push(inv.qname.clone());
                        }
                    }
                    if first_unseparated.is_none() {
                        first_unseparated = Some((p_id, f_id, obs_disp, best_add));
                    }
                }
                FiberCheckOutcome::Separated => {
                    // 非 Ref の全 support_fields（クロスエンティティ依存を含む）がテスト候補で実際に変動されたか厳密検査
                    let unmutated = find_unmutated_support_fields(
                        ctx,
                        snap,
                        &inv.support_fields,
                        &pass_cands,
                        &fail_cands,
                    );
                    if unmutated.is_empty() {
                        if base_applicable {
                            any_applicable_covered = true;
                        }
                    } else {
                        let msg = format!(
                            "invariant `{}` on `{sid}` could not perturb support field(s) outside finite boundary extraction: {}",
                            inv.qname,
                            unmutated.join(", ")
                        );
                        if base_applicable {
                            if first_untested_applicable.is_none() {
                                first_untested_applicable = Some(msg);
                            }
                        } else if first_untested_inapplicable.is_none() {
                            first_untested_inapplicable = Some(msg);
                        }
                    }
                }
            }
        }

        let first_untested = first_untested_applicable.or(if any_applicable_covered {
            None
        } else {
            first_untested_inapplicable
        });

        if let Some((p_id, f_id, obs_disp, best_add)) = first_unseparated {
            items.push(CoverageItem {
                dimension: "invariant",
                target: inv.qname.clone(),
                status: "fiber_unseparated",
                detail: format!(
                    "passing state `{p_id}` and violating state `{f_id}` share identical observation `{obs_disp}`; violation of `{}` is undetectable by current observations",
                    inv.qname
                ),
                recommended_addition: best_add,
            });
        } else if any_unobserved {
            items.push(CoverageItem {
                dimension: "invariant",
                target: inv.qname.clone(),
                status: "unobserved",
                detail: format!(
                    "active observation(s) could not be evaluated on `{}` witness states due to missing slot(s)",
                    inv.qname
                ),
                recommended_addition: None,
            });
        } else if let Some(untested_detail) = first_untested {
            items.push(CoverageItem {
                dimension: "invariant",
                target: inv.qname.clone(),
                status: "untested_boundary",
                detail: untested_detail,
                recommended_addition: None,
            });
        } else if let Some(om) = suite
            .omitted
            .iter()
            .find(|o| o.law_decl == inv.qname && o.category != "minimal_negative")
        {
            items.push(CoverageItem {
                dimension: "invariant",
                target: inv.qname.clone(),
                status: "untested_boundary",
                detail: om.detail.clone(),
                recommended_addition: None,
            });
        } else {
            items.push(CoverageItem {
                dimension: "invariant",
                target: inv.qname.clone(),
                status: "covered",
                detail: format!(
                    "current observation set separates passing and violating fibers for `{}` across {} subject(s)",
                    inv.qname,
                    matching_sids.len()
                ),
                recommended_addition: None,
            });
        }
    }
    Ok(())
}

fn diagnose_operation_guard_coverage(
    env: &CoverageEnv<'_>,
    target_ops: &[&IrOperation],
    suite: &crate::plan_obs::test_cases::DerivedTestSuite,
    acc: &mut CoverageAcc,
) -> CoverageStepResult {
    let CoverageEnv {
        ctx,
        snap_id,
        snap,
        active_conditions,
        candidate_pool,
        ..
    } = *env;
    let CoverageAcc {
        items,
        missing_slots,
        rec_additions,
    } = acc;
    // --- 次元 2: `operation` `when` ガード分岐カバレッジ（全 subject ごとに基底スナップショットを含めて検査） ---
    for op in target_ops {
        let Some(when_expr) = &op.when_expr else {
            continue;
        };

        let Some((op_pname, ent_tq)) = (op.params.len() == 1)
            .then(|| {
                resolve_entity_type_name(&op.params[0].1).map(|tq| (op.params[0].0.as_str(), tq))
            })
            .flatten()
        else {
            items.push(CoverageItem {
                dimension: "operation_guard",
                target: op.qname.clone(),
                status: "untested_branch",
                detail: format!(
                    "operation `{}` takes {} param(s); single-entity finite guard coverage out of scope",
                    op.qname,
                    op.params.len()
                ),
                recommended_addition: None,
            });
            continue;
        };

        let matching_sids: Vec<&String> = snap
            .subjects
            .iter()
            .filter(|(_, s)| type_qname_matches(&s.type_qname, ent_tq))
            .map(|(sid, _)| sid)
            .collect();
        if matching_sids.is_empty() {
            items.push(CoverageItem {
                dimension: "operation_guard",
                target: op.qname.clone(),
                status: "untested_branch",
                detail: format!(
                    "operation `{}` has no subject of type `{ent_tq}` in snapshot `{snap_id}`",
                    op.qname
                ),
                recommended_addition: None,
            });
            continue;
        }

        let mut first_unseparated: Option<UnseparatedGap> = None;
        let mut any_unobserved = false;
        let mut any_subject_fully_covered = false;
        let mut inapplicable_sids: BTreeSet<&str> = BTreeSet::new();
        let mut first_untested: Option<String> = None;
        let empty_ov = SnapshotOverlay::for_snapshot(snap_id);

        for sid in &matching_sids {
            let mut pass_cands: Vec<GoalCandidate> = suite
                .cases
                .iter()
                .filter(|c| {
                    c.law_decl == op.qname
                        && c.category == "guard_pass"
                        && c.subject_id.as_deref() == Some(sid.as_str())
                })
                .map(|c| test_case_to_goal_candidate(snap_id, c))
                .collect();
            let mut reject_cands: Vec<GoalCandidate> = suite
                .cases
                .iter()
                .filter(|c| {
                    c.law_decl == op.qname
                        && c.category == "guard_reject"
                        && c.subject_id.as_deref() == Some(sid.as_str())
                })
                .map(|c| test_case_to_goal_candidate(snap_id, c))
                .collect();

            match eval_operation_guard(ctx, snap_id, sid, op_pname, when_expr, &empty_ov) {
                Ok(GuardEval::True) => pass_cands.push(GoalCandidate {
                    id: format!("base:{sid}"),
                    subject_id: Some((*sid).clone()),
                    overlay: None,
                    locations: Vec::new(),
                }),
                Ok(GuardEval::False) => {
                    inapplicable_sids.insert(sid.as_str());
                    reject_cands.push(GoalCandidate {
                        id: format!("base:{sid}"),
                        subject_id: Some((*sid).clone()),
                        overlay: None,
                        locations: Vec::new(),
                    });
                }
                Ok(GuardEval::Missing(ms)) => {
                    missing_slots.extend(ms);
                    any_unobserved = true;
                }
                Err(e) => return Err(env.eval_err(e)),
            }

            if pass_cands.is_empty() || reject_cands.is_empty() {
                if first_untested.is_none() {
                    first_untested = Some(format!(
                        "operation `{}` guard on `{sid}` lacks both pass ({}) and reject ({}) witness cases",
                        op.qname,
                        pass_cands.len(),
                        reject_cands.len()
                    ));
                }
                continue;
            }

            let active_for_ent = filter_conditions_for_candidates(
                snap_id,
                snap,
                &ctx.ir.visibility_cover.views,
                active_conditions,
                &pass_cands,
                &reject_cands,
            );
            let split = match find_unseparated_pair(
                ctx,
                snap_id,
                snap,
                &pass_cands,
                &reject_cands,
                &active_for_ent,
                missing_slots,
            ) {
                Ok(s) => s,
                Err(e) => return Err(env.eval_err(e)),
            };

            match split {
                FiberCheckOutcome::Unobserved => {
                    any_unobserved = true;
                }
                FiberCheckOutcome::Unseparated(p_id, r_id, obs_disp) => {
                    let pool_for_ent = filter_conditions_for_candidates(
                        snap_id,
                        snap,
                        &ctx.ir.visibility_cover.views,
                        candidate_pool,
                        &pass_cands,
                        &reject_cands,
                    );
                    let best_add = match find_min_cost_separating_addition(
                        ctx,
                        snap_id,
                        snap,
                        &pass_cands,
                        &reject_cands,
                        &active_for_ent,
                        &pool_for_ent,
                    ) {
                        Ok(v) => v,
                        Err(e) => return Err(env.eval_err(e)),
                    };
                    if let Some((ref cond_name, ref cost)) = best_add {
                        let entry = rec_additions
                            .entry(cond_name.clone())
                            .or_insert_with(|| (cost.clone(), Vec::new()));
                        if !entry.1.contains(&op.qname) {
                            entry.1.push(op.qname.clone());
                        }
                    }
                    if first_unseparated.is_none() {
                        first_unseparated = Some((p_id, r_id, obs_disp, best_add));
                    }
                }
                FiberCheckOutcome::Separated => {
                    let sid_tag = format!(" on `{sid}` ");
                    let sid_has_omission = suite
                        .omitted
                        .iter()
                        .any(|o| o.law_decl == op.qname && o.detail.contains(&sid_tag));
                    if !sid_has_omission {
                        any_subject_fully_covered = true;
                    }
                }
            }
        }

        if let Some((p_id, r_id, obs_disp, best_add)) = first_unseparated {
            items.push(CoverageItem {
                dimension: "operation_guard",
                target: op.qname.clone(),
                status: "fiber_unseparated",
                detail: format!(
                    "guard_pass `{p_id}` and guard_reject `{r_id}` share identical observation `{obs_disp}` for `{}`",
                    op.qname
                ),
                recommended_addition: best_add,
            });
        } else if any_unobserved {
            items.push(CoverageItem {
                dimension: "operation_guard",
                target: op.qname.clone(),
                status: "unobserved",
                detail: format!(
                    "active observation(s) could not be evaluated on `{}` guard witness states due to missing slot(s)",
                    op.qname
                ),
                recommended_addition: None,
            });
        } else if !any_subject_fully_covered && let Some(untested_detail) = first_untested {
            items.push(CoverageItem {
                dimension: "operation_guard",
                target: op.qname.clone(),
                status: "untested_branch",
                detail: untested_detail,
                recommended_addition: None,
            });
        } else if let Some(om) = suite.omitted.iter().find(|o| {
            let from_inapplicable_subject = inapplicable_sids
                .iter()
                .any(|sid| o.detail.contains(&format!(" on `{sid}` ")));
            o.law_decl == op.qname
                && !(any_subject_fully_covered
                    && o.reason_code == "guard_branch_not_reached"
                    && from_inapplicable_subject)
        }) {
            items.push(CoverageItem {
                dimension: "operation_guard",
                target: op.qname.clone(),
                status: "untested_branch",
                detail: om.detail.clone(),
                recommended_addition: None,
            });
        } else {
            items.push(CoverageItem {
                dimension: "operation_guard",
                target: op.qname.clone(),
                status: "covered",
                detail: format!(
                    "current observation set separates guard_pass and guard_reject branches for `{}` across {} subject(s)",
                    op.qname,
                    matching_sids.len()
                ),
                recommended_addition: None,
            });
        }
    }
    Ok(())
}

fn diagnose_fault_hypothesis_coverage(
    env: &CoverageEnv<'_>,
    interp_opt: Option<&archsig_ir::model::IrInterpretation>,
    target_invs: &[&IrInvariant],
    change_decl: Option<&archsig_ir::model::IrChange>,
    law_module: Option<&str>,
    acc: &mut CoverageAcc,
) -> CoverageStepResult {
    let CoverageEnv {
        ctx,
        cache_key,
        canonical_args,
        snap_id,
        snap,
        goal,
        active_conditions,
        candidate_pool,
        inputs_doc,
    } = *env;
    let CoverageAcc {
        items,
        missing_slots,
        rec_additions,
    } = acc;
    // --- 次元 3: 故障仮説（`interpretation`）カバレッジ ---
    let target_interps: Vec<&archsig_ir::model::IrInterpretation> = if let Some(it) = interp_opt {
        vec![it]
    } else {
        ctx.ir
            .candidate_family
            .interpretations
            .values()
            .filter(|it| it.on_snapshot == snap_id)
            .collect()
    };

    if goal != PlanObsGoal::Detect && target_interps.is_empty() {
        return Err(Box::new(finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "plan-obs",
                canonical_args,
                code: UndeterminedCode::FiniteEnumerationOutOfScope,
                detail: format!(
                    "plan-obs --coverage --goal {} requires at least one `interpretation` on snapshot `{snap_id}` (pass `--interpretation <Name>` or declare an `interpretation` on `{snap_id}`)",
                    goal.as_str()
                ),
                backends_used: vec![BackendKind::BasicEval, BackendKind::CheckFibers],
                scope_kind: ProofScopeKind::BoundedModelCheck,
                vacuously_true_empty_fiber: false,
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc: inputs_doc.clone(),
                limit_info: None,
            },
        )));
    }

    for interp in target_interps {
        let mut branch_cands: Vec<GoalCandidate> = Vec::with_capacity(interp.branches.len());
        let mut parametric_skip = false;
        'branch_loop: for br in &interp.branches {
            if !br.params.is_empty() || br.where_expr.is_some() {
                parametric_skip = true;
                break 'branch_loop;
            }
            let mut ov = SnapshotOverlay::for_snapshot(snap_id);
            for (sid, fld, bval, _, _) in &br.assigns {
                match bval {
                    archsig_ir::CheckedBranchVal::Value(opt_v) => {
                        ov.insert_opt((sid.clone(), fld.clone()), opt_v.clone());
                    }
                    archsig_ir::CheckedBranchVal::Expr(_) => {
                        parametric_skip = true;
                        break 'branch_loop;
                    }
                }
            }
            let locs = ctx
                .ir
                .object_model
                .origins
                .get(&br.by_origin)
                .and_then(provenance_to_location)
                .into_iter()
                .collect();
            branch_cands.push(GoalCandidate {
                id: br.id.clone(),
                subject_id: None,
                overlay: Some(ov),
                locations: locs,
            });
        }
        if parametric_skip {
            items.push(CoverageItem {
                dimension: "fault_hypothesis",
                target: interp.id.clone(),
                status: "untested_boundary",
                detail: format!(
                    "interpretation `{}` contains parametric/expression branches outside finite coverage enumeration",
                    interp.id
                ),
                recommended_addition: None,
            });
            continue;
        }
        // 各ブランチを個別に目標状態評価し、一部ブランチの欠測や非中断評価不能で他ブランチ対の確定反例が隠蔽されないようにする
        let mut det_cands: Vec<GoalCandidate> = Vec::new();
        let mut det_states: Vec<crate::plan_obs::goal::CandidateGoalState> = Vec::new();
        let mut has_branch_missing = false;
        let mut first_branch_untested: Option<String> = None;

        for br_cand in branch_cands {
            match build_candidate_goal_states(
                ctx,
                &GoalStateBuildSpec {
                    snap_id,
                    candidates: std::slice::from_ref(&br_cand),
                    target_invs,
                    goal,
                    change_decl,
                    relative_repair_keys: false,
                    law_module,
                },
            ) {
                Ok((mut one_states, ms)) => {
                    if !ms.is_empty() {
                        missing_slots.extend(ms);
                        has_branch_missing = true;
                    } else if let Some(st) = one_states.pop() {
                        det_cands.push(br_cand);
                        det_states.push(st);
                    }
                }
                Err(stop) if !is_hard_goal_stop(&stop) => match stop {
                    GoalEvalStop::Undetermined {
                        detail,
                        missing_slots: ms,
                        ..
                    } => {
                        if !ms.is_empty() {
                            missing_slots.extend(ms);
                            has_branch_missing = true;
                        } else if first_branch_untested.is_none() {
                            first_branch_untested = Some(detail);
                        }
                    }
                    GoalEvalStop::Eval(e) => {
                        if let archsig_eval::EvalError::Undetermined {
                            missing_slots: ms,
                            detail,
                            ..
                        } = e
                        {
                            if !ms.is_empty() {
                                missing_slots.extend(ms);
                                has_branch_missing = true;
                            } else if first_branch_untested.is_none() {
                                first_branch_untested = Some(detail);
                            }
                        } else if first_branch_untested.is_none() {
                            first_branch_untested = Some(e.to_string());
                        }
                    }
                    GoalEvalStop::Fatal(_) => {}
                },
                Err(stop) => return Err(env.goal_stop(stop)),
            }
        }

        // 目標状態が確定したブランチについて現在の観測条件集合での同時観測ファイバーを個別計算
        let active_refs: Vec<&GoalCondition<'_>> = active_conditions.iter().collect();
        let mut obs_cands: Vec<GoalCandidate> = Vec::new();
        let mut obs_states: Vec<crate::plan_obs::goal::CandidateGoalState> = Vec::new();
        let mut fibers: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        for (cand, state) in det_cands.into_iter().zip(det_states.into_iter()) {
            let mut local_ms = BTreeSet::new();
            match eval_tuple_key(ctx, snap_id, snap, &cand, &active_refs, &mut local_ms) {
                Ok(Some(obs_key)) => {
                    let idx = obs_cands.len();
                    obs_cands.push(cand);
                    obs_states.push(state);
                    fibers.entry(obs_key).or_default().push(idx);
                }
                Ok(None) => {
                    missing_slots.extend(local_ms);
                    has_branch_missing = true;
                }
                Err(e) if !is_hard_eval_error(&e) => {
                    if let archsig_eval::EvalError::Undetermined {
                        missing_slots: ms,
                        detail,
                        ..
                    } = e
                    {
                        if !ms.is_empty() {
                            missing_slots.extend(ms);
                            has_branch_missing = true;
                        } else if first_branch_untested.is_none() {
                            first_branch_untested = Some(detail);
                        }
                    } else if first_branch_untested.is_none() {
                        first_branch_untested = Some(e.to_string());
                    }
                }
                Err(e) => return Err(env.eval_err(e)),
            }
        }

        let mut active_split = None;
        for (obs_key, f_idxs) in &fibers {
            if let Err(cx) = check_fiber_goal(goal, f_idxs, &obs_cands, &obs_states, obs_key) {
                active_split = Some(cx);
                break;
            }
        }

        if let Some(cx) = active_split {
            // 現在観測集合 `active_conditions` に 1 条件 `extra` を追加した結合観測で goal を満たす最小費用追加条件を探索
            let active_names: BTreeSet<&str> =
                active_conditions.iter().map(|c| c.name.as_str()).collect();
            let mut sorted_pool: Vec<&GoalCondition<'_>> = candidate_pool
                .iter()
                .filter(|c| !active_names.contains(c.name.as_str()))
                .collect();
            sorted_pool.sort_by(|a, b| a.cost.cmp(&b.cost).then_with(|| a.name.cmp(&b.name)));
            let mut best_add: Option<(String, IrRat)> = None;
            for extra in sorted_pool {
                let mut combined = active_conditions.to_vec();
                combined.push(extra.clone());
                let (comb_reports, comb_missing) = match evaluate_conditions_for_goal(
                    ctx,
                    snap_id,
                    snap,
                    &obs_cands,
                    &obs_states,
                    &combined,
                    goal,
                ) {
                    Ok(v) => v,
                    Err(stop) if !is_hard_goal_stop(&stop) => continue,
                    Err(stop) => return Err(env.goal_stop(stop)),
                };
                if !comb_missing.is_empty() {
                    continue;
                }
                let satisfied = if combined.len() >= 2 {
                    comb_reports
                        .iter()
                        .find(|r| r.is_combined)
                        .is_some_and(|r| r.goal_satisfied)
                } else {
                    comb_reports.first().is_some_and(|r| r.goal_satisfied)
                };
                if satisfied {
                    best_add = Some((extra.name.clone(), extra.cost.clone()));
                    break;
                }
            }
            if best_add.is_none() {
                match evaluate_conditions_for_goal(
                    ctx,
                    snap_id,
                    snap,
                    &obs_cands,
                    &obs_states,
                    candidate_pool,
                    goal,
                ) {
                    Ok((pool_reports, _)) => {
                        let best_list = select_min_cost_satisfying(&pool_reports);
                        best_add = best_list
                            .first()
                            .map(|r| (r.condition.clone(), r.observation_cost.clone()));
                    }
                    Err(stop) if !is_hard_goal_stop(&stop) => {}
                    Err(stop) => return Err(env.goal_stop(stop)),
                }
            }
            if let Some((ref cond_name, ref cost)) = best_add {
                let entry = rec_additions
                    .entry(cond_name.clone())
                    .or_insert_with(|| (cost.clone(), Vec::new()));
                if !entry.1.contains(&interp.id) {
                    entry.1.push(interp.id.clone());
                }
            }
            items.push(CoverageItem {
                dimension: "fault_hypothesis",
                target: interp.id.clone(),
                status: "fiber_unseparated",
                detail: format!(
                    "interpretation `{}` (--goal {}) has unseparated fault fiber ({} vs {} under `{}`): {}",
                    interp.id,
                    goal.as_str(),
                    cx.first_id,
                    cx.second_id,
                    cx.observation_display,
                    cx.reason
                ),
                recommended_addition: best_add,
            });
        } else if has_branch_missing {
            items.push(CoverageItem {
                dimension: "fault_hypothesis",
                target: interp.id.clone(),
                status: "unobserved",
                detail: format!(
                    "interpretation `{}` depends on unobserved slot(s)",
                    interp.id
                ),
                recommended_addition: None,
            });
        } else if let Some(untested_detail) = first_branch_untested {
            items.push(CoverageItem {
                dimension: "fault_hypothesis",
                target: interp.id.clone(),
                status: "untested_boundary",
                detail: untested_detail,
                recommended_addition: None,
            });
        } else {
            items.push(CoverageItem {
                dimension: "fault_hypothesis",
                target: interp.id.clone(),
                status: "covered",
                detail: format!(
                    "current observation set satisfies `--goal {}` across all {} branch(es) of `{}`",
                    goal.as_str(),
                    obs_cands.len(),
                    interp.id
                ),
                recommended_addition: None,
            });
        }
    }
    Ok(())
}

fn finalize_coverage_outcome(
    env: &CoverageEnv<'_>,
    acc: CoverageAcc,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let CoverageEnv {
        ctx,
        cache_key,
        canonical_args,
        snap_id,
        goal,
        active_conditions,
        inputs_doc,
        ..
    } = *env;
    let CoverageAcc {
        items,
        missing_slots,
        rec_additions,
    } = acc;
    // 集計・判定
    let covered_count = items.iter().filter(|i| i.status == "covered").count();
    let unobserved_count = items.iter().filter(|i| i.status == "unobserved").count();
    let unseparated_count = items
        .iter()
        .filter(|i| i.status == "fiber_unseparated")
        .count();
    let untested_count = items
        .iter()
        .filter(|i| i.status == "untested_boundary" || i.status == "untested_branch")
        .count();
    let gap_count = items.len().saturating_sub(covered_count);

    let active_names: Vec<WireJson> = active_conditions
        .iter()
        .map(|c| WireJson::Str(c.name.clone()))
        .collect();
    let build_coverage_cert = |rec_wire: Vec<WireJson>| {
        let mut certificates = BTreeMap::new();
        certificates.insert(
            "coverage_diagnosis".to_owned(),
            WireJson::obj([
                ("snapshot", WireJson::Str(snap_id.to_owned())),
                ("goal", WireJson::Str(goal.as_str().to_owned())),
                ("active_observations", WireJson::Arr(active_names.clone())),
                ("total_items", WireJson::Nat(items.len() as u64)),
                ("covered_count", WireJson::Nat(covered_count as u64)),
                ("gap_count", WireJson::Nat(gap_count as u64)),
                ("unobserved_count", WireJson::Nat(unobserved_count as u64)),
                (
                    "fiber_unseparated_count",
                    WireJson::Nat(unseparated_count as u64),
                ),
                ("untested_count", WireJson::Nat(untested_count as u64)),
                (
                    "items",
                    WireJson::Arr(items.iter().map(CoverageItem::to_wire_json).collect()),
                ),
                ("recommended_additions", WireJson::Arr(rec_wire)),
            ]),
        );
        certificates
    };
    let append_gap_findings = |out: &mut Vec<Finding>, blocking_unseparated: bool| {
        for (idx, item) in items.iter().enumerate() {
            if item.status == "covered" {
                continue;
            }
            out.push(Finding {
                id: format!("plan-obs.coverage.gap.{idx}"),
                kind: FindingKind::VisibilityGap,
                severity: if blocking_unseparated && item.status == "fiber_unseparated" {
                    Severity::Blocking
                } else {
                    Severity::Warning
                },
                code: FindingCode::Domain(archsig_ir::DomainFindingCode::CoverageGap),
                title: format!("[{} / {}] {}", item.dimension, item.status, item.target),
                detail: WireJson::obj([
                    ("gap_kind", WireJson::Str(item.status.to_owned())),
                    ("target", WireJson::Str(item.target.clone())),
                    ("dimension", WireJson::Str(item.dimension.to_owned())),
                    ("detail", WireJson::Str(item.detail.clone())),
                ]),
                locations: Vec::new(),
            });
        }
    };

    // 評価対象項目が 0 件の場合は空疎真で Established にせず、coverage_diagnosis を保持したまま fail-closed Undetermined (exit 2)
    if items.is_empty() {
        let code = UndeterminedCode::ApplicabilityConditionNotMet;
        let detail = format!(
            "coverage diagnosis on `{snap_id}` found 0 evaluable invariants, guarded operations, or interpretations"
        );
        return finalize_compute_outcome(
            ctx,
            Some(cache_key),
            ComputeOutcomeArgs {
                command: "plan-obs",
                canonical_args,
                verdict: Verdict::Undetermined,
                interrupt_kind: None,
                summary: detail.clone(),
                findings: vec![Finding {
                    id: "plan-obs.undetermined.0".to_owned(),
                    kind: FindingKind::UndeterminedReason,
                    severity: Severity::Blocking,
                    code: FindingCode::Undetermined(code),
                    title: format!("plan-obs: undetermined ({})", code.as_str()),
                    detail: archsig_ir::finding_detail::undetermined_detail(code, detail.clone()),
                    locations: Vec::new(),
                }],
                candidates: Vec::new(),
                missing_slots: Vec::new(),
                next_actions: vec![NextAction::AskHuman {
                    gate: archsig_ir::HumanGate::ReviewConstraintsOrScope,
                    options: vec!["add_single_entity_declarations".to_owned()],
                    reason: detail.clone(),
                }],
                scope_kind: ProofScopeKind::BoundedModelCheck,
                backends_used: vec![BackendKind::BasicEval, BackendKind::CheckFibers],
                applicability_satisfied: false,
                bounded: true,
                vacuously_true_empty_fiber: false,
                reevaluation_verified: false,
                caveat: "coverage diagnosis found 0 evaluable single-entity items".to_owned(),
                applicability_checks: vec![ApplicabilityCheck {
                    name: code.as_str().to_owned(),
                    passed: false,
                    detail,
                }],
                certificates: build_coverage_cert(Vec::new()),
                reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
                inputs_doc: inputs_doc.clone(),
            },
        );
    }

    // 確定反例（fiber_unseparated）が 0 件のまま未観測・適用範囲外（untested）が残る場合は
    // 診断明細（`certificates.coverage_diagnosis`）を保持したまま fail-closed Undetermined (exit 2) を返す。
    if unseparated_count == 0 && (unobserved_count > 0 || untested_count > 0) {
        let slots = slot_keys_to_missing_slots(ctx.ir, snap_id, &missing_slots);
        let mut actions: Vec<NextAction> = slots
            .iter()
            .map(|m| NextAction::RecordObservation {
                snapshot: m.snapshot.clone(),
                subject: m.subject.clone(),
                field: m.field.clone(),
                suggested_locations: m.suggested_locations.clone(),
                reason: format!(
                    "observe missing slot `{}.{}` for coverage diagnosis",
                    m.subject, m.field
                ),
            })
            .collect();
        let (code, detail) = if unobserved_count > 0 && !slots.is_empty() {
            (
                UndeterminedCode::UnobservedDependency,
                format!(
                    "coverage diagnosis on `{snap_id}` found {unobserved_count} unobserved and {untested_count} untested declaration(s) across {} missing slot(s)",
                    slots.len()
                ),
            )
        } else {
            let untested_targets: Vec<String> = items
                .iter()
                .filter(|i| i.status != "covered")
                .map(|i| format!("{} ({})", i.target, i.status))
                .collect();
            (
                UndeterminedCode::FiniteEnumerationOutOfScope,
                format!(
                    "coverage diagnosis on `{snap_id}` could not complete finite coverage ({untested_count} untested, {unobserved_count} unobserved): {}",
                    untested_targets.join(", ")
                ),
            )
        };
        if actions.is_empty() {
            actions.push(NextAction::AskHuman {
                gate: archsig_ir::HumanGate::ReviewConstraintsOrScope,
                options: vec![
                    "narrow_target_declarations".to_owned(),
                    "expand_snapshot_subjects".to_owned(),
                ],
                reason: detail.clone(),
            });
        }
        let mut undet_findings = vec![Finding {
            id: "plan-obs.undetermined.0".to_owned(),
            kind: FindingKind::UndeterminedReason,
            severity: Severity::Blocking,
            code: FindingCode::Undetermined(code),
            title: format!("plan-obs: undetermined ({})", code.as_str()),
            detail: if code == UndeterminedCode::UnobservedDependency {
                let slot_strs: Vec<String> = slots
                    .iter()
                    .map(|m| format!("{}.{}", m.subject, m.field))
                    .collect();
                archsig_ir::finding_detail::unobserved_dependency_detail(
                    detail.clone(),
                    slot_strs,
                    &[("snapshot", WireJson::Str(snap_id.to_owned()))],
                )
            } else {
                archsig_ir::finding_detail::undetermined_detail(code, detail.clone())
            },
            locations: Vec::new(),
        }];
        append_gap_findings(&mut undet_findings, false);
        return finalize_compute_outcome(
            ctx,
            Some(cache_key),
            ComputeOutcomeArgs {
                command: "plan-obs",
                canonical_args,
                verdict: Verdict::Undetermined,
                interrupt_kind: None,
                summary: detail.clone(),
                findings: undet_findings,
                candidates: Vec::new(),
                missing_slots: slots,
                next_actions: actions,
                scope_kind: ProofScopeKind::BoundedModelCheck,
                backends_used: vec![BackendKind::BasicEval, BackendKind::CheckFibers],
                applicability_satisfied: false,
                bounded: true,
                vacuously_true_empty_fiber: false,
                reevaluation_verified: false,
                caveat: "coverage diagnosis is undetermined; inspect certificates.coverage_diagnosis for per-item status".to_owned(),
                applicability_checks: vec![ApplicabilityCheck {
                    name: code.as_str().to_owned(),
                    passed: false,
                    detail,
                }],
                certificates: build_coverage_cert(Vec::new()),
                reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
                inputs_doc: inputs_doc.clone(),
            },
        );
    }

    let mut findings = Vec::new();
    append_gap_findings(&mut findings, true);

    // 最小追加観測条件を費用順に候補出力
    let mut rec_sorted: Vec<(String, IrRat, Vec<String>)> = rec_additions
        .into_iter()
        .map(|(name, (cost, targets))| (name, cost, targets))
        .collect();
    rec_sorted.sort_by(|a, b| a.1.cmp(&b.1).then_with(|| a.0.cmp(&b.0)));

    let mut candidates = Vec::new();
    let mut rec_wire = Vec::new();
    let mut next_actions = Vec::new();
    for (name, cost, covers) in &rec_sorted {
        let cost_str = format_ir_rat(cost);
        let payload = WireJson::obj([
            ("condition", WireJson::Str(name.clone())),
            ("observe_cost", WireJson::Str(cost_str.clone())),
            (
                "resolves_targets",
                WireJson::Arr(covers.iter().cloned().map(WireJson::Str).collect()),
            ),
        ]);
        candidates.push(CandidateEntry {
            index: candidates.len(),
            kind: "coverage_recommendation".to_owned(),
            label: format!(
                "add observation `{name}` (cost {cost_str}, resolves {} gap(s))",
                covers.len()
            ),
            cost: Some(cost_str),
            payload: payload.clone(),
        });
        rec_wire.push(payload);
    }

    let missing_out = slot_keys_to_missing_slots(ctx.ir, snap_id, &missing_slots);
    for m in &missing_out {
        next_actions.push(NextAction::RecordObservation {
            snapshot: m.snapshot.clone(),
            subject: m.subject.clone(),
            field: m.field.clone(),
            suggested_locations: m.suggested_locations.clone(),
            reason: format!("observe missing slot `{}.{}`", m.subject, m.field),
        });
    }

    let verdict = if unseparated_count == 0 {
        Verdict::Established
    } else {
        Verdict::Refuted
    };

    let certificates = build_coverage_cert(rec_wire);

    let summary = if gap_count == 0 {
        format!(
            "plan-obs --coverage: all {covered_count}/{} Law item(s) covered on `{snap_id}`",
            items.len()
        )
    } else {
        format!(
            "plan-obs --coverage: {gap_count} coverage gap(s) detected on `{snap_id}` ({unseparated_count} unseparated fiber, {unobserved_count} unobserved, {untested_count} untested; {} addition(s) recommended)",
            rec_sorted.len()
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
            candidates,
            missing_slots: missing_out,
            next_actions,
            scope_kind: ProofScopeKind::BoundedModelCheck,
            backends_used: vec![BackendKind::BasicEval, BackendKind::CheckFibers],
            applicability_satisfied: true,
            bounded: true,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: true,
            caveat: "specification distinguishability coverage over Evaluator-verified boundary/negative/guard witnesses and declared interpretations".to_owned(),
            applicability_checks: Vec::new(),
            certificates,
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
            inputs_doc: inputs_doc.clone(),
        },
    )
}

fn build_coverage_inputs_doc(req: &PlanObsRequest, snap_id: Option<&str>) -> WireJson {
    WireJson::obj([
        ("mode", WireJson::Str("coverage".to_owned())),
        (
            "snapshot",
            snap_id.map_or(WireJson::Null, |s| WireJson::Str(s.to_owned())),
        ),
        (
            "interpretation",
            req.interpretation
                .as_ref()
                .map_or(WireJson::Null, |i| WireJson::Str(i.clone())),
        ),
        (
            "targets",
            WireJson::Arr(req.targets.iter().cloned().map(WireJson::Str).collect()),
        ),
        (
            "exposes",
            WireJson::Arr(req.exposes.iter().cloned().map(WireJson::Str).collect()),
        ),
        (
            "goal",
            req.goal
                .map_or(WireJson::Null, |g| WireJson::Str(g.as_str().to_owned())),
        ),
        (
            "law_module",
            req.law_module
                .as_ref()
                .map_or(WireJson::Null, |m| WireJson::Str(m.clone())),
        ),
    ])
}

fn collect_active_coverage_conditions<'a>(
    ctx: &'a CompileCtx<'_>,
    snap_id: &str,
    snap: &IrSnapshot,
    explicit_exposes: &[String],
    law_module: Option<&str>,
    field_costs: &crate::shigure_bridge::FieldObserveCosts,
) -> Result<Vec<GoalCondition<'a>>, GoalEvalStop> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();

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
                if ex.when_expr.is_some() {
                    return Err(GoalEvalStop::Undetermined {
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        detail: format!(
                            "expose `{}` has a `when` guard; guarded expose is outside `--coverage`",
                            ex.qname
                        ),
                        missing_slots: BTreeSet::new(),
                        limit_info: None,
                    });
                }
                let matching: Vec<&String> = snap
                    .subjects
                    .iter()
                    .filter(|(_, s)| type_qname_matches(&s.type_qname, tq))
                    .map(|(id, _)| id)
                    .collect();
                if matching.is_empty() {
                    return Err(GoalEvalStop::Fatal(IrError::usage(
                        "unknown_expose",
                        format!(
                            "`--expose {}` targets entity `{tq}`, which has no subjects in `{snap_id}`",
                            ex.qname
                        ),
                    )));
                }
                for sid in matching {
                    let name = format!("{}:{sid}", ex.qname);
                    if seen.insert(name.clone()) {
                        out.push(GoalCondition {
                            name,
                            cost: expose_observe_cost(ex, field_costs),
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
                let matching: Vec<&String> = snap
                    .subjects
                    .iter()
                    .filter(|(_, s)| type_qname_matches(&s.type_qname, tq))
                    .map(|(id, _)| id)
                    .collect();
                if matching.is_empty() {
                    return Err(GoalEvalStop::Fatal(IrError::usage(
                        "unknown_expose",
                        format!(
                            "`--expose {}` (view) targets entity `{tq}`, which has no subjects in `{snap_id}`",
                            v.qname
                        ),
                    )));
                }
                for sid in matching {
                    let name = format!("view:{}:{sid}", v.qname);
                    if seen.insert(name.clone()) {
                        out.push(GoalCondition {
                            name,
                            cost: view_observe_cost(v, field_costs),
                            kind: GoalConditionKind::View {
                                view: v,
                                fixed_subject: Some(sid.clone()),
                            },
                        });
                    }
                }
                continue;
            }
            if let Some((sid, fld)) = raw.split_once('.') {
                let Some(subj) = snap.subjects.get(sid) else {
                    return Err(GoalEvalStop::Fatal(IrError::usage(
                        "unknown_expose",
                        format!(
                            "`--expose {raw}` does not match any expose, view, or subject `{sid}` in `{snap_id}`"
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
                            "`--expose {raw}` references unknown field `{fld}` on subject `{sid}`"
                        ),
                    )));
                }
                let name = format!("{sid}.{fld}");
                if seen.insert(name.clone()) {
                    out.push(GoalCondition {
                        name,
                        cost: slot_observe_cost(&subj.type_qname, fld, field_costs),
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

    // 未指定時: 対象モジュール（またはワークスペース全体）内の非ガード単一エンティティ `expose`（優先）および `view` を現在観測集合とする
    let mut subjects_with_expose: BTreeSet<String> = BTreeSet::new();
    for ex in ctx.ir.visibility_cover.exposes.values() {
        if ex.params.len() != 1
            || ex.when_expr.is_some()
            || !law_module.is_none_or(|lm| ex.module == lm)
        {
            continue;
        }
        let Some(tq) = ex
            .params
            .first()
            .and_then(|(_, t)| resolve_entity_type_name(t))
        else {
            continue;
        };
        for (sid, s) in &snap.subjects {
            if !type_qname_matches(&s.type_qname, tq) {
                continue;
            }
            subjects_with_expose.insert(sid.clone());
            let name = format!("{}:{sid}", ex.qname);
            if seen.insert(name.clone()) {
                out.push(GoalCondition {
                    name,
                    cost: expose_observe_cost(ex, field_costs),
                    kind: GoalConditionKind::Expose {
                        expose: ex,
                        fixed_subject: Some(sid.clone()),
                    },
                });
            }
        }
    }
    for v in ctx.ir.visibility_cover.views.values() {
        if v.params.len() != 1 || !law_module.is_none_or(|lm| v.module == lm) {
            continue;
        }
        let Some(tq) = v
            .params
            .first()
            .and_then(|(_, t)| resolve_entity_type_name(t))
        else {
            continue;
        };
        for (sid, s) in &snap.subjects {
            if subjects_with_expose.contains(sid) || !type_qname_matches(&s.type_qname, tq) {
                continue;
            }
            let name = format!("view:{}:{sid}", v.qname);
            if seen.insert(name.clone()) {
                out.push(GoalCondition {
                    name,
                    cost: view_observe_cost(v, field_costs),
                    kind: GoalConditionKind::View {
                        view: v,
                        fixed_subject: Some(sid.clone()),
                    },
                });
            }
        }
    }
    Ok(out)
}

fn collect_candidate_addition_pool<'a>(
    ctx: &'a CompileCtx<'_>,
    snap: &IrSnapshot,
    law_module: Option<&str>,
    field_costs: &crate::shigure_bridge::FieldObserveCosts,
) -> Vec<GoalCondition<'a>> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    for v in ctx.ir.visibility_cover.views.values() {
        if v.params.len() != 1 || !law_module.is_none_or(|lm| v.module == lm) {
            continue;
        }
        let Some(tq) = v
            .params
            .first()
            .and_then(|(_, t)| resolve_entity_type_name(t))
        else {
            continue;
        };
        for (sid, s) in &snap.subjects {
            if !type_qname_matches(&s.type_qname, tq) {
                continue;
            }
            let name = format!("view:{}:{sid}", v.qname);
            if seen.insert(name.clone()) {
                out.push(GoalCondition {
                    name,
                    cost: view_observe_cost(v, field_costs),
                    kind: GoalConditionKind::View {
                        view: v,
                        fixed_subject: Some(sid.clone()),
                    },
                });
            }
        }
    }
    for ex in ctx.ir.visibility_cover.exposes.values() {
        if ex.params.len() != 1
            || ex.when_expr.is_some()
            || !law_module.is_none_or(|lm| ex.module == lm)
        {
            continue;
        }
        let Some(tq) = ex
            .params
            .first()
            .and_then(|(_, t)| resolve_entity_type_name(t))
        else {
            continue;
        };
        for (sid, s) in &snap.subjects {
            if !type_qname_matches(&s.type_qname, tq) {
                continue;
            }
            let name = format!("{}:{sid}", ex.qname);
            if seen.insert(name.clone()) {
                out.push(GoalCondition {
                    name,
                    cost: expose_observe_cost(ex, field_costs),
                    kind: GoalConditionKind::Expose {
                        expose: ex,
                        fixed_subject: Some(sid.clone()),
                    },
                });
            }
        }
    }
    for (sid, s) in &snap.subjects {
        for fname in s.fields.keys() {
            let name = format!("{sid}.{fname}");
            if seen.insert(name.clone()) {
                out.push(GoalCondition {
                    name,
                    cost: slot_observe_cost(&s.type_qname, fname, field_costs),
                    kind: GoalConditionKind::Slot {
                        subject_id: sid.clone(),
                        field_name: fname.clone(),
                    },
                });
            }
        }
    }
    out
}

fn test_case_to_goal_candidate(snap_id: &str, tc: &DerivedTestCase) -> GoalCandidate {
    let mut ov = SnapshotOverlay::for_snapshot(snap_id);
    for ((s, f), v) in &tc.given_overlay {
        ov.insert_known((s.clone(), f.clone()), v.clone());
    }
    GoalCandidate {
        id: tc.id.clone(),
        subject_id: tc.subject_id.clone(),
        overlay: Some(ov),
        locations: Vec::new(),
    }
}

fn collect_invariant_pass_fail_states_for_subject(
    env: &CoverageEnv<'_>,
    inv: &IrInvariant,
    ent_tq: &str,
    sid: &str,
    cases: &[DerivedTestCase],
    missing_slots: &mut BTreeSet<SlotKey>,
) -> archsig_eval::EvalResult<(Vec<GoalCandidate>, Vec<GoalCandidate>)> {
    let CoverageEnv {
        ctx, snap_id, snap, ..
    } = *env;
    let mut pass = Vec::new();
    let mut fail = Vec::new();
    for tc in cases {
        // 操作系ケース（guard_pass / transition_sequence）の `given_overlay` は実行前状態であり、
        // 事後違反の具体例として混入させると正常状態を誤って fail に分類するため静的状態ケースのみ採用する。
        let is_static_state_case = matches!(
            tc.category.as_str(),
            "boundary_on_point" | "boundary_off_point" | "enum_partition" | "minimal_negative"
        );
        if !is_static_state_case || !tc.evaluator_verified {
            continue;
        }
        if tc.law_decl != inv.qname && !tc.violated_invariants.contains(&inv.qname) {
            continue;
        }
        if tc.subject_id.as_deref() == Some(sid) {
            let gc = test_case_to_goal_candidate(snap_id, tc);
            let recs = evaluate_entity_invariants_for_subject(
                ctx,
                snap_id,
                sid,
                &[inv],
                gc.overlay.as_ref(),
            )?;
            if let Some(rec) = recs.into_iter().find(|r| r.qname == inv.qname) {
                match rec.status {
                    InvariantStatus::Refuted { .. } => fail.push(gc),
                    InvariantStatus::Established { .. } if tc.law_decl == inv.qname => {
                        pass.push(gc);
                    }
                    InvariantStatus::Undetermined {
                        missing_slots: ms, ..
                    } => missing_slots.extend(ms),
                    InvariantStatus::Established { .. } => {}
                }
            }
            continue;
        }
        // 他エンティティ型（例: `Ref<Account>` 参照先の `Account` 上のテストケース）が `inv` を違反させた場合は
        // 対象 subject `sid` に束縛して再評価し、`sid` 上の違反ケースとしてのみ採用する。
        let is_other_entity_case = tc.subject_id.as_deref().is_some_and(|s| {
            snap.subjects
                .get(s)
                .is_some_and(|sub| !type_qname_matches(&sub.type_qname, ent_tq))
        });
        if is_other_entity_case && tc.violated_invariants.contains(&inv.qname) {
            let mut gc = test_case_to_goal_candidate(snap_id, tc);
            gc.subject_id = Some(sid.to_owned());
            let recs = evaluate_entity_invariants_for_subject(
                ctx,
                snap_id,
                sid,
                &[inv],
                gc.overlay.as_ref(),
            )?;
            if let Some(rec) = recs.into_iter().find(|r| r.qname == inv.qname) {
                match rec.status {
                    InvariantStatus::Refuted { .. } => fail.push(gc),
                    InvariantStatus::Undetermined {
                        missing_slots: ms, ..
                    } => missing_slots.extend(ms),
                    InvariantStatus::Established { .. } => {}
                }
            }
        }
    }
    Ok((pass, fail))
}

fn is_ref_like_field(ctx: &CompileCtx<'_>, ent_tq: &str, fld: &str) -> bool {
    ctx.ir
        .object_model
        .entities
        .iter()
        .find(|(k, _)| type_qname_matches(k, ent_tq))
        .and_then(|(_, ent)| ent.fields.iter().find(|f| f.name == fld))
        .is_some_and(|f| {
            matches!(
                f.ty,
                ResolvedType::Ref(_) | ResolvedType::Entity(_) | ResolvedType::Owned { .. }
            )
        })
}

const MAX_GUARD_FLIP_VALUES: usize = 64;

fn finite_scalar_domain_values(
    ctx: &CompileCtx<'_>,
    ent_tq: &str,
    fld: &str,
) -> Option<Vec<IrValue>> {
    let field = ctx
        .ir
        .object_model
        .entities
        .iter()
        .find(|(k, _)| type_qname_matches(k, ent_tq))
        .and_then(|(_, ent)| ent.fields.iter().find(|f| f.name == fld))?;
    match &field.ty {
        ResolvedType::Bool => Some(vec![IrValue::Bool(true), IrValue::Bool(false)]),
        ResolvedType::Unit => Some(vec![IrValue::Unit]),
        ResolvedType::Data(q) => {
            let decl = ctx.ir.object_model.data_types.get(q)?;
            if decl.ctors.is_empty()
                || decl.ctors.len() > MAX_GUARD_FLIP_VALUES
                || !decl.ctors.iter().all(|c| c.args.is_empty())
            {
                return None;
            }
            Some(
                decl.ctors
                    .iter()
                    .map(|c| IrValue::Ctor {
                        path: c.qname.clone(),
                        args: Vec::new(),
                    })
                    .collect(),
            )
        }
        _ => None,
    }
}

/// `when` ガードを持つ単一エンティティ不変条件について、既存の反証候補（`fail_cands`）をベースに
/// `when` 節が直接参照する有限ドメインフィールドを全値へ反転した 2-field 証人状態を Evaluator で検算生成する。
/// これにより、(1) `when` ガードのフィールドが未観測（`--expose` 欠落）なら `fiber_unseparated` として確実に検出し、
/// (2) `find_unmutated_support_fields` の厳密条件 `hit_pass && hit_fail` を一切緩和せずに済む。
fn augment_when_guard_flip_witnesses(
    env: &CoverageEnv<'_>,
    inv: &IrInvariant,
    sid: &str,
    pass_cands: &mut Vec<GoalCandidate>,
    fail_cands: &mut Vec<GoalCandidate>,
    missing_slots: &mut BTreeSet<SlotKey>,
    any_unobserved: &mut bool,
) -> Result<(), archsig_eval::EvalError> {
    if *any_unobserved || fail_cands.is_empty() {
        return Ok(());
    }
    let Some(when_expr) = &inv.when_expr else {
        return Ok(());
    };
    let Some((pname, _)) = inv.entity_params.first() else {
        return Ok(());
    };
    let Some(subj) = env.snap.subjects.get(sid) else {
        return Ok(());
    };
    let when_fields = collect_when_guard_fields(env.ctx, &subj.type_qname, pname, when_expr);
    if when_fields.is_empty() {
        return Ok(());
    }
    let fail_ov_base = fail_cands
        .first()
        .and_then(|c| c.overlay.clone())
        .unwrap_or_else(|| SnapshotOverlay::for_snapshot(env.snap_id));
    for wf in when_fields {
        let Some(domain_vals) = finite_scalar_domain_values(env.ctx, &subj.type_qname, &wf) else {
            continue;
        };
        let mut wf_pass = Vec::new();
        let mut wf_fail = Vec::new();
        for val in domain_vals {
            env.ctx
                .control
                .checkpoint(Checkpoint::FiniteIteration)
                .map_err(|s| {
                    archsig_eval::EvalError::interrupted(s, "coverage guard-flip witness synthesis")
                })?;
            let mut ov = fail_ov_base.clone();
            ov.insert_known((sid.to_owned(), wf.clone()), val.clone());
            let eval_out = evaluate_entity_invariants_for_subject(
                env.ctx,
                env.snap_id,
                sid,
                &[inv],
                Some(&ov),
            )?;
            let Some(rec) = eval_out.into_iter().find(|r| r.qname == inv.qname) else {
                continue;
            };
            let cand = GoalCandidate {
                id: format!("guard_flip:{sid}.{wf}={}", format_ir_value(&val)),
                subject_id: Some(sid.to_owned()),
                overlay: Some(ov),
                locations: Vec::new(),
            };
            match rec.status {
                InvariantStatus::Established { .. } => wf_pass.push(cand),
                InvariantStatus::Refuted { .. } => wf_fail.push(cand),
                InvariantStatus::Undetermined {
                    missing_slots: ms, ..
                } => {
                    missing_slots.extend(ms);
                    *any_unobserved = true;
                }
            }
        }
        // 当該 `wf` の反転で実際に `when` ガードの真偽が切り替わった場合（Established と Refuted の双方が得られた場合）
        // のみ候補へ追加する。選言 `when x.a or x.b` のように単一反転でガード偽に到達しない `wf` を `fail_cands` へ
        // 混入させると `mutated_fail` が偽陽性に汚染されるため、その場合は追加せず fail-closed (`untested_boundary`) を保つ。
        if !wf_pass.is_empty() && !wf_fail.is_empty() {
            for cand in wf_pass {
                if !pass_cands.iter().any(|c| c.id == cand.id) {
                    pass_cands.push(cand);
                }
            }
            for cand in wf_fail {
                if !fail_cands.iter().any(|c| c.id == cand.id) {
                    fail_cands.push(cand);
                }
            }
        }
    }
    Ok(())
}

fn find_unmutated_support_fields(
    ctx: &CompileCtx<'_>,
    snap: &IrSnapshot,
    support_fields: &BTreeSet<(String, String)>,
    pass_cands: &[GoalCandidate],
    fail_cands: &[GoalCandidate],
) -> Vec<String> {
    let mut mutated_pass: Vec<(&str, &str)> = Vec::new();
    for c in pass_cands {
        if let Some(ov) = &c.overlay {
            for (sid, fld) in ov.override_keys() {
                if let Some(subj) = snap.subjects.get(sid) {
                    mutated_pass.push((subj.type_qname.as_str(), fld.as_str()));
                }
            }
        }
    }
    let mut mutated_fail: Vec<(&str, &str)> = Vec::new();
    for c in fail_cands {
        if let Some(ov) = &c.overlay {
            for (sid, fld) in ov.override_keys() {
                if let Some(subj) = snap.subjects.get(sid) {
                    mutated_fail.push((subj.type_qname.as_str(), fld.as_str()));
                }
            }
        }
    }
    let mut missing = Vec::new();
    for (sup_tq, sup_fld) in support_fields {
        if is_ref_like_field(ctx, sup_tq, sup_fld) {
            continue;
        }
        let hit_pass = mutated_pass
            .iter()
            .any(|(tq, f)| type_qname_matches(tq, sup_tq) && *f == sup_fld.as_str());
        let hit_fail = mutated_fail
            .iter()
            .any(|(tq, f)| type_qname_matches(tq, sup_tq) && *f == sup_fld.as_str());
        if !(hit_pass && hit_fail) {
            let label = format!("{sup_tq}.{sup_fld}");
            if !missing.contains(&label) {
                missing.push(label);
            }
        }
    }
    missing
}

fn is_hard_eval_error(e: &archsig_eval::EvalError) -> bool {
    matches!(
        e,
        archsig_eval::EvalError::Interrupted { .. }
            | archsig_eval::EvalError::Undetermined {
                limit_info: Some(_),
                ..
            }
    )
}

fn is_hard_goal_stop(stop: &GoalEvalStop) -> bool {
    match stop {
        GoalEvalStop::Fatal(_) => true,
        GoalEvalStop::Undetermined { limit_info, .. } => limit_info.is_some(),
        GoalEvalStop::Eval(e) => is_hard_eval_error(e),
    }
}

fn collect_referenced_subjects(
    val: &archsig_ir::model::IrValue,
    snap_id: &str,
    out: &mut BTreeSet<String>,
) {
    match val {
        archsig_ir::model::IrValue::SelfSubjectRef(s) => {
            out.insert(s.clone());
        }
        archsig_ir::model::IrValue::SubjectRef { snapshot, subject } if snapshot == snap_id => {
            out.insert(subject.clone());
        }
        archsig_ir::model::IrValue::Some(inner) => collect_referenced_subjects(inner, snap_id, out),
        archsig_ir::model::IrValue::Tuple(vs)
        | archsig_ir::model::IrValue::List(vs)
        | archsig_ir::model::IrValue::Set(vs)
        | archsig_ir::model::IrValue::Ctor { args: vs, .. } => {
            for v in vs {
                collect_referenced_subjects(v, snap_id, out);
            }
        }
        archsig_ir::model::IrValue::Map(entries) => {
            for (k, v) in entries {
                collect_referenced_subjects(k, snap_id, out);
                collect_referenced_subjects(v, snap_id, out);
            }
        }
        _ => {}
    }
}

fn expr_has_type_quantifier(
    views: &BTreeMap<String, archsig_ir::IrView>,
    expr: &archsig_ir::TypedExpr,
    depth: usize,
) -> bool {
    if depth > 8 {
        return false;
    }
    let mut found = false;
    let mut nested_views: Vec<String> = Vec::new();
    archsig_ir::visit_typed_expr(expr, &mut |node| match &node.kind {
        archsig_ir::TypedExprKind::Quant {
            domain: archsig_ir::TypedQuantDomain::Type(_),
            ..
        } => {
            found = true;
        }
        archsig_ir::TypedExprKind::ViewCall { view_qname, .. } => {
            nested_views.push(view_qname.clone());
        }
        _ => {}
    });
    if found {
        return true;
    }
    for vq in nested_views {
        if let Some(v) = views.get(&vq)
            && expr_has_type_quantifier(views, &v.body, depth + 1)
        {
            return true;
        }
    }
    false
}

fn expose_has_type_quantifier(
    views: &BTreeMap<String, archsig_ir::IrView>,
    expose: &archsig_ir::model::IrExpose,
) -> bool {
    if expose
        .when_expr
        .as_ref()
        .is_some_and(|e| expr_has_type_quantifier(views, e, 0))
    {
        return true;
    }
    for cl in &expose.clauses {
        match cl {
            archsig_ir::IrExposeClause::Reads(exprs) => {
                if exprs.iter().any(|e| expr_has_type_quantifier(views, e, 0)) {
                    return true;
                }
            }
            archsig_ir::IrExposeClause::OptionalReads { expr, .. }
            | archsig_ir::IrExposeClause::ObserveCost { expr, .. } => {
                if expr_has_type_quantifier(views, expr, 0) {
                    return true;
                }
            }
        }
    }
    for vq in &expose.referenced_views {
        if let Some(v) = views.get(vq)
            && expr_has_type_quantifier(views, &v.body, 1)
        {
            return true;
        }
    }
    false
}

fn filter_conditions_for_candidates<'a>(
    snap_id: &str,
    snap: &IrSnapshot,
    views: &BTreeMap<String, archsig_ir::IrView>,
    conds: &'a [GoalCondition<'a>],
    cands_a: &[GoalCandidate],
    cands_b: &[GoalCandidate],
) -> Vec<&'a GoalCondition<'a>> {
    let mut target_sids: BTreeSet<&str> = BTreeSet::new();
    for c in cands_a.iter().chain(cands_b.iter()) {
        if let Some(sid) = c.subject_id.as_deref() {
            target_sids.insert(sid);
        }
        if let Some(ov) = &c.overlay {
            for (sid, _) in ov.override_keys() {
                target_sids.insert(sid.as_str());
            }
        }
    }
    if target_sids.is_empty() {
        return conds.iter().collect();
    }
    let target_types: BTreeSet<&str> = target_sids
        .iter()
        .filter_map(|sid| snap.subjects.get(*sid).map(|s| s.type_qname.as_str()))
        .collect();

    // `target_sids` へ `Ref` または `owned by`（`children`）経由で到達可能な主体集合を構築し、
    // 別エンティティ上の越境 `expose`/`view`（例: `OrderAccBal(o: Order)`・`owned<Mod>(s)`）や
    // 型量化子（`forall`/`exists` over `Type`）経由の越境観測を保持する。
    let mut subject_refs: BTreeMap<&str, BTreeSet<String>> = BTreeMap::new();
    for (sid, subj) in &snap.subjects {
        let mut refs = BTreeSet::new();
        for fstate in subj.fields.values() {
            if let archsig_ir::model::FieldState::Known { value, .. } = fstate {
                collect_referenced_subjects(value, snap_id, &mut refs);
            }
        }
        refs.extend(subj.children.iter().cloned());
        if !refs.is_empty() {
            subject_refs.insert(sid.as_str(), refs);
        }
    }
    let mut ref_reaching: BTreeSet<&str> = target_sids.clone();
    loop {
        let mut changed = false;
        for (&sid, refs) in &subject_refs {
            if !ref_reaching.contains(sid) && refs.iter().any(|r| ref_reaching.contains(r.as_str()))
            {
                ref_reaching.insert(sid);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    conds
        .iter()
        .filter(|c| match &c.kind {
            GoalConditionKind::Slot { subject_id, .. } => target_sids.contains(subject_id.as_str()),
            GoalConditionKind::Expose {
                expose,
                fixed_subject,
            } => fixed_subject.as_deref().is_none_or(|s| {
                target_sids.contains(s)
                    || ((ref_reaching.contains(s) || expose_has_type_quantifier(views, expose))
                        && expose
                            .reads_fields
                            .iter()
                            .chain(expose.when_fields.iter())
                            .any(|(tq, _)| {
                                target_types.iter().any(|tt| type_qname_matches(tq, tt))
                            }))
            }),
            GoalConditionKind::View {
                view,
                fixed_subject,
            } => fixed_subject.as_deref().is_none_or(|s| {
                target_sids.contains(s)
                    || ((ref_reaching.contains(s)
                        || expr_has_type_quantifier(views, &view.body, 0))
                        && view.support_fields.iter().any(|(tq, _)| {
                            target_types.iter().any(|tt| type_qname_matches(tq, tt))
                        }))
            }),
        })
        .collect()
}

fn eval_tuple_key(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    snap: &IrSnapshot,
    cand: &GoalCandidate,
    conds: &[&GoalCondition<'_>],
    missing_slots: &mut BTreeSet<SlotKey>,
) -> archsig_eval::EvalResult<Option<String>> {
    if conds.is_empty() {
        return Ok(Some("<no_observations>".to_owned()));
    }
    let mut parts = Vec::with_capacity(conds.len());
    for cond in conds {
        let (opt_v, _) =
            eval_condition_on_candidate(ctx, snap_id, snap, cand, cond, missing_slots)?;
        let Some(iv) = opt_v else {
            return Ok(None);
        };
        parts.push(format_ir_value(&iv));
    }
    Ok(Some(format!("({})", parts.join(", "))))
}

enum FiberCheckOutcome {
    Separated,
    Unseparated(String, String, String),
    Unobserved,
}

fn find_unseparated_pair(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    snap: &IrSnapshot,
    group_a: &[GoalCandidate],
    group_b: &[GoalCandidate],
    active: &[&GoalCondition<'_>],
    missing_slots: &mut BTreeSet<SlotKey>,
) -> archsig_eval::EvalResult<FiberCheckOutcome> {
    let mut local_missing = BTreeSet::new();
    let mut any_unknown = false;
    let mut a_keys: Vec<(String, String)> = Vec::new();
    for ca in group_a {
        match eval_tuple_key(ctx, snap_id, snap, ca, active, &mut local_missing)? {
            Some(k) => a_keys.push((ca.id.clone(), k)),
            None => any_unknown = true,
        }
    }
    for cb in group_b {
        match eval_tuple_key(ctx, snap_id, snap, cb, active, &mut local_missing)? {
            Some(kb) => {
                if let Some((aid, _)) = a_keys.iter().find(|(_, ka)| ka == &kb) {
                    missing_slots.extend(local_missing);
                    return Ok(FiberCheckOutcome::Unseparated(
                        aid.clone(),
                        cb.id.clone(),
                        kb,
                    ));
                }
            }
            None => any_unknown = true,
        }
    }
    if any_unknown || !local_missing.is_empty() {
        missing_slots.extend(local_missing);
        return Ok(FiberCheckOutcome::Unobserved);
    }
    Ok(FiberCheckOutcome::Separated)
}

fn find_min_cost_separating_addition(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    snap: &IrSnapshot,
    group_a: &[GoalCandidate],
    group_b: &[GoalCandidate],
    active: &[&GoalCondition<'_>],
    pool: &[&GoalCondition<'_>],
) -> archsig_eval::EvalResult<Option<(String, IrRat)>> {
    let active_names: BTreeSet<&str> = active.iter().map(|c| c.name.as_str()).collect();
    let mut sorted_pool: Vec<&GoalCondition<'_>> = pool
        .iter()
        .copied()
        .filter(|c| !active_names.contains(c.name.as_str()))
        .collect();
    sorted_pool.sort_by(|a, b| a.cost.cmp(&b.cost).then_with(|| a.name.cmp(&b.name)));

    for extra in &sorted_pool {
        ctx.control
            .checkpoint(Checkpoint::FiniteIteration)
            .map_err(|s| {
                archsig_eval::EvalError::interrupted(s, "coverage recommendation search")
            })?;
        let mut combined: Vec<&GoalCondition<'_>> = active.to_vec();
        combined.push(extra);
        let mut tmp_missing = BTreeSet::new();
        let outcome = match find_unseparated_pair(
            ctx,
            snap_id,
            snap,
            group_a,
            group_b,
            &combined,
            &mut tmp_missing,
        ) {
            Ok(v) => v,
            Err(e) if !is_hard_eval_error(&e) => continue,
            Err(e) => return Err(e),
        };
        if tmp_missing.is_empty() && matches!(outcome, FiberCheckOutcome::Separated) {
            return Ok(Some((extra.name.clone(), extra.cost.clone())));
        }
    }

    // 1 フィールドで分離不能な 2 変数結合不変条件等に対し、最小コストの 2 フィールド組を探索する。
    let pair_limit = ctx.ir.limits.max_enum_points.min(256);
    let mut pairs: Vec<(usize, usize, IrRat)> = Vec::new();
    for i in 0..sorted_pool.len() {
        for j in (i + 1)..sorted_pool.len() {
            if pairs.len() >= pair_limit {
                break;
            }
            let sum_cost =
                crate::plan_obs::goal::add_ir_rat(&sorted_pool[i].cost, &sorted_pool[j].cost);
            pairs.push((i, j, sum_cost));
        }
        if pairs.len() >= pair_limit {
            break;
        }
    }
    pairs.sort_by(|a, b| {
        a.2.cmp(&b.2)
            .then_with(|| sorted_pool[a.0].name.cmp(&sorted_pool[b.0].name))
            .then_with(|| sorted_pool[a.1].name.cmp(&sorted_pool[b.1].name))
    });
    for (i, j, sum_cost) in pairs {
        ctx.control
            .checkpoint(Checkpoint::FiniteIteration)
            .map_err(|s| {
                archsig_eval::EvalError::interrupted(s, "coverage pair recommendation search")
            })?;
        let mut combined: Vec<&GoalCondition<'_>> = active.to_vec();
        combined.push(sorted_pool[i]);
        combined.push(sorted_pool[j]);
        let mut tmp_missing = BTreeSet::new();
        let outcome = match find_unseparated_pair(
            ctx,
            snap_id,
            snap,
            group_a,
            group_b,
            &combined,
            &mut tmp_missing,
        ) {
            Ok(v) => v,
            Err(e) if !is_hard_eval_error(&e) => continue,
            Err(e) => return Err(e),
        };
        if tmp_missing.is_empty() && matches!(outcome, FiberCheckOutcome::Separated) {
            return Ok(Some((
                format!("{}, {}", sorted_pool[i].name, sorted_pool[j].name),
                sum_cost,
            )));
        }
    }
    Ok(None)
}
