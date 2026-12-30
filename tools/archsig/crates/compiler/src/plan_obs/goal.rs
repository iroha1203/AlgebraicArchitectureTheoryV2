//! Group B1・B4: `--goal detect|decide|repair|identify` 目標別ファイバー比較・最小費用条件選択・共通最小編集復号。

use crate::plan_obs::interp_lower::resolve_entity_type_name;
use crate::plan_obs::{PlanObsGoal, PlanObsRequest};
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, EvalErrorHandleArgs, FieldObserveCosts,
    UndeterminedOutcomeArgs, collect_field_observe_costs, finalize_compute_outcome,
    finalize_undetermined_outcome, handle_eval_error, slot_keys_to_missing_slots,
};
use crate::solve::finite_repair::{
    FiniteRepairOptions, FiniteRepairSolution, FiniteRepairStatus, solve_finite_repair_with_options,
};
use archsig_common::control::Checkpoint;
use archsig_eval::expr::{EvalCtx, eval_expr};
use archsig_eval::value_ops::EvalTrace;
use archsig_eval::{
    EvalError, EvalVal, InvariantStatus, SlotKey, VerifyEvalOptions, evaluate_invariants,
    format_ir_value, normalize_value_for_type, resolve_target_snapshot, values_equal,
};
use archsig_ir::model::{FieldState, IrChange, IrExpose, IrRat, IrSnapshot, IrValue, IrView};
use archsig_ir::overlay::{SnapshotOverlay, encode_ir_value};
use archsig_ir::provenance::provenance_to_location;
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, Finding, FindingCode, FindingKind, HumanGate,
    IrError, IrExposeClause, IrInvariant, IrResult, NextAction, ProofScopeKind, ResourceLimitInfo,
    ResponseEnvelope, Severity, SourceLocation, UndeterminedCode, UnifiedIr, Verdict, WireJson,
    resolve_named_decl,
};
use archsig_lang::check::schema::ResolvedType;
use num_bigint::BigInt;
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet};

/// 目標判定の 1 候補（`--check-fibers` では主体、`--interpretation` では解釈分岐）。
#[derive(Clone, Debug)]
pub(crate) struct GoalCandidate {
    pub id: String,
    /// `--check-fibers` 時は対象主体 ID、`--interpretation` 時は `None`（スナップショット全体オーバーレイ）。
    pub subject_id: Option<String>,
    pub overlay: Option<SnapshotOverlay>,
    pub locations: Vec<SourceLocation>,
}

/// 単一の観測条件（`expose` / `view` / 特定スロット `subject.field`）。
#[derive(Clone, Debug)]
pub(crate) enum GoalConditionKind<'a> {
    Expose {
        expose: &'a IrExpose,
        /// `None` のときは各候補の `subject_id` に適用、`Some(sid)` のときは固定主体に適用。
        fixed_subject: Option<String>,
    },
    View {
        view: &'a IrView,
        fixed_subject: Option<String>,
    },
    Slot {
        subject_id: String,
        field_name: String,
    },
}

#[derive(Clone, Debug)]
pub(crate) struct GoalCondition<'a> {
    pub name: String,
    pub cost: IrRat,
    pub kind: GoalConditionKind<'a>,
}

/// 候補ごとの目標評価結果（通常 Evaluator / 有限修復結果）。
#[derive(Clone, Debug)]
pub(crate) struct CandidateGoalState {
    pub all_pass: bool,
    pub target_verdicts: Vec<(String, bool)>,
    /// 修復キー（`--check-fibers` では `(field -> val)`、`--interpretation` では `(subj, field -> val)`）から具体解への写像。
    pub valid_repairs: BTreeMap<Vec<(String, String)>, FiniteRepairSolution>,
}

/// ファイバー割れ反例対。
#[derive(Clone, Debug)]
pub(crate) struct GoalCounterexamplePair {
    pub first_id: String,
    pub second_id: String,
    pub observation_display: String,
    pub reason: String,
    pub locations: Vec<SourceLocation>,
}

/// 単一または結合観測条件の比較評価結果。
#[derive(Clone, Debug)]
pub(crate) struct ConditionEvalReport {
    pub condition: String,
    pub is_combined: bool,
    pub observation_cost: IrRat,
    pub fiber_count: usize,
    pub split_fiber_count: usize,
    pub goal_satisfied: bool,
    pub counterexample_pairs: Vec<GoalCounterexamplePair>,
    /// 候補添字 -> 観測値の正規文字列（適応決定木構築で再利用）。
    pub candidate_responses: Vec<String>,
}

/// `IrRat` を正規文字列へ整形する（分母 1 は整数表記）。
pub(crate) fn format_ir_rat(r: &IrRat) -> String {
    if *r.den() == BigInt::from(1) {
        r.num().to_string()
    } else {
        format!("{}/{}", r.num(), r.den())
    }
}

impl ConditionEvalReport {
    pub(crate) fn to_json(&self) -> WireJson {
        WireJson::obj([
            ("condition", WireJson::Str(self.condition.clone())),
            ("is_combined", WireJson::Bool(self.is_combined)),
            (
                "observation_cost",
                WireJson::Str(format_ir_rat(&self.observation_cost)),
            ),
            ("fiber_count", WireJson::Nat(self.fiber_count as u64)),
            (
                "split_fiber_count",
                WireJson::Nat(self.split_fiber_count as u64),
            ),
            ("goal_satisfied", WireJson::Bool(self.goal_satisfied)),
            (
                "counterexample_pair_count",
                WireJson::Nat(self.counterexample_pairs.len() as u64),
            ),
            (
                "counterexample_pairs",
                WireJson::Arr(
                    self.counterexample_pairs
                        .iter()
                        .map(|p| {
                            WireJson::obj([
                                ("first", WireJson::Str(p.first_id.clone())),
                                ("second", WireJson::Str(p.second_id.clone())),
                                ("observation", WireJson::Str(p.observation_display.clone())),
                                ("reason", WireJson::Str(p.reason.clone())),
                            ])
                        })
                        .collect(),
                ),
            ),
        ])
    }
}

/// 復号＋独立再評価済みの共通最小修復案（B4）。
#[derive(Clone, Debug)]
pub(crate) struct CommonRepairDecoded {
    pub assignments: BTreeMap<(String, String), IrValue>,
    pub changed_scope: BTreeSet<(String, String)>,
    pub total_cost: IrRat,
    pub reevaluation_verified: bool,
}

impl CommonRepairDecoded {
    pub(crate) fn to_candidate_entry(
        &self,
        index: usize,
        snap_id: &str,
        remaining_ids: &[String],
    ) -> CandidateEntry {
        let assigns_json: Vec<WireJson> = self
            .assignments
            .iter()
            .map(|((subj, field), val)| {
                WireJson::obj([
                    ("subject", WireJson::Str(subj.clone())),
                    ("field", WireJson::Str(field.clone())),
                    ("value", encode_ir_value(val)),
                    ("display", WireJson::Str(format_ir_value(val))),
                ])
            })
            .collect();
        let cost_str = format_ir_rat(&self.total_cost);
        let label = if self.assignments.is_empty() {
            format!("no-op edit (cost {cost_str})")
        } else {
            let parts: Vec<String> = self
                .assignments
                .iter()
                .map(|((s, f), v)| format!("{s}.{f}={}", format_ir_value(v)))
                .collect();
            format!("{} (cost {cost_str})", parts.join(", "))
        };
        CandidateEntry {
            index,
            kind: "common_minimal_repair".to_owned(),
            label,
            cost: Some(cost_str.clone()),
            payload: WireJson::obj([
                ("snapshot", WireJson::Str(snap_id.to_owned())),
                ("assignments", WireJson::Arr(assigns_json)),
                (
                    "changed_scope",
                    WireJson::Arr(
                        self.changed_scope
                            .iter()
                            .map(|(s, f)| WireJson::Str(format!("{s}.{f}")))
                            .collect(),
                    ),
                ),
                ("total_cost", WireJson::Str(cost_str)),
                (
                    "remaining_branches",
                    WireJson::Arr(remaining_ids.iter().cloned().map(WireJson::Str).collect()),
                ),
                (
                    "reevaluation_verified",
                    WireJson::Bool(self.reevaluation_verified),
                ),
            ]),
        }
    }
}

/// 目標評価中に発生しうる中断・判断不能理由。
pub(crate) enum GoalEvalStop {
    Eval(EvalError),
    Undetermined {
        code: UndeterminedCode,
        detail: String,
        missing_slots: BTreeSet<SlotKey>,
        limit_info: Option<ResourceLimitInfo>,
    },
    Fatal(IrError),
}

/// `IrRat` 同士の厳密加算。
pub(crate) fn add_ir_rat(a: &IrRat, b: &IrRat) -> IrRat {
    let num = a.num() * b.den() + b.num() * a.den();
    let den = a.den() * b.den();
    IrRat::try_new(num, den).unwrap_or_else(|| IrRat::from_i64(0))
}

/// `IrView` の観測費用を算出する（明示 `observe_cost` > `support_fields` の `observe` 費用合算 > 既定 1）。
pub(crate) fn view_observe_cost(v: &IrView, field_costs: &FieldObserveCosts) -> IrRat {
    if let Some(c) = &v.observe_cost {
        return c.clone();
    }
    let mut sum = IrRat::from_i64(0);
    let mut any = false;
    for (tq, f) in &v.support_fields {
        if let Some(c) = field_costs.lookup(tq, f) {
            sum = add_ir_rat(&sum, c);
            any = true;
        }
    }
    if any { sum } else { IrRat::from_i64(1) }
}

/// `IrExpose` の観測費用を算出する（明示 `ObserveCost` 句合算 > `reads_fields` の `observe` 費用合算 > 読取フィールド数）。
pub(crate) fn expose_observe_cost(ex: &IrExpose, field_costs: &FieldObserveCosts) -> IrRat {
    let mut explicit_sum = IrRat::from_i64(0);
    let mut has_explicit = false;
    for cl in &ex.clauses {
        if let IrExposeClause::ObserveCost { cost, .. } = cl {
            explicit_sum = add_ir_rat(&explicit_sum, cost);
            has_explicit = true;
        }
    }
    if has_explicit {
        return explicit_sum;
    }
    let mut field_sum = IrRat::from_i64(0);
    let mut has_field = false;
    for (tq, f) in &ex.reads_fields {
        if let Some(c) = field_costs.lookup(tq, f) {
            field_sum = add_ir_rat(&field_sum, c);
            has_field = true;
        }
    }
    if has_field {
        return field_sum;
    }
    IrRat::from_i64(ex.reads_fields.len().max(1) as i64)
}

/// スロット `(subj_type, field)` の観測費用を算出する（既定 1）。
pub(crate) fn slot_observe_cost(
    type_qname: &str,
    field: &str,
    field_costs: &FieldObserveCosts,
) -> IrRat {
    field_costs
        .lookup(type_qname, field)
        .cloned()
        .unwrap_or_else(|| IrRat::from_i64(1))
}

/// 候補上で 1 つの観測条件を通常 Evaluator で評価する。
pub(crate) fn eval_condition_on_candidate(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    snap: &IrSnapshot,
    cand: &GoalCandidate,
    cond: &GoalCondition<'_>,
    missing_slot_keys: &mut BTreeSet<SlotKey>,
) -> Result<(Option<IrValue>, Vec<SourceLocation>), EvalError> {
    let ev_ctx = EvalCtx {
        ir: ctx.ir,
        snapshot_id: snap_id,
        overlay: cand.overlay.as_ref(),
        post_overlay: None,
        control: Some(ctx.control),
        excluded_subjects: None,
    };
    let mut trace = EvalTrace::default();
    match &cond.kind {
        GoalConditionKind::Slot {
            subject_id,
            field_name,
        } => {
            if let Some(ov) = &cand.overlay
                && let Some(entry) = ov.get_override(subject_id, field_name)
            {
                return match entry.as_known() {
                    Some(v) => Ok((Some(v.clone()), cand.locations.clone())),
                    None => {
                        missing_slot_keys.insert(SlotKey::new(snap_id, subject_id, field_name));
                        Ok((None, cand.locations.clone()))
                    }
                };
            }
            let Some(subj) = snap.subjects.get(subject_id) else {
                return Err(EvalError::invalid(format!(
                    "subject `{subject_id}` not found in snapshot `{snap_id}`"
                )));
            };
            let locs: Vec<SourceLocation> = provenance_to_location(&subj.provenance)
                .into_iter()
                .collect();
            match subj.fields.get(field_name) {
                Some(FieldState::Known { value, .. }) => Ok((Some(value.clone()), locs)),
                Some(FieldState::Missing { .. }) | None => {
                    missing_slot_keys.insert(SlotKey::new(snap_id, subject_id, field_name));
                    Ok((None, locs))
                }
            }
        }
        GoalConditionKind::View {
            view,
            fixed_subject,
        } => {
            let sid = fixed_subject
                .as_deref()
                .or(cand.subject_id.as_deref())
                .ok_or_else(|| {
                    EvalError::invalid(format!(
                        "view `{}` has no bound subject for evaluation",
                        view.qname
                    ))
                })?;
            if view.params.len() != 1 {
                return Err(EvalError::invalid(format!(
                    "view `{}` must take 1 entity parameter (got {})",
                    view.qname,
                    view.params.len()
                )));
            }
            let (pname, _) = &view.params[0];
            let env = BTreeMap::from([(
                pname.clone(),
                EvalVal::Known(IrValue::SubjectRef {
                    snapshot: snap_id.to_owned(),
                    subject: sid.to_owned(),
                }),
            )]);
            match eval_expr(&ev_ctx, &view.body, &env, &mut trace, 0)? {
                EvalVal::Unknown { missing_slots } => {
                    missing_slot_keys.extend(missing_slots);
                    Ok((None, trace.to_locations()))
                }
                other => match other.into_ir_value() {
                    Some(iv) => Ok((Some(iv), trace.to_locations())),
                    None => Err(EvalError::invalid(format!(
                        "view `{}` did not evaluate to a concrete value",
                        view.qname
                    ))),
                },
            }
        }
        GoalConditionKind::Expose {
            expose,
            fixed_subject,
        } => {
            if expose.when_expr.is_some() {
                return Err(EvalError::invalid(format!(
                    "guarded expose `{}` cannot be evaluated unconditionally",
                    expose.qname
                )));
            }
            let sid = fixed_subject
                .as_deref()
                .or(cand.subject_id.as_deref())
                .ok_or_else(|| {
                    EvalError::invalid(format!(
                        "expose `{}` has no bound subject for evaluation",
                        expose.qname
                    ))
                })?;
            if expose.params.len() != 1 {
                return Err(EvalError::invalid(format!(
                    "expose `{}` must take 1 entity parameter (got {})",
                    expose.qname,
                    expose.params.len()
                )));
            }
            let (pname, _) = &expose.params[0];
            let env = BTreeMap::from([(
                pname.clone(),
                EvalVal::Known(IrValue::SubjectRef {
                    snapshot: snap_id.to_owned(),
                    subject: sid.to_owned(),
                }),
            )]);
            let mut vals = Vec::new();
            let mut all_known = true;
            for cl in &expose.clauses {
                if let IrExposeClause::Reads(exprs) = cl {
                    for e in exprs {
                        match eval_expr(&ev_ctx, e, &env, &mut trace, 0)? {
                            EvalVal::Unknown { missing_slots } => {
                                missing_slot_keys.extend(missing_slots);
                                all_known = false;
                            }
                            other => match other.into_ir_value() {
                                Some(iv) => vals.push(iv),
                                None => {
                                    return Err(EvalError::invalid(format!(
                                        "expose `{}` expression did not evaluate to a concrete value",
                                        expose.qname
                                    )));
                                }
                            },
                        }
                    }
                }
            }
            if !all_known {
                return Ok((None, trace.to_locations()));
            }
            let out = if vals.len() == 1 {
                vals.into_iter().next().unwrap()
            } else {
                IrValue::Tuple(vals)
            };
            Ok((Some(out), trace.to_locations()))
        }
    }
}

/// 修復解の比較キーを作成する。
/// `relative_to_subject == true`（`--check-fibers`）では主体名を除いた `(field, formatted_val)` で比較する。
pub(crate) fn repair_solution_key(
    sol: &FiniteRepairSolution,
    relative_to_subject: bool,
) -> Vec<(String, String)> {
    let mut key: Vec<(String, String)> = sol
        .assignments
        .iter()
        .map(|((subj, fld), val)| {
            let k = if relative_to_subject {
                fld.clone()
            } else {
                format!("{subj}.{fld}")
            };
            (k, format_ir_value(val))
        })
        .collect();
    key.sort();
    key
}

pub(crate) struct GoalStateBuildSpec<'a> {
    pub snap_id: &'a str,
    pub candidates: &'a [GoalCandidate],
    pub target_invs: &'a [&'a IrInvariant],
    pub goal: PlanObsGoal,
    pub change_decl: Option<&'a IrChange>,
    pub relative_repair_keys: bool,
    pub law_module: Option<&'a str>,
}

/// 全候補に対する目標状態（不変条件真偽ベクトル・有効修復集合）を通常 Evaluator 経由で計算する。
pub(crate) fn build_candidate_goal_states(
    ctx: &CompileCtx<'_>,
    spec: &GoalStateBuildSpec<'_>,
) -> Result<(Vec<CandidateGoalState>, BTreeSet<SlotKey>), GoalEvalStop> {
    let GoalStateBuildSpec {
        snap_id,
        candidates,
        target_invs,
        goal,
        change_decl,
        relative_repair_keys,
        law_module,
    } = *spec;
    let mut missing_slots = BTreeSet::new();
    let target_qnames: Vec<String> = target_invs.iter().map(|i| i.qname.clone()).collect();
    let mut out = Vec::with_capacity(candidates.len());

    for cand in candidates {
        if let Err(sig) = ctx.control.checkpoint(Checkpoint::FiniteIteration) {
            return Err(GoalEvalStop::Eval(EvalError::interrupted(
                sig,
                "plan-obs goal evaluation cancelled",
            )));
        }
        let mut target_verdicts = Vec::with_capacity(target_invs.len());
        let mut all_pass = true;

        if matches!(goal, PlanObsGoal::Detect | PlanObsGoal::Decide) {
            for inv in target_invs {
                let (holds, inv_missing) = eval_invariant_for_candidate(ctx, snap_id, cand, inv)?;
                missing_slots.extend(inv_missing);
                if let Some(b) = holds {
                    all_pass &= b;
                    target_verdicts.push((inv.qname.clone(), b));
                }
            }
        }

        let mut valid_repairs = BTreeMap::new();
        if goal == PlanObsGoal::Repair {
            let Some(ch) = change_decl else {
                return Err(GoalEvalStop::Fatal(IrError::usage(
                    "missing_change",
                    "`--goal repair` requires `--change <ChangeQName>`",
                )));
            };
            let mut bindings = BTreeMap::new();
            if let Some(sid) = &cand.subject_id {
                let ch_entity_params: Vec<(&str, &str)> = ch
                    .params
                    .iter()
                    .filter_map(|(pn, pty)| pty.target_qname().map(|tq| (pn.as_str(), tq)))
                    .collect();
                if ch_entity_params.len() != 1 {
                    return Err(GoalEvalStop::Fatal(IrError::usage(
                        "invalid_change_arity",
                        format!(
                            "`--check-fibers --goal repair` change `{}` must take exactly 1 entity parameter (got {})",
                            ch.qname,
                            ch_entity_params.len()
                        ),
                    )));
                }
                bindings.insert(
                    ch_entity_params[0].0.to_owned(),
                    (snap_id.to_owned(), sid.clone()),
                );
                let subj_tq = ctx
                    .ir
                    .object_model
                    .snapshots
                    .get(snap_id)
                    .and_then(|s| s.subjects.get(sid))
                    .map(|s| s.type_qname.as_str());
                if target_invs.is_empty() {
                    for inv in ctx.ir.constraint_system.invariants.values() {
                        if inv.role == archsig_ir::InvariantRole::Required
                            && law_module.is_none_or(|lm| inv.module == lm)
                            && inv.entity_params.len() == 1
                            && inv.scalar_params.is_empty()
                            && subj_tq.is_some_and(|stq| {
                                resolve_entity_type_name(&inv.entity_params[0].1)
                                    .is_some_and(|etq| type_qname_matches(stq, etq))
                            })
                        {
                            bindings
                                .entry(inv.entity_params[0].0.clone())
                                .or_insert_with(|| (snap_id.to_owned(), sid.clone()));
                        }
                    }
                } else {
                    for inv in target_invs {
                        if inv.entity_params.len() == 1 {
                            bindings
                                .entry(inv.entity_params[0].0.clone())
                                .or_insert_with(|| (snap_id.to_owned(), sid.clone()));
                        }
                    }
                }
            }
            let rep_status = match solve_finite_repair_with_options(
                ctx.ir,
                &ch.qname,
                Some(snap_id),
                &target_qnames,
                &bindings,
                FiniteRepairOptions {
                    max_candidates: None,
                    base_overlay: cand.overlay.as_ref(),
                    law_module,
                    require_complete: true,
                },
                Some(ctx.control),
            ) {
                Ok(rep_out) => rep_out.status,
                Err(EvalError::Undetermined {
                    code: UndeterminedCode::FiniteEnumerationOutOfScope,
                    detail,
                    ..
                }) => FiniteRepairStatus::Undetermined {
                    code: UndeterminedCode::FiniteEnumerationOutOfScope,
                    limit_info: None,
                    detail,
                    missing_slots: BTreeSet::new(),
                },
                Err(e) => return Err(GoalEvalStop::Eval(e)),
            };
            match rep_status {
                FiniteRepairStatus::Established { solutions, .. } => {
                    for sol in solutions {
                        let key = repair_solution_key(&sol, relative_repair_keys);
                        valid_repairs.entry(key).or_insert(sol);
                    }
                }
                FiniteRepairStatus::Refuted { .. } => {}
                FiniteRepairStatus::Undetermined {
                    code: UndeterminedCode::FiniteEnumerationOutOfScope,
                    ..
                } => {
                    let synth_ir = cand.overlay.as_ref().map(|ov| {
                        crate::plan_obs::hankel_handle::apply_overlay_to_ir(ctx.ir, snap_id, ov)
                    });
                    let mut sub_ctx = *ctx;
                    if let Some(ref sir) = synth_ir {
                        sub_ctx.ir = sir;
                    }
                    sub_ctx.state_dir = None;
                    sub_ctx.no_cache = true;
                    let sub_req = crate::solve::SolveRequest {
                        change: ch.qname.clone(),
                        from_handle: None,
                        on_handle: None,
                        allow_scope: None,
                        freeze_slots: Vec::new(),
                        snapshot: Some(snap_id.to_owned()),
                        law_module: law_module.map(str::to_owned),
                        targets: target_qnames.clone(),
                        bindings: bindings.clone(),
                        each_violating: false,
                        mode: crate::solve::SolveMode::default(),
                    };
                    let (env, ev) = crate::solve::compile_and_run_solve(&sub_ctx, &sub_req)
                        .map_err(|e| GoalEvalStop::Undetermined {
                            code: UndeterminedCode::FiniteEnumerationOutOfScope,
                            detail: e.message,
                            missing_slots: BTreeSet::new(),
                            limit_info: None,
                        })?;
                    match env.verdict {
                        archsig_ir::Verdict::Established => {
                            let is_halfspace = env.proof_scope.as_ref().is_some_and(|ps| {
                                ps.backends_used
                                    .contains(&archsig_ir::BackendKind::RationalHalfspace)
                            });
                            let has_free_basis = env.candidates.len() > 1
                                || env.next_actions.iter().any(|a| {
                                    matches!(
                                        a,
                                        archsig_ir::NextAction::AskHuman {
                                            gate: archsig_ir::HumanGate::ChooseAmongSolutions,
                                            ..
                                        }
                                    )
                                })
                                || ev.certificates.values().any(|cert| {
                                    if let WireJson::Obj(cm) = cert {
                                        if matches!(cm.get("has_freedom"), Some(WireJson::Bool(true))) {
                                            return true;
                                        }
                                        if matches!(cm.get("kernel_dim"), Some(WireJson::Nat(d)) if *d > 0) {
                                            return true;
                                        }
                                        for key in ["kernel_basis", "nullspace_basis", "free_vars"] {
                                            if let Some(WireJson::Arr(arr)) = cm.get(key)
                                                && !arr.is_empty()
                                            {
                                                return true;
                                            }
                                        }
                                    }
                                    false
                                });
                            if (is_halfspace || has_free_basis) && candidates.len() > 1 {
                                return Err(GoalEvalStop::Undetermined {
                                    code: UndeterminedCode::FiniteEnumerationOutOfScope,
                                    detail: "linear repair solution space has free degrees of freedom across multiple interpretation branches; single-witness intersection is unsound".to_owned(),
                                    missing_slots: BTreeSet::new(),
                                    limit_info: None,
                                });
                            }
                            let mut extracted_any = false;
                            let target_snap = &ctx.ir.object_model.snapshots[snap_id];
                            for c_entry in &env.candidates {
                                if let WireJson::Obj(m) = &c_entry.payload
                                    && let Some(WireJson::Arr(assigns)) = m.get("assignments")
                                {
                                    let mut updates = BTreeMap::new();
                                    for item in assigns {
                                        if let WireJson::Obj(am) = item
                                            && let (
                                                Some(WireJson::Str(s)),
                                                Some(WireJson::Str(f)),
                                                Some(val_w),
                                            ) = (
                                                am.get("subject"),
                                                am.get("field"),
                                                am.get("value"),
                                            )
                                            && let Ok(Some(iv)) =
                                                archsig_ir::overlay::decode_wire_opt_ir_value(val_w)
                                        {
                                            updates.insert((s.clone(), f.clone()), iv);
                                        }
                                    }
                                    let changed_scope: BTreeSet<(String, String)> =
                                        updates.keys().cloned().collect();
                                    let mut total_cost = archsig_ir::IrRat::from_i64(0);
                                    for (s, f) in &changed_scope {
                                        if let Some(subj) = target_snap.subjects.get(s)
                                            && let Some(rule) = ch.allows.iter().find(|r| {
                                                r.type_field.1 == *f
                                                    && crate::inv_support::entity_matches_qname(
                                                        &subj.type_qname,
                                                        &r.type_field.0,
                                                    )
                                            })
                                            && let Some(c_rat) = &rule.cost
                                        {
                                            total_cost = add_ir_rat(&total_cost, c_rat);
                                        }
                                    }
                                    let sol = crate::solve::finite_repair::FiniteRepairSolution {
                                        snapshot_id: snap_id.to_owned(),
                                        assignments: updates,
                                        changed_scope,
                                        total_cost,
                                        reevaluation_verified: true,
                                    };
                                    let key = repair_solution_key(&sol, relative_repair_keys);
                                    valid_repairs.entry(key).or_insert(sol);
                                    extracted_any = true;
                                }
                            }
                            if !extracted_any {
                                return Err(GoalEvalStop::Undetermined {
                                    code: UndeterminedCode::FiniteEnumerationOutOfScope,
                                    detail: "linear repair solve returned established without concrete assignments".to_owned(),
                                    missing_slots: BTreeSet::new(),
                                    limit_info: None,
                                });
                            }
                        }
                        archsig_ir::Verdict::Refuted => {}
                        _ => {
                            return Err(GoalEvalStop::Undetermined {
                                code: UndeterminedCode::FiniteEnumerationOutOfScope,
                                detail: env.summary,
                                missing_slots: BTreeSet::new(),
                                limit_info: None,
                            });
                        }
                    }
                }
                FiniteRepairStatus::Undetermined {
                    code,
                    limit_info,
                    detail,
                    missing_slots: ms,
                } => {
                    return Err(GoalEvalStop::Undetermined {
                        code,
                        detail,
                        missing_slots: ms,
                        limit_info,
                    });
                }
            }
        }

        out.push(CandidateGoalState {
            all_pass,
            target_verdicts,
            valid_repairs,
        });
    }

    Ok((out, missing_slots))
}

fn eval_invariant_for_candidate(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    cand: &GoalCandidate,
    inv: &IrInvariant,
) -> Result<(Option<bool>, BTreeSet<SlotKey>), GoalEvalStop> {
    if let Some(sid) = &cand.subject_id {
        if inv.entity_params.len() != 1 || !inv.scalar_params.is_empty() {
            return Err(GoalEvalStop::Fatal(IrError::usage(
                "invalid_target_arity",
                format!(
                    "target `{}` must have a single entity parameter for `--check-fibers`",
                    inv.qname
                ),
            )));
        }
        let (pname, _) = &inv.entity_params[0];
        let ev_ctx = EvalCtx {
            ir: ctx.ir,
            snapshot_id: snap_id,
            overlay: cand.overlay.as_ref(),
            post_overlay: None,
            control: Some(ctx.control),
            excluded_subjects: None,
        };
        let env = BTreeMap::from([(
            pname.clone(),
            EvalVal::Known(IrValue::SubjectRef {
                snapshot: snap_id.to_owned(),
                subject: sid.clone(),
            }),
        )]);
        let mut trace = EvalTrace::default();
        if let Some(w) = &inv.when_expr {
            match eval_expr(&ev_ctx, w, &env, &mut trace, 0).map_err(GoalEvalStop::Eval)? {
                EvalVal::Known(IrValue::Bool(false)) => return Ok((Some(true), BTreeSet::new())),
                EvalVal::Known(IrValue::Bool(true)) => {}
                EvalVal::Unknown { missing_slots } => {
                    if missing_slots.is_empty() {
                        return Err(GoalEvalStop::Undetermined {
                            code: UndeterminedCode::UnobservedDependency,
                            detail: format!(
                                "invariant `{}` `when` guard evaluated to unknown without slot provenance",
                                inv.qname
                            ),
                            missing_slots: BTreeSet::new(),
                            limit_info: None,
                        });
                    }
                    return Ok((None, missing_slots));
                }
                _ => {
                    return Err(GoalEvalStop::Fatal(IrError::invalid(
                        "invalid_when",
                        format!(
                            "invariant `{}` `when` guard must evaluate to Bool",
                            inv.qname
                        ),
                    )));
                }
            }
        }
        match eval_expr(&ev_ctx, &inv.body, &env, &mut trace, 0).map_err(GoalEvalStop::Eval)? {
            EvalVal::Known(IrValue::Bool(b)) => Ok((Some(b), BTreeSet::new())),
            EvalVal::Unknown { missing_slots } => {
                if missing_slots.is_empty() {
                    Err(GoalEvalStop::Undetermined {
                        code: UndeterminedCode::UnobservedDependency,
                        detail: format!(
                            "invariant `{}` body evaluated to unknown without slot provenance",
                            inv.qname
                        ),
                        missing_slots: BTreeSet::new(),
                        limit_info: None,
                    })
                } else {
                    Ok((None, missing_slots))
                }
            }
            _ => Err(GoalEvalStop::Fatal(IrError::invalid(
                "invalid_invariant",
                format!("invariant `{}` body must evaluate to Bool", inv.qname),
            ))),
        }
    } else {
        let eval_res = evaluate_invariants(
            ctx.ir,
            &VerifyEvalOptions {
                snapshot: Some(snap_id.to_owned()),
                targets: vec![inv.qname.clone()],
                bindings: BTreeMap::new(),
                overlay: cand.overlay.clone(),
                excluded_subjects: None,
            },
            Some(ctx.control),
        )
        .map_err(GoalEvalStop::Eval)?;
        let Some(rec) = eval_res.first() else {
            return Err(GoalEvalStop::Fatal(IrError::invalid(
                "missing_invariant_eval",
                format!("invariant `{}` produced no evaluation outcome", inv.qname),
            )));
        };
        match &rec.status {
            InvariantStatus::Established { .. } => Ok((Some(true), BTreeSet::new())),
            InvariantStatus::Refuted { .. } => Ok((Some(false), BTreeSet::new())),
            InvariantStatus::Undetermined {
                code,
                missing_slots,
                detail,
                limit_info,
                ..
            } => {
                if *code != UndeterminedCode::UnobservedDependency || missing_slots.is_empty() {
                    return Err(GoalEvalStop::Undetermined {
                        code: *code,
                        detail: detail.clone(),
                        missing_slots: missing_slots.iter().cloned().collect(),
                        limit_info: limit_info.clone(),
                    });
                }
                Ok((None, missing_slots.iter().cloned().collect()))
            }
        }
    }
}

/// 指定候補部分集合（ファイバー）が目標 `goal` を充足しているか判定し、反例対（あれば）を返す。
pub(crate) fn check_fiber_goal(
    goal: PlanObsGoal,
    fiber_indices: &[usize],
    candidates: &[GoalCandidate],
    states: &[CandidateGoalState],
    obs_display: &str,
) -> Result<(), GoalCounterexamplePair> {
    if fiber_indices.is_empty() {
        return Ok(());
    }
    match goal {
        PlanObsGoal::Detect => {
            let pass = fiber_indices.iter().copied().find(|&i| states[i].all_pass);
            let fail = fiber_indices.iter().copied().find(|&i| !states[i].all_pass);
            if let (Some(pi), Some(fi)) = (pass, fail) {
                let mut locs = candidates[pi].locations.clone();
                locs.extend(candidates[fi].locations.clone());
                return Err(GoalCounterexamplePair {
                    first_id: candidates[pi].id.clone(),
                    second_id: candidates[fi].id.clone(),
                    observation_display: obs_display.to_owned(),
                    reason: format!(
                        "`{}` (normal/pass) and `{}` (abnormal/fail) share observation `{obs_display}`",
                        candidates[pi].id, candidates[fi].id
                    ),
                    locations: locs,
                });
            }
            Ok(())
        }
        PlanObsGoal::Decide => {
            let first = fiber_indices[0];
            for &other in &fiber_indices[1..] {
                if states[other].target_verdicts != states[first].target_verdicts {
                    let mut locs = candidates[first].locations.clone();
                    locs.extend(candidates[other].locations.clone());
                    return Err(GoalCounterexamplePair {
                        first_id: candidates[first].id.clone(),
                        second_id: candidates[other].id.clone(),
                        observation_display: obs_display.to_owned(),
                        reason: format!(
                            "`{}` and `{}` have distinct target verdict vectors under observation `{obs_display}`",
                            candidates[first].id, candidates[other].id
                        ),
                        locations: locs,
                    });
                }
            }
            Ok(())
        }
        PlanObsGoal::Identify => {
            if fiber_indices.len() >= 2 {
                let a = fiber_indices[0];
                let b = fiber_indices[1];
                let mut locs = candidates[a].locations.clone();
                locs.extend(candidates[b].locations.clone());
                return Err(GoalCounterexamplePair {
                    first_id: candidates[a].id.clone(),
                    second_id: candidates[b].id.clone(),
                    observation_display: obs_display.to_owned(),
                    reason: format!(
                        "`{}` and `{}` cannot be uniquely identified under observation `{obs_display}`",
                        candidates[a].id, candidates[b].id
                    ),
                    locations: locs,
                });
            }
            Ok(())
        }
        PlanObsGoal::Repair => {
            if let Some(&unrep) = fiber_indices
                .iter()
                .find(|&&i| states[i].valid_repairs.is_empty())
            {
                return Err(GoalCounterexamplePair {
                    first_id: candidates[unrep].id.clone(),
                    second_id: candidates[unrep].id.clone(),
                    observation_display: obs_display.to_owned(),
                    reason: format!(
                        "`{}` has no valid repair under the specified `--change`",
                        candidates[unrep].id
                    ),
                    locations: candidates[unrep].locations.clone(),
                });
            }
            let common = common_repair_keys(fiber_indices, states);
            if common.is_empty() {
                let a = fiber_indices[0];
                let mut partner = fiber_indices.get(1).copied().unwrap_or(a);
                let keys_a: BTreeSet<&Vec<(String, String)>> =
                    states[a].valid_repairs.keys().collect();
                for &b in &fiber_indices[1..] {
                    let keys_b: BTreeSet<&Vec<(String, String)>> =
                        states[b].valid_repairs.keys().collect();
                    if keys_a.is_disjoint(&keys_b) {
                        partner = b;
                        break;
                    }
                }
                let mut locs = candidates[a].locations.clone();
                locs.extend(candidates[partner].locations.clone());
                return Err(GoalCounterexamplePair {
                    first_id: candidates[a].id.clone(),
                    second_id: candidates[partner].id.clone(),
                    observation_display: obs_display.to_owned(),
                    reason: format!(
                        "fiber `{obs_display}` ({} candidate(s)) has no common valid repair (witness: `{}`, `{}`)",
                        fiber_indices.len(),
                        candidates[a].id,
                        candidates[partner].id
                    ),
                    locations: locs,
                });
            }
            Ok(())
        }
    }
}

/// 候補部分集合に共通する有効修復キー集合を返す（SHIGURE 命題 1.15）。
pub(crate) fn common_repair_keys(
    fiber_indices: &[usize],
    states: &[CandidateGoalState],
) -> Vec<Vec<(String, String)>> {
    let Some(&first) = fiber_indices.first() else {
        return Vec::new();
    };
    let mut keys: Vec<Vec<(String, String)>> =
        states[first].valid_repairs.keys().cloned().collect();
    for &idx in &fiber_indices[1..] {
        keys.retain(|k| states[idx].valid_repairs.contains_key(k));
        if keys.is_empty() {
            break;
        }
    }
    keys
}

/// 残存候補全体に共通する最小費用修復案を復号し、全候補で通常 Evaluator による独立再評価を実施する（B4）。
pub(crate) fn decode_and_verify_common_minimal_repairs(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    candidates: &[GoalCandidate],
    states: &[CandidateGoalState],
    target_invs: &[&IrInvariant],
) -> Result<Vec<CommonRepairDecoded>, GoalEvalStop> {
    let all_indices: Vec<usize> = (0..candidates.len()).collect();
    let common_keys = common_repair_keys(&all_indices, states);
    if common_keys.is_empty() {
        return Ok(Vec::new());
    }
    let target_qnames: Vec<String> = target_invs.iter().map(|i| i.qname.clone()).collect();
    let mut scored = Vec::new();
    for key in common_keys {
        let mut rep_sol = states[0].valid_repairs[&key].clone();
        let mut worst_cost = rep_sol.total_cost.clone();
        let mut union_scope = rep_sol.changed_scope.clone();
        for st in &states[1..] {
            if let Some(s) = st.valid_repairs.get(&key) {
                if s.total_cost > worst_cost {
                    worst_cost = s.total_cost.clone();
                }
                union_scope.extend(s.changed_scope.iter().cloned());
            }
        }
        rep_sol.changed_scope = union_scope;
        scored.push((worst_cost, rep_sol.changed_scope.len(), key, rep_sol));
    }
    scored.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)).then(a.2.cmp(&b.2)));
    let min_cost = scored[0].0.clone();

    let mut decoded = Vec::new();
    for (cost, _, _, sol) in scored {
        if cost > min_cost {
            break;
        }
        let mut all_verified = true;
        for cand in candidates {
            let mut merged = cand
                .overlay
                .clone()
                .unwrap_or_else(|| SnapshotOverlay::for_snapshot(snap_id));
            for ((subj, fld), val) in &sol.assignments {
                merged.insert_known((subj.clone(), fld.clone()), val.clone());
            }
            let eval_out = evaluate_invariants(
                ctx.ir,
                &VerifyEvalOptions {
                    snapshot: Some(snap_id.to_owned()),
                    targets: target_qnames.clone(),
                    bindings: BTreeMap::new(),
                    overlay: Some(merged),
                    excluded_subjects: None,
                },
                Some(ctx.control),
            )
            .map_err(GoalEvalStop::Eval)?;
            let ok = eval_out
                .iter()
                .all(|rec| matches!(rec.status, InvariantStatus::Established { .. }));
            if !ok {
                all_verified = false;
                break;
            }
        }
        if all_verified {
            decoded.push(CommonRepairDecoded {
                assignments: sol.assignments,
                changed_scope: sol.changed_scope,
                total_cost: cost,
                reevaluation_verified: true,
            });
        }
    }
    Ok(decoded)
}

/// 複数の観測条件（個別＋結合）を目標 `goal` に対して比較評価する（B1）。
pub(crate) fn evaluate_conditions_for_goal(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    snap: &IrSnapshot,
    candidates: &[GoalCandidate],
    states: &[CandidateGoalState],
    conditions: &[GoalCondition<'_>],
    goal: PlanObsGoal,
) -> Result<(Vec<ConditionEvalReport>, BTreeSet<SlotKey>), GoalEvalStop> {
    let mut missing_slots = BTreeSet::new();
    let mut per_cond_vals: Vec<Vec<Option<IrValue>>> = Vec::with_capacity(conditions.len());
    let mut reports = Vec::with_capacity(conditions.len() + 1);

    for cond in conditions {
        let mut vals = Vec::with_capacity(candidates.len());
        let mut responses = Vec::with_capacity(candidates.len());
        let mut buckets: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        let mut all_known = true;
        for (ci, cand) in candidates.iter().enumerate() {
            if let Err(sig) = ctx.control.checkpoint(Checkpoint::FiniteIteration) {
                return Err(GoalEvalStop::Eval(EvalError::interrupted(
                    sig,
                    "plan-obs condition evaluation cancelled",
                )));
            }
            let (opt_v, _) =
                eval_condition_on_candidate(ctx, snap_id, snap, cand, cond, &mut missing_slots)
                    .map_err(GoalEvalStop::Eval)?;
            match opt_v {
                Some(iv) => {
                    let disp = format_ir_value(&iv);
                    buckets.entry(disp.clone()).or_default().push(ci);
                    responses.push(disp);
                    vals.push(Some(iv));
                }
                None => {
                    all_known = false;
                    responses.push("<missing>".to_owned());
                    vals.push(None);
                }
            }
        }
        per_cond_vals.push(vals);
        if !all_known {
            continue;
        }
        let mut split_fiber_count = 0usize;
        let mut cx_pairs = Vec::new();
        let fiber_count = buckets.len();
        for (obs_disp, f_indices) in &buckets {
            if let Err(cx) = check_fiber_goal(goal, f_indices, candidates, states, obs_disp) {
                split_fiber_count += 1;
                cx_pairs.push(cx);
            }
        }
        reports.push(ConditionEvalReport {
            condition: cond.name.clone(),
            is_combined: false,
            observation_cost: cond.cost.clone(),
            fiber_count,
            split_fiber_count,
            goal_satisfied: split_fiber_count == 0 && !candidates.is_empty(),
            counterexample_pairs: cx_pairs,
            candidate_responses: responses,
        });
    }

    if conditions.len() >= 2 && missing_slots.is_empty() {
        let covered_slots: BTreeSet<(&str, &str)> = conditions
            .iter()
            .filter_map(|c| match &c.kind {
                GoalConditionKind::Slot {
                    subject_id,
                    field_name,
                } => Some((subject_id.as_str(), field_name.as_str())),
                _ => None,
            })
            .collect();
        let mut combined_cost = IrRat::from_i64(0);
        let mut names = Vec::with_capacity(conditions.len());
        for c in conditions {
            let redundant_view = match &c.kind {
                GoalConditionKind::View {
                    view,
                    fixed_subject: Some(sid),
                } => {
                    !view.support_fields.is_empty()
                        && view
                            .support_fields
                            .iter()
                            .all(|(_, f)| covered_slots.contains(&(sid.as_str(), f.as_str())))
                }
                _ => false,
            };
            if !redundant_view {
                combined_cost = add_ir_rat(&combined_cost, &c.cost);
            }
            names.push(c.name.as_str());
        }
        let mut buckets: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        let mut responses = Vec::with_capacity(candidates.len());
        for ci in 0..candidates.len() {
            let parts: Vec<String> = per_cond_vals
                .iter()
                .map(|vals| {
                    vals[ci]
                        .as_ref()
                        .map_or_else(|| "<missing>".to_owned(), format_ir_value)
                })
                .collect();
            let disp = format!("({})", parts.join(", "));
            buckets.entry(disp.clone()).or_default().push(ci);
            responses.push(disp);
        }
        let mut split_fiber_count = 0usize;
        let mut cx_pairs = Vec::new();
        let fiber_count = buckets.len();
        for (obs_disp, f_indices) in &buckets {
            if let Err(cx) = check_fiber_goal(goal, f_indices, candidates, states, obs_disp) {
                split_fiber_count += 1;
                cx_pairs.push(cx);
            }
        }
        reports.push(ConditionEvalReport {
            condition: format!("combined({})", names.join(",")),
            is_combined: true,
            observation_cost: combined_cost,
            fiber_count,
            split_fiber_count,
            goal_satisfied: split_fiber_count == 0 && !candidates.is_empty(),
            counterexample_pairs: cx_pairs,
            candidate_responses: responses,
        });
    }

    Ok((reports, missing_slots))
}

/// 目標を満たす最小費用の条件一覧を選ぶ（同費用は全て返す）。
pub(crate) fn select_min_cost_satisfying(
    reports: &[ConditionEvalReport],
) -> Vec<&ConditionEvalReport> {
    let mut best_cost: Option<&IrRat> = None;
    let mut best = Vec::new();
    for r in reports {
        if !r.goal_satisfied {
            continue;
        }
        match best_cost {
            None => {
                best_cost = Some(&r.observation_cost);
                best.push(r);
            }
            Some(cur) if &r.observation_cost < cur => {
                best_cost = Some(&r.observation_cost);
                best.clear();
                best.push(r);
            }
            Some(cur) if &r.observation_cost == cur => {
                best.push(r);
            }
            _ => {}
        }
    }
    best
}

/// 型付きリテラル文字列を `IrValue` へ厳密変換する（`--observe` 用）。
pub(crate) fn parse_typed_literal(
    ir: &UnifiedIr,
    ty: &ResolvedType,
    raw: &str,
) -> IrResult<IrValue> {
    let s = raw.trim();
    match ty {
        ResolvedType::Unit => {
            if s == "()" || s.eq_ignore_ascii_case("unit") {
                Ok(IrValue::Unit)
            } else {
                Err(IrError::usage(
                    "invalid_flag_value",
                    format!("expected Unit literal (`()`), got `{raw}`"),
                ))
            }
        }
        ResolvedType::Bool => match s {
            "true" => Ok(IrValue::Bool(true)),
            "false" => Ok(IrValue::Bool(false)),
            _ => Err(IrError::usage(
                "invalid_flag_value",
                format!("expected Bool literal (`true`|`false`), got `{raw}`"),
            )),
        },
        ResolvedType::Text => {
            let unquoted = s
                .strip_prefix('"')
                .and_then(|x| x.strip_suffix('"'))
                .unwrap_or(s);
            Ok(IrValue::Str(unquoted.to_owned()))
        }
        ResolvedType::Z => {
            let n = BigInt::parse_bytes(s.as_bytes(), 10).ok_or_else(|| {
                IrError::usage(
                    "invalid_flag_value",
                    format!("expected Z integer literal, got `{raw}`"),
                )
            })?;
            Ok(IrValue::Int(n))
        }
        ResolvedType::Q => {
            let rat = if let Some((ns, ds)) = s.split_once('/') {
                let num = BigInt::parse_bytes(ns.trim().as_bytes(), 10).ok_or_else(|| {
                    IrError::usage(
                        "invalid_flag_value",
                        format!("invalid Q numerator in `{raw}`"),
                    )
                })?;
                let den = BigInt::parse_bytes(ds.trim().as_bytes(), 10).ok_or_else(|| {
                    IrError::usage(
                        "invalid_flag_value",
                        format!("invalid Q denominator in `{raw}`"),
                    )
                })?;
                if den.is_zero() {
                    return Err(IrError::usage(
                        "invalid_flag_value",
                        format!("zero denominator in Q literal `{raw}`"),
                    ));
                }
                IrRat::try_new(num, den).ok_or_else(|| {
                    IrError::usage("invalid_flag_value", format!("invalid Q literal `{raw}`"))
                })?
            } else {
                let n = BigInt::parse_bytes(s.as_bytes(), 10).ok_or_else(|| {
                    IrError::usage(
                        "invalid_flag_value",
                        format!("expected Q rational/integer literal, got `{raw}`"),
                    )
                })?;
                IrRat::from_int(n)
            };
            Ok(normalize_value_for_type(&IrValue::Rat(rat), ty))
        }
        ResolvedType::Fp(modulus) => {
            let n = BigInt::parse_bytes(s.as_bytes(), 10).ok_or_else(|| {
                IrError::usage(
                    "invalid_flag_value",
                    format!("expected Fp({modulus}) integer literal, got `{raw}`"),
                )
            })?;
            let m = BigInt::from(modulus.clone());
            let rem = ((n % &m) + &m) % &m;
            Ok(IrValue::Fp {
                value: rem,
                modulus: modulus.clone(),
            })
        }
        ResolvedType::Data(dq) => {
            let Some(data) = ir.object_model.data_types.get(dq) else {
                return Err(IrError::usage(
                    "invalid_flag_value",
                    format!("unknown data type `{dq}` for literal `{raw}`"),
                ));
            };
            let ctor_name = s.rsplit('.').next().unwrap_or(s);
            let Some(variant) = data.ctors.iter().find(|v| v.name == ctor_name) else {
                let known: Vec<&str> = data.ctors.iter().map(|v| v.name.as_str()).collect();
                return Err(IrError::usage(
                    "invalid_flag_value",
                    format!(
                        "unknown `{dq}` constructor `{raw}`; expected one of: {}",
                        known.join(", ")
                    ),
                ));
            };
            if !variant.args.is_empty() {
                return Err(IrError::usage(
                    "invalid_flag_value",
                    format!(
                        "non-nullary constructor `{dq}.{ctor_name}` is not supported in `--observe`"
                    ),
                ));
            }
            Ok(IrValue::Ctor {
                path: variant.qname.clone(),
                args: Vec::new(),
            })
        }
        ResolvedType::Option(inner) => {
            if s == "None" {
                Ok(IrValue::None)
            } else if let Some(rest) = s.strip_prefix("Some(").and_then(|x| x.strip_suffix(')')) {
                Ok(IrValue::Some(Box::new(parse_typed_literal(
                    ir, inner, rest,
                )?)))
            } else {
                Err(IrError::usage(
                    "invalid_flag_value",
                    format!("expected Option literal (`None` or `Some(...)`), got `{raw}`"),
                ))
            }
        }
        ResolvedType::Tuple(tys) => {
            let inner = s
                .strip_prefix('(')
                .and_then(|x| x.strip_suffix(')'))
                .unwrap_or(s);
            let parts = split_balanced_comma(inner);
            if parts.len() != tys.len() {
                return Err(IrError::usage(
                    "invalid_flag_value",
                    format!(
                        "expected {}-tuple literal, got `{raw}` ({} component(s))",
                        tys.len(),
                        parts.len()
                    ),
                ));
            }
            let mut vals = Vec::with_capacity(tys.len());
            for (t, p) in tys.iter().zip(&parts) {
                vals.push(parse_typed_literal(ir, t, p)?);
            }
            Ok(IrValue::Tuple(vals))
        }
        _ => Err(IrError::usage(
            "invalid_flag_value",
            format!("unsupported `--observe` value type `{ty:?}` for literal `{raw}`"),
        )),
    }
}

fn split_balanced_comma(raw: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut depth = 0usize;
    let mut in_str = false;
    let mut escaped = false;
    let mut start = 0usize;
    for (idx, ch) in raw.char_indices() {
        if in_str {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_str = false;
            }
            continue;
        }
        match ch {
            '"' => in_str = true,
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                out.push(raw[start..idx].trim().to_owned());
                start = idx + 1;
            }
            _ => {}
        }
    }
    let tail = raw[start..].trim();
    if !tail.is_empty() || !out.is_empty() {
        out.push(tail.to_owned());
    }
    out
}

/// `plan-obs --check-fibers --goal detect|decide|repair|identify` 実行エントリポイント（B1）。
pub(crate) fn run_plan_obs_check_fibers_with_goal(
    ctx: &CompileCtx<'_>,
    snap_opt: Option<&str>,
    req: &PlanObsRequest,
    goal: PlanObsGoal,
    cache_key: &CommandCacheKey,
    canonical_args: &str,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    if req.exposes.is_empty() {
        return Err(IrError::usage(
            "missing_expose",
            "`plan-obs --check-fibers --goal` requires at least one `--expose <expose|view>`",
        ));
    }
    if matches!(goal, PlanObsGoal::Detect | PlanObsGoal::Decide) && req.targets.is_empty() {
        return Err(IrError::usage(
            "missing_target",
            format!(
                "`plan-obs --check-fibers --goal {}` requires at least one `--target <invariant>`",
                goal.as_str()
            ),
        ));
    }
    let change_decl = match &req.change {
        Some(c) => Some(resolve_named_decl(&ctx.ir.change_model.changes, c, "change")?.1),
        None => None,
    };
    if goal == PlanObsGoal::Repair && change_decl.is_none() {
        return Err(IrError::usage(
            "missing_change",
            "`plan-obs --check-fibers --goal repair` requires `--change <ChangeQName>`",
        ));
    }

    let init_inputs_doc = WireJson::obj([
        (
            "snapshot",
            snap_opt.map_or(WireJson::Null, |s| WireJson::Str(s.to_owned())),
        ),
        ("goal", WireJson::Str(goal.as_str().to_owned())),
        (
            "targets",
            WireJson::Arr(req.targets.iter().cloned().map(WireJson::Str).collect()),
        ),
        (
            "exposes",
            WireJson::Arr(req.exposes.iter().cloned().map(WireJson::Str).collect()),
        ),
        (
            "change",
            req.change
                .as_ref()
                .map_or(WireJson::Null, |c| WireJson::Str(c.clone())),
        ),
    ]);

    let snap_id = match resolve_target_snapshot(ctx.ir, snap_opt) {
        Ok(s) => s,
        Err(e) => {
            return handle_eval_error(
                ctx,
                EvalErrorHandleArgs {
                    command: "plan-obs",
                    canonical_args,
                    cache_key: Some(cache_key),
                    snap_id: snap_opt,
                    backends_used: vec![BackendKind::CheckFibers],
                    inputs_doc: init_inputs_doc,
                },
                e,
            );
        }
    };
    let snap = ctx.ir.object_model.snapshots.get(&snap_id).ok_or_else(|| {
        IrError::usage("unknown_snapshot", format!("snapshot `{snap_id}` missing"))
    })?;

    let mut target_invs = Vec::new();
    for t in &req.targets {
        let (_, inv) = resolve_named_decl(&ctx.ir.constraint_system.invariants, t, "target")?;
        if inv.entity_params.len() != 1 || !inv.scalar_params.is_empty() {
            return Err(IrError::usage(
                "invalid_target_arity",
                format!(
                    "`--check-fibers` target `{}` must have a single entity parameter",
                    inv.qname
                ),
            ));
        }
        target_invs.push(inv);
    }

    let ResolvedGoalConditions {
        conditions,
        entity_tq,
        target_invs,
    } = match resolve_check_fibers_goal_conditions(ctx, req, goal, change_decl, target_invs)? {
        Ok(res) => res,
        Err(guarded_ex_qname) => {
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "plan-obs",
                    canonical_args,
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail: format!(
                        "guarded expose `{guarded_ex_qname}` is not supported in `--check-fibers --goal`"
                    ),
                    backends_used: vec![BackendKind::CheckFibers],
                    scope_kind: ProofScopeKind::BoundedModelCheck,
                    vacuously_true_empty_fiber: false,
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc: init_inputs_doc,
                    limit_info: None,
                },
            );
        }
    };

    let candidates: Vec<GoalCandidate> = snap
        .subjects
        .iter()
        .filter(|(_, s)| type_qname_matches(&s.type_qname, &entity_tq))
        .map(|(sid, s)| GoalCandidate {
            id: sid.clone(),
            subject_id: Some(sid.clone()),
            overlay: None,
            locations: provenance_to_location(&s.provenance).into_iter().collect(),
        })
        .collect();

    let inputs_doc = WireJson::obj([
        ("snapshot", WireJson::Str(snap_id.clone())),
        ("goal", WireJson::Str(goal.as_str().to_owned())),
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
            WireJson::Arr(
                conditions
                    .iter()
                    .map(|c| WireJson::Str(c.name.clone()))
                    .collect(),
            ),
        ),
        (
            "change",
            change_decl.map_or(WireJson::Null, |c| WireJson::Str(c.qname.clone())),
        ),
    ]);

    if candidates.is_empty() {
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "plan-obs",
                canonical_args,
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: format!(
                    "no subjects of type `{entity_tq}` found in snapshot `{snap_id}` for `--check-fibers --goal {}`",
                    goal.as_str()
                ),
                backends_used: vec![BackendKind::CheckFibers],
                scope_kind: ProofScopeKind::BoundedModelCheck,
                vacuously_true_empty_fiber: false,
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
                limit_info: None,
            },
        );
    }

    let (states, mut missing_slots) = match build_candidate_goal_states(
        ctx,
        &GoalStateBuildSpec {
            snap_id: &snap_id,
            candidates: &candidates,
            target_invs: &target_invs,
            goal,
            change_decl,
            relative_repair_keys: true,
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
                    snap_id: &snap_id,
                    backends_used: vec![BackendKind::CheckFibers],
                    scope_kind: ProofScopeKind::BoundedModelCheck,
                    inputs_doc,
                },
                stop,
            );
        }
    };

    let (reports, cond_missing) = match evaluate_conditions_for_goal(
        ctx,
        &snap_id,
        snap,
        &candidates,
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
                    snap_id: &snap_id,
                    backends_used: vec![BackendKind::CheckFibers],
                    scope_kind: ProofScopeKind::BoundedModelCheck,
                    inputs_doc,
                },
                stop,
            );
        }
    };
    missing_slots.extend(cond_missing);

    if !missing_slots.is_empty() {
        let missing = slot_keys_to_missing_slots(ctx.ir, &snap_id, &missing_slots);
        let actions: Vec<NextAction> = missing
            .iter()
            .map(|m| NextAction::RecordObservation {
                snapshot: m.snapshot.clone(),
                subject: m.subject.clone(),
                field: m.field.clone(),
                suggested_locations: m.suggested_locations.clone(),
                reason: format!(
                    "observe missing slot `{}.{}` required for `--check-fibers --goal {}`",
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
                detail: "target invariant or exposed observers depend on unobserved snapshot slots"
                    .to_owned(),
                backends_used: vec![BackendKind::CheckFibers],
                scope_kind: ProofScopeKind::BoundedModelCheck,
                vacuously_true_empty_fiber: false,
                missing_slots: missing,
                next_actions: actions,
                inputs_doc,
                limit_info: None,
            },
        );
    }

    finalize_check_fibers_goal_outcome(
        ctx,
        cache_key,
        canonical_args,
        CheckFibersGoalFinalArgs {
            snap_id,
            entity_tq,
            goal,
            target_invs: &target_invs,
            conditions: &conditions,
            candidates: &candidates,
            reports: &reports,
            inputs_doc,
        },
    )
}

struct ResolvedGoalConditions<'a> {
    conditions: Vec<GoalCondition<'a>>,
    entity_tq: String,
    target_invs: Vec<&'a IrInvariant>,
}

fn resolve_check_fibers_goal_conditions<'a>(
    ctx: &CompileCtx<'a>,
    req: &PlanObsRequest,
    goal: PlanObsGoal,
    change_decl: Option<&IrChange>,
    mut target_invs: Vec<&'a IrInvariant>,
) -> IrResult<Result<ResolvedGoalConditions<'a>, String>> {
    let field_costs = collect_field_observe_costs(ctx.ir);
    let mut conditions = Vec::with_capacity(req.exposes.len());
    let mut target_tq: Option<String> = None;
    for inv in &target_invs {
        if let Some(inv_tq) = inv
            .entity_params
            .first()
            .and_then(|(_, t)| resolve_entity_type_name(t))
        {
            if let Some(ref cur) = target_tq {
                if !type_qname_matches(inv_tq, cur) {
                    return Err(IrError::usage(
                        "observer_type_mismatch",
                        format!(
                            "`--check-fibers` target `{}` parameter type `{inv_tq}` does not match `{cur}`",
                            inv.qname
                        ),
                    ));
                }
            } else {
                target_tq = Some(inv_tq.to_owned());
            }
        }
    }

    for name in &req.exposes {
        let cond = match resolve_named_decl(&ctx.ir.visibility_cover.exposes, name, "expose") {
            Ok((_, ex)) => {
                if ex.params.len() != 1 {
                    return Err(IrError::usage(
                        "invalid_observer_arity",
                        format!("observer `{}` must take 1 entity parameter", ex.qname),
                    ));
                }
                if ex.when_expr.is_some() {
                    return Ok(Err(ex.qname.clone()));
                }
                let Some(obs_tq) = ex
                    .params
                    .first()
                    .and_then(|(_, t)| resolve_entity_type_name(t))
                else {
                    return Err(IrError::usage(
                        "invalid_observer_arity",
                        format!("observer `{}` parameter must be an entity type", ex.qname),
                    ));
                };
                if let Some(ref cur) = target_tq {
                    if !type_qname_matches(obs_tq, cur) {
                        return Err(IrError::usage(
                            "observer_type_mismatch",
                            format!(
                                "observer `{}` parameter type `{obs_tq}` does not match `{cur}`",
                                ex.qname
                            ),
                        ));
                    }
                } else {
                    target_tq = Some(obs_tq.to_owned());
                }
                GoalCondition {
                    name: ex.qname.clone(),
                    cost: expose_observe_cost(ex, &field_costs),
                    kind: GoalConditionKind::Expose {
                        expose: ex,
                        fixed_subject: None,
                    },
                }
            }
            Err(e) if e.code == "ambiguous_expose" => return Err(e),
            Err(_) => {
                let (_, v) = resolve_named_decl(&ctx.ir.visibility_cover.views, name, "view")?;
                if v.params.len() != 1 {
                    return Err(IrError::usage(
                        "invalid_observer_arity",
                        format!("observer `{}` must take 1 entity parameter", v.qname),
                    ));
                }
                let Some(obs_tq) = v
                    .params
                    .first()
                    .and_then(|(_, t)| resolve_entity_type_name(t))
                else {
                    return Err(IrError::usage(
                        "invalid_observer_arity",
                        format!("observer `{}` parameter must be an entity type", v.qname),
                    ));
                };
                if let Some(ref cur) = target_tq {
                    if !type_qname_matches(obs_tq, cur) {
                        return Err(IrError::usage(
                            "observer_type_mismatch",
                            format!(
                                "observer `{}` parameter type `{obs_tq}` does not match `{cur}`",
                                v.qname
                            ),
                        ));
                    }
                } else {
                    target_tq = Some(obs_tq.to_owned());
                }
                GoalCondition {
                    name: v.qname.clone(),
                    cost: view_observe_cost(v, &field_costs),
                    kind: GoalConditionKind::View {
                        view: v,
                        fixed_subject: None,
                    },
                }
            }
        };
        conditions.push(cond);
    }

    let Some(entity_tq) = target_tq else {
        return Err(IrError::usage(
            "invalid_target_param",
            "could not infer target entity type from `--target` or `--expose`",
        ));
    };

    if let Some(ch) = change_decl {
        let ch_entity_params: Vec<(&str, &str)> = ch
            .params
            .iter()
            .filter_map(|(pn, pty)| pty.target_qname().map(|tq| (pn.as_str(), tq)))
            .collect();
        if ch_entity_params.len() != 1 {
            return Err(IrError::usage(
                "invalid_change_arity",
                format!(
                    "`--check-fibers --goal` change `{}` must take exactly 1 entity parameter (got {})",
                    ch.qname,
                    ch_entity_params.len()
                ),
            ));
        }
        if !type_qname_matches(ch_entity_params[0].1, &entity_tq) {
            return Err(IrError::usage(
                "observer_type_mismatch",
                format!(
                    "`--check-fibers --goal` change `{}` parameter type `{}` does not match `{entity_tq}`",
                    ch.qname, ch_entity_params[0].1
                ),
            ));
        }
    }

    if target_invs.is_empty() && goal == PlanObsGoal::Repair {
        target_invs = ctx
            .ir
            .constraint_system
            .invariants
            .values()
            .filter(|inv| {
                inv.role == archsig_ir::InvariantRole::Required
                    && inv.entity_params.len() == 1
                    && inv.scalar_params.is_empty()
                    && inv
                        .entity_params
                        .first()
                        .and_then(|(_, t)| resolve_entity_type_name(t))
                        .is_some_and(|tq| type_qname_matches(tq, &entity_tq))
            })
            .collect();
    }

    Ok(Ok(ResolvedGoalConditions {
        conditions,
        entity_tq,
        target_invs,
    }))
}

struct CheckFibersGoalFinalArgs<'a> {
    snap_id: String,
    entity_tq: String,
    goal: PlanObsGoal,
    target_invs: &'a [&'a IrInvariant],
    conditions: &'a [GoalCondition<'a>],
    candidates: &'a [GoalCandidate],
    reports: &'a [ConditionEvalReport],
    inputs_doc: WireJson,
}

fn finalize_check_fibers_goal_outcome(
    ctx: &CompileCtx<'_>,
    cache_key: &CommandCacheKey,
    canonical_args: &str,
    args: CheckFibersGoalFinalArgs<'_>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let CheckFibersGoalFinalArgs {
        snap_id,
        entity_tq,
        goal,
        target_invs,
        conditions,
        candidates,
        reports,
        inputs_doc,
    } = args;
    let best_conditions = select_min_cost_satisfying(reports);
    let satisfied = !best_conditions.is_empty();
    let verdict = if satisfied {
        Verdict::Established
    } else {
        Verdict::Refuted
    };

    let mut findings = Vec::new();
    let target_label = if target_invs.is_empty() {
        entity_tq.clone()
    } else {
        target_invs
            .iter()
            .map(|i| i.qname.as_str())
            .collect::<Vec<_>>()
            .join(",")
    };
    if candidates.len() < 2 {
        let msg = format!(
            "finite-snapshot `--goal {}` check evaluated only {} subject(s) (< 2)",
            goal.as_str(),
            candidates.len()
        );
        findings.push(Finding {
            id: "plan-obs.goal.warn.sample".to_owned(),
            kind: FindingKind::VisibilityGap,
            severity: Severity::Warning,
            code: FindingCode::Domain(archsig_ir::DomainFindingCode::FiberCheckScopeWarning),
            title: msg.clone(),
            detail: WireJson::obj([
                (
                    "warning_kind",
                    WireJson::Str("insufficient_sample_subjects".to_owned()),
                ),
                ("target", WireJson::Str(target_label.clone())),
                ("checked_subjects", WireJson::Nat(candidates.len() as u64)),
                ("message", WireJson::Str(msg)),
            ]),
            locations: Vec::new(),
        });
    }

    if !satisfied {
        for (ri, r) in reports.iter().enumerate() {
            for (ci, cx) in r.counterexample_pairs.iter().enumerate() {
                let mut obs_map = BTreeMap::new();
                obs_map.insert(
                    r.condition.clone(),
                    WireJson::Str(cx.observation_display.clone()),
                );
                findings.push(Finding {
                    id: format!("plan-obs.goal.{}.cx.{ri}.{ci}", goal.as_str()),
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
    }

    let mut candidates_out = Vec::new();
    for bc in &best_conditions {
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

    let mut certificates = BTreeMap::new();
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
            ("snapshot", WireJson::Str(snap_id)),
            ("goal", WireJson::Str(goal.as_str().to_owned())),
            ("candidate_count", WireJson::Nat(candidates.len() as u64)),
            ("goal_satisfied", WireJson::Bool(satisfied)),
            ("min_cost", min_cost_wire),
            ("optimal_conditions", WireJson::Arr(best_names)),
            (
                "conditions",
                WireJson::Arr(reports.iter().map(ConditionEvalReport::to_json).collect()),
            ),
            ("bounded_sample_check", WireJson::Bool(true)),
        ]),
    );

    let next_actions = if !satisfied {
        vec![NextAction::AskHuman {
            gate: HumanGate::AdoptRequiredLaw,
            options: vec![
                "add_observation_condition".to_owned(),
                "strengthen_expose".to_owned(),
            ],
            reason: format!(
                "none of the {} candidate observation condition(s) satisfy `--goal {}`",
                conditions.len(),
                goal.as_str()
            ),
        }]
    } else {
        Vec::new()
    };

    let summary = if let Some(first_best) = best_conditions.first() {
        format!(
            "plan-obs --check-fibers --goal {}: optimal condition `{}` (cost={}, compared {} condition(s) across {} subject(s))",
            goal.as_str(),
            first_best.condition,
            format_ir_rat(&first_best.observation_cost),
            reports.len(),
            candidates.len()
        )
    } else {
        format!(
            "plan-obs --check-fibers --goal {}: no condition satisfies goal across {} subject(s)",
            goal.as_str(),
            candidates.len()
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
            scope_kind: ProofScopeKind::BoundedModelCheck,
            backends_used: vec![BackendKind::CheckFibers],
            applicability_satisfied: true,
            bounded: true,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: true,
            caveat: "bounded finite-snapshot goal fiber comparison; absence of split fiber in sample does not prove universal algebraic separation".to_owned(),
            applicability_checks: Vec::new(),
            certificates,
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
            inputs_doc,
        },
    )
}

pub(crate) struct GoalStopCtx<'a> {
    pub cache_key: &'a CommandCacheKey,
    pub canonical_args: &'a str,
    pub snap_id: &'a str,
    pub backends_used: Vec<BackendKind>,
    pub scope_kind: ProofScopeKind,
    pub inputs_doc: WireJson,
}

pub(crate) fn handle_goal_stop(
    ctx: &CompileCtx<'_>,
    stop_ctx: GoalStopCtx<'_>,
    stop: GoalEvalStop,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let GoalStopCtx {
        cache_key,
        canonical_args,
        snap_id,
        backends_used,
        scope_kind,
        inputs_doc,
    } = stop_ctx;
    match stop {
        GoalEvalStop::Eval(e) => handle_eval_error(
            ctx,
            EvalErrorHandleArgs {
                command: "plan-obs",
                canonical_args,
                cache_key: Some(cache_key),
                snap_id: Some(snap_id),
                backends_used,
                inputs_doc,
            },
            e,
        ),
        GoalEvalStop::Undetermined {
            code,
            detail,
            missing_slots,
            limit_info,
        } => {
            let slots = slot_keys_to_missing_slots(ctx.ir, snap_id, &missing_slots);
            let next_actions: Vec<NextAction> = slots
                .iter()
                .map(|m| NextAction::RecordObservation {
                    snapshot: m.snapshot.clone(),
                    subject: m.subject.clone(),
                    field: m.field.clone(),
                    suggested_locations: m.suggested_locations.clone(),
                    reason: format!("observe missing slot `{}.{}`", m.subject, m.field),
                })
                .collect();
            finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "plan-obs",
                    canonical_args,
                    code,
                    detail,
                    backends_used,
                    scope_kind,
                    vacuously_true_empty_fiber: code == UndeterminedCode::EmptyInterpretationFiber,
                    missing_slots: slots,
                    next_actions,
                    inputs_doc,
                    limit_info,
                },
            )
        }
        GoalEvalStop::Fatal(err) => Err(err),
    }
}

pub(crate) fn type_qname_matches(actual: &str, expected: &str) -> bool {
    actual == expected
        || actual.ends_with(&format!(".{expected}"))
        || expected.ends_with(&format!(".{actual}"))
}

/// 2 つの `IrValue` を型正規化込みで比較する（`--observe` 一致判定用）。
pub(crate) fn observed_value_matches(actual: &IrValue, expected: &IrValue) -> bool {
    values_equal(actual, expected)
}
