//! `archsig solve --change <Change> --why-not <assign>`：指定割当に対する制約違反（`fix` / `allow` / `goal` / `invertible` / `invariant`）の特定。
//!
//! 意味論（完全パッチ照会）:
//! - `--why-not` で指定したスロットのみを変更し、未指定スロットはすべて元のスナップショット値（baseline）を維持する。
//! - 未指定 `allow` スロットの baseline が欠測で到達可能性判定に影響する場合は `undetermined`（`unobserved_dependency` + `missing_slots`）を返す。
//! - 自由パラメータが残る場合は単一特殊解での誤った `refuted` を防ぎ、`goal` 等式の連立求解または `undetermined` を返す。

use crate::poly_lower::{expr_to_poly, scalar_from_typed_ir_value};
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, actions_for_undetermined, eval_err_to_ir,
    finalize_compute_outcome, finalize_interrupted, make_resource_limit_finding,
    make_undetermined_finding, slot_keys_to_missing_slots,
};
use crate::solve::SolveRequest;
use crate::solve::finite_repair::collect_fixed_slots;
use crate::solve::finite_repair_helpers::{
    ChangeSlotInfoOutcome, FiniteChangeSlotInfo, FiniteOverlayCheckOutcome, OverlayGoalCheckArgs,
    check_fixed_views_and_goals_on_overlay, collect_change_slot_info,
};
use crate::solve::lower::{
    LoweredConstraint, LoweredSolveProblem, SolveLowerOutcome, lower_solve_problem_for_why_not,
    resolve_entity_tuples,
};
use crate::solve::lower_expr::{TupleEnvArgs, build_tuple_poly_env};
use crate::solve::restore::{eval_poly_expr_at_checked, is_unit_scalar};
use crate::solve::why_not_alg::{
    AlgReachability, WhyNotAlgArgs, check_algebraic_allow_reachability,
};
use crate::solve::why_not_reeval::{
    FpMultiGoalOutcome, NormalizedWhyNotInputs, ReevalCandidateArgs, ReevalOutcome,
    build_established_candidate, build_scalar_env, check_invertibles_on_sample, display_opt_val,
    eval_fp_multi_solution_goals, normalize_why_not_assignments, push_failed_view_findings,
    reevaluate_established_candidate,
};
use archsig_eval::{
    EvalError, InvariantStatus, SlotKey, VerifyEvalOptions, evaluate_invariants, format_ir_value,
    values_equal,
};
use archsig_ir::store::CommandCacheKey;
use archsig_ir::typed_walk::{PolarityMode, collect_free_var_polarities};
use archsig_ir::{
    ApplicabilityCheck, BackendKind, EvidenceDoc, Finding, FindingCode, FindingKind, IrChange,
    IrError, IrRat, IrResult, IrValue, MissingSlot, NextAction, ProofScopeKind, ResourceLimitInfo,
    ResponseEnvelope, Severity, SnapshotOverlay, UndeterminedCode, Verdict, WireJson,
    format_typed_expr_surface,
};
use archsig_shigure::ir::term::ScalarLit;
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// 構文解析・重複検証済みの `--why-not` 割当中間表現。
#[derive(Clone, Debug)]
pub struct ParsedWhyNotAssignment {
    pub subject: String,
    pub field: String,
    pub value_expr: archsig_lang::ast::archmap::ValueExpr,
    pub raw_repr: String,
}

/// `--why-not <subject>.<field>=<value>` 引数列を構文解析し、重複スロットを拒否する。
pub fn parse_why_not_assignments(raws: &[String]) -> IrResult<Vec<ParsedWhyNotAssignment>> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::with_capacity(raws.len());
    for raw in raws {
        let (lhs, val_raw) = raw.split_once('=').ok_or_else(|| {
            IrError::usage(
                "invalid_why_not",
                format!("`--why-not` expects <subject>.<field>=<value>, got `{raw}`"),
            )
        })?;
        let (subj, field) = lhs.trim().split_once('.').ok_or_else(|| {
            IrError::usage(
                "invalid_why_not",
                format!("`--why-not` expects <subject>.<field>=<value>, got `{raw}`"),
            )
        })?;
        let subj = subj.trim();
        let field = field.trim();
        if subj.is_empty() || field.is_empty() || field.contains('.') {
            return Err(IrError::usage(
                "invalid_why_not",
                format!("invalid slot `{lhs}` in `--why-not`; expected `<subject>.<field>`"),
            ));
        }
        if !seen.insert((subj.to_owned(), field.to_owned())) {
            return Err(IrError::usage(
                "duplicate_why_not_slot",
                format!("duplicate `--why-not` assignment for `{subj}.{field}`"),
            ));
        }
        let value_expr = archsig_lang::parser::parse_value_expr_str(val_raw.trim())?;
        let raw_repr = format!("{subj}.{field}={}", val_raw.trim());
        out.push(ParsedWhyNotAssignment {
            subject: subj.to_owned(),
            field: field.to_owned(),
            value_expr,
            raw_repr,
        });
    }
    Ok(out)
}

/// 解析済み `--why-not` 割当列を対象スナップショットとスキーマ上で型検査し `WhyNotAssignment` 列へ変換する。
pub fn typecheck_why_not_assignments(
    parsed: &[ParsedWhyNotAssignment],
    snap_opt: Option<&str>,
    ir: &archsig_ir::UnifiedIr,
    catalog: &archsig_lang::check::schema::CheckedSchemaCatalog,
) -> IrResult<Vec<crate::WhyNotAssignment>> {
    let snap_id = crate::resolve_target_snapshot_for_ir(ir, snap_opt)?;
    let snap = ir.object_model.snapshots.get(&snap_id).ok_or_else(|| {
        IrError::invalid("unknown_snapshot", format!("unknown snapshot `{snap_id}`"))
    })?;

    let snapshot_subjects: BTreeMap<String, String> = snap
        .subjects
        .iter()
        .map(|(k, s)| (k.clone(), s.type_qname.clone()))
        .collect();
    let subject_owners: BTreeMap<String, Option<String>> = snap
        .subjects
        .iter()
        .map(|(k, s)| (k.clone(), s.owned_by.clone()))
        .collect();
    struct IrSnapshotsLookup<'a>(&'a BTreeMap<String, archsig_ir::IrSnapshot>);
    impl archsig_lang::check::value_type::SnapshotSubjectLookup for IrSnapshotsLookup<'_> {
        fn subject_type(&self, snap: &str, subj: &str) -> Option<&str> {
            self.0
                .get(snap)
                .and_then(|s| s.subjects.get(subj))
                .map(|s| s.type_qname.as_str())
        }

        fn subject_owner(&self, snap: &str, subj: &str) -> Option<&str> {
            self.0
                .get(snap)
                .and_then(|s| s.subjects.get(subj))
                .and_then(|s| s.owned_by.as_deref())
        }
    }
    let all_snapshots = IrSnapshotsLookup(&ir.object_model.snapshots);
    let empty_branch_params = HashMap::new();
    let vctx = archsig_lang::check::value_type::ValueTypeCtx {
        snapshot_id: Some(&snap_id),
        using_schemas: &snap.using_schemas,
        catalog,
        snapshot_subjects: &snapshot_subjects,
        all_snapshots: &all_snapshots,
        branch_params: &empty_branch_params,
        subject_owners: &subject_owners,
        expected_owner_subject: None,
    };

    let mut out = Vec::with_capacity(parsed.len());
    for item in parsed {
        let subj_id = &item.subject;
        let field_name = &item.field;
        let subj = snap.subjects.get(subj_id).ok_or_else(|| {
            IrError::invalid(
                "unknown_subject",
                format!("unknown subject `{subj_id}` in snapshot `{snap_id}`"),
            )
        })?;
        let field_ty = subj
            .fields
            .get(field_name)
            .map(|fs| match fs {
                archsig_ir::FieldState::Known { ty, .. }
                | archsig_ir::FieldState::Missing { ty } => ty.clone(),
            })
            .or_else(|| {
                catalog
                    .entities
                    .get(&subj.type_qname)
                    .and_then(|e| {
                        e.fields
                            .iter()
                            .find(|f| &f.name == field_name)
                            .map(|f| f.ty.clone())
                    })
                    .or_else(|| {
                        catalog.arrows.get(&subj.type_qname).and_then(|a| {
                            a.fields
                                .iter()
                                .find(|f| &f.name == field_name)
                                .map(|f| f.ty.clone())
                        })
                    })
            })
            .ok_or_else(|| {
                IrError::invalid(
                    "unknown_field",
                    format!(
                        "unknown field `{field_name}` on `{}` (`{subj_id}`)",
                        subj.type_qname
                    ),
                )
            })?;
        let value = archsig_lang::check::value_type::check_value_expr(
            &item.value_expr,
            &field_ty,
            &vctx,
            &[],
        )?
        .map(|v| v.resolve_self_snap(&snap_id).into_owned());
        out.push(crate::WhyNotAssignment {
            subject: subj_id.clone(),
            field: field_name.clone(),
            value,
            raw_repr: item.raw_repr.clone(),
        });
    }
    Ok(out)
}

struct WhyNotCtx<'a> {
    ctx: &'a CompileCtx<'a>,
    snap_id: &'a str,
    snap: &'a archsig_ir::IrSnapshot,
    ch: &'a IrChange,
    canon: &'a str,
    req: &'a SolveRequest,
    inputs_doc: WireJson,
    is_alg: bool,
    scalar_param_names: BTreeSet<&'a str>,
    param_dependent_goals: BTreeSet<String>,
    param_dependent_goal_indices: BTreeSet<usize>,
}

struct WhyNotState {
    backends: Vec<BackendKind>,
    violation_findings: Vec<Finding>,
    undet_findings: Vec<Finding>,
    missing_all: BTreeSet<SlotKey>,
    next_actions: Vec<NextAction>,
    app_checks: Vec<ApplicabilityCheck>,
    extra_scalar_env: BTreeMap<String, IrValue>,
    witness_param_lits: Option<BTreeMap<String, ScalarLit>>,
    alg_params_unique: bool,
    alg_fp_solutions: Option<Vec<BTreeMap<String, ScalarLit>>>,
    alg_undetermined: bool,
    joint_goal_decided: bool,
    lowered_prob: Option<LoweredSolveProblem>,
    effective_invertibles: Vec<LoweredConstraint>,
    slot_info_opt: Option<Box<FiniteChangeSlotInfo>>,
    fixed_slots_set: BTreeSet<(String, String)>,
    eff_targets: Vec<String>,
}

type EarlyReturn = (ResponseEnvelope, EvidenceDoc);
type BoxedEarlyReturn = Box<IrResult<EarlyReturn>>;

impl WhyNotCtx<'_> {
    fn interrupted(
        &self,
        backends: Vec<BackendKind>,
        signal: archsig_common::control::Signal,
        detail: String,
    ) -> IrResult<EarlyReturn> {
        finalize_interrupted(
            self.ctx,
            "solve",
            self.canon,
            signal,
            detail,
            backends,
            self.inputs_doc.clone(),
        )
    }
}

enum StageStep {
    Continue,
    Done(BoxedEarlyReturn),
}

impl StageStep {
    fn done(res: IrResult<EarlyReturn>) -> Self {
        Self::Done(Box::new(res))
    }
}

pub(crate) fn run_solve_why_not(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    ch: &IrChange,
    canon: &str,
    cache_key: Option<&CommandCacheKey>,
    req: &SolveRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let crate::solve::SolveMode::WhyNot { assignments } = &req.mode else {
        return Err(IrError::usage(
            "invalid_mode",
            "expected `--why-not` solve mode",
        ));
    };
    let inputs_doc = WireJson::obj([
        ("change", WireJson::Str(ch.qname.clone())),
        ("snapshot", WireJson::Str(snap_id.to_owned())),
        (
            "why_not",
            WireJson::Arr(
                assignments
                    .iter()
                    .map(|a| WireJson::Str(a.raw_repr.clone()))
                    .collect(),
            ),
        ),
    ]);

    let snap = ctx.ir.object_model.snapshots.get(snap_id).ok_or_else(|| {
        IrError::invalid("unknown_snapshot", format!("unknown snapshot `{snap_id}`"))
    })?;

    let inputs = normalize_why_not_assignments(snap_id, snap, assignments)?;
    let is_alg = crate::solve::needs_algebraic_solver(ch);
    let mut backends = vec![BackendKind::BasicEval];
    if is_alg {
        backends.push(BackendKind::ShigureSolve);
    }

    let scalar_param_names: BTreeSet<&str> = ch
        .params
        .iter()
        .filter(|(_, ty)| {
            !matches!(
                ty,
                archsig_lang::check::schema::ResolvedType::Entity(_)
                    | archsig_lang::check::schema::ResolvedType::Arrow(_)
                    | archsig_lang::check::schema::ResolvedType::Ref(_)
                    | archsig_lang::check::schema::ResolvedType::Owned { .. }
            )
        })
        .map(|(n, _)| n.as_str())
        .collect();
    let mut param_dependent_goals: BTreeSet<String> = BTreeSet::new();
    let mut param_dependent_goal_indices: BTreeSet<usize> = BTreeSet::new();
    for (gi, g) in ch.goal_exprs.iter().enumerate() {
        let fvs =
            collect_free_var_polarities(g, &ctx.ir.visibility_cover.views, PolarityMode::Logical);
        if fvs.keys().any(|v| scalar_param_names.contains(v.as_str())) {
            param_dependent_goals.insert(format_typed_expr_surface(g));
            param_dependent_goal_indices.insert(gi);
        }
    }

    let mut wctx = WhyNotCtx {
        ctx,
        snap_id,
        snap,
        ch,
        canon,
        req,
        inputs_doc,
        is_alg,
        scalar_param_names,
        param_dependent_goals,
        param_dependent_goal_indices,
    };
    let mut state = WhyNotState {
        backends,
        violation_findings: Vec::new(),
        undet_findings: Vec::new(),
        missing_all: BTreeSet::new(),
        next_actions: Vec::new(),
        app_checks: Vec::new(),
        extra_scalar_env: BTreeMap::new(),
        witness_param_lits: None,
        alg_params_unique: true,
        alg_fp_solutions: None,
        alg_undetermined: false,
        joint_goal_decided: false,
        lowered_prob: None,
        effective_invertibles: Vec::new(),
        slot_info_opt: None,
        fixed_slots_set: BTreeSet::new(),
        eff_targets: Vec::new(),
    };

    if let StageStep::Done(early) =
        collect_slot_info_and_check_fix_allow(&wctx, &inputs, &mut state)
    {
        return *early;
    }
    let when_tuples_vec: Option<Vec<BTreeMap<String, IrValue>>> = state
        .slot_info_opt
        .as_ref()
        .and_then(|info| info.when_active_tuples.clone());
    let when_tuples: Option<&[BTreeMap<String, IrValue>]> = match &state.slot_info_opt {
        Some(_) => when_tuples_vec.as_deref(),
        None => Some(&[][..]),
    };

    if let StageStep::Done(early) = evaluate_algebraic_reachability(
        &mut wctx,
        &inputs,
        &state.fixed_slots_set.clone(),
        when_tuples,
        &mut state,
    ) {
        return *early;
    }
    let slot_info_ref = state.slot_info_opt.clone();
    if let StageStep::Done(early) = evaluate_fixed_views_and_goals(
        &wctx,
        &inputs.overlay,
        slot_info_ref.as_deref(),
        when_tuples,
        &mut state,
    ) {
        return *early;
    }

    state.eff_targets = match (
        state
            .slot_info_opt
            .as_ref()
            .map(|i| i.effective_targets.clone()),
        state
            .lowered_prob
            .as_ref()
            .map(|p| p.active_targets.clone()),
    ) {
        (Some(t), _) | (None, Some(t)) => t,
        (None, None) => crate::solve::finite_repair_helpers::collect_effective_targets_in_module(
            ctx.ir,
            ch,
            &req.targets,
            req.law_module.as_deref(),
        )
        .map_err(eval_err_to_ir)?,
    };
    let eff_targets_tmp = state.eff_targets.clone();
    if let StageStep::Done(early) =
        evaluate_required_invariants(&wctx, inputs.overlay.clone(), &eff_targets_tmp, &mut state)
    {
        return *early;
    }

    resolve_verdict_and_independent_reeval(&wctx, cache_key, &inputs, state)
}

fn collect_slot_info_and_check_fix_allow(
    wctx: &WhyNotCtx<'_>,
    inputs: &NormalizedWhyNotInputs,
    state: &mut WhyNotState,
) -> StageStep {
    let ctx = wctx.ctx;
    let slot_info_opt = match collect_change_slot_info(
        ctx.ir,
        wctx.snap_id,
        wctx.ch,
        &wctx.req.targets,
        &wctx.req.bindings,
        !wctx.is_alg,
        Some(ctx.control),
    ) {
        Ok(ChangeSlotInfoOutcome::Ready(info)) => Some(info),
        Ok(ChangeSlotInfoOutcome::Undetermined {
            code,
            detail,
            missing_slots,
        }) => {
            if code == UndeterminedCode::UnobservedDependency {
                state.missing_all.extend(missing_slots.iter().cloned());
                let ms = slot_keys_to_missing_slots(ctx.ir, wctx.snap_id, &missing_slots);
                state.undet_findings.push(make_undetermined_finding(
                    "f_whynot_when_undet",
                    code,
                    detail.clone(),
                    detail,
                    &ms,
                ));
            } else {
                state.undet_findings.push(make_undetermined_finding(
                    "f_whynot_app",
                    code,
                    detail.clone(),
                    detail,
                    &[],
                ));
            }
            None
        }
        Err(EvalError::Interrupted { signal, detail }) => {
            return StageStep::done(wctx.interrupted(state.backends.clone(), signal, detail));
        }
        Err(EvalError::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
            ..
        }) => {
            state.missing_all.extend(missing_slots.iter().cloned());
            let ms = slot_keys_to_missing_slots(ctx.ir, wctx.snap_id, &missing_slots);
            let f = build_whynot_undet_finding(
                &mut state.next_actions,
                "f_whynot_slot_undet",
                code,
                limit_info.as_ref(),
                detail,
                &ms,
            );
            state.undet_findings.push(f);
            None
        }
        Err(e) => return StageStep::done(Err(eval_err_to_ir(e))),
    };
    state.app_checks.push(ApplicabilityCheck {
        name: "when_guard_applicable".to_owned(),
        passed: slot_info_opt.is_some(),
        detail: if slot_info_opt.is_some() {
            format!(
                "change `{}` when-guard and slot domain applicable",
                wctx.ch.qname
            )
        } else {
            format!(
                "change `{}` when-guard or slot domain not applicable",
                wctx.ch.qname
            )
        },
    });

    let fixed_slots_set = slot_info_opt
        .as_ref()
        .map(|info| info.fixed_slots.clone())
        .unwrap_or_else(|| collect_fixed_slots(wctx.snap, wctx.ch));

    for (i, a) in inputs.norm_assigns.iter().enumerate() {
        let key = (a.subject.clone(), a.field.clone());
        if fixed_slots_set.contains(&key) {
            if a.changed_from_baseline {
                let msg = format!(
                    "`{}` modifies `fix` field `{}.{}` to {}",
                    wctx.ch.qname,
                    a.subject,
                    a.field,
                    display_opt_val(a.value.as_ref())
                );
                state.violation_findings.push(Finding {
                    id: format!("f_whynot_fix_fld_{i}"),
                    kind: FindingKind::Violation,
                    severity: Severity::Blocking,
                    code: FindingCode::Domain(archsig_ir::DomainFindingCode::WhyNotFixViolated),
                    title: msg.clone(),
                    detail: archsig_ir::finding_detail::why_not_fix_detail(
                        "field",
                        format!("{}.{}", a.subject, a.field),
                        msg,
                    ),
                    locations: Vec::new(),
                });
            }
            continue;
        }
        if !wctx.is_alg
            && let Some(info) = &slot_info_opt
        {
            if let Some(allowed) = info.allow_domains.get(&key) {
                let in_range = a
                    .value
                    .as_ref()
                    .is_some_and(|v| allowed.iter().any(|av| values_equal(av, v)));
                if !in_range {
                    let allowed_strs: Vec<String> = allowed.iter().map(format_ir_value).collect();
                    let assigned_s = display_opt_val(a.value.as_ref());
                    let msg = format!(
                        "assignment `{}.{}` = {} is outside finite `allow` domain [{}]",
                        a.subject,
                        a.field,
                        assigned_s,
                        allowed_strs.join(", ")
                    );
                    state.violation_findings.push(Finding {
                        id: format!("f_whynot_allow_range_{i}"),
                        kind: FindingKind::Obstruction,
                        severity: Severity::Blocking,
                        code: FindingCode::Domain(
                            archsig_ir::DomainFindingCode::WhyNotAllowOutOfScope,
                        ),
                        title: msg.clone(),
                        detail: archsig_ir::finding_detail::why_not_allow_detail(
                            "value_out_of_range",
                            &a.subject,
                            &a.field,
                            assigned_s,
                            Some(allowed_strs),
                            msg,
                        ),
                        locations: Vec::new(),
                    });
                }
            } else if a.changed_from_baseline {
                let assigned_s = display_opt_val(a.value.as_ref());
                let msg = format!(
                    "slot `{}.{}` (={}) is not permitted by any active `allow` clause in `{}`",
                    a.subject, a.field, assigned_s, wctx.ch.qname
                );
                state.violation_findings.push(Finding {
                    id: format!("f_whynot_allow_slot_{i}"),
                    kind: FindingKind::Obstruction,
                    severity: Severity::Blocking,
                    code: FindingCode::Domain(archsig_ir::DomainFindingCode::WhyNotAllowOutOfScope),
                    title: msg.clone(),
                    detail: archsig_ir::finding_detail::why_not_allow_detail(
                        "slot_not_allowed",
                        &a.subject,
                        &a.field,
                        assigned_s,
                        None,
                        msg,
                    ),
                    locations: Vec::new(),
                });
            }
        }
    }

    state.slot_info_opt = slot_info_opt;
    state.fixed_slots_set = fixed_slots_set;
    StageStep::Continue
}

fn evaluate_algebraic_reachability(
    wctx: &mut WhyNotCtx<'_>,
    inputs: &NormalizedWhyNotInputs,
    fixed_slots_set: &BTreeSet<(String, String)>,
    when_tuples: Option<&[BTreeMap<String, IrValue>]>,
    state: &mut WhyNotState,
) -> StageStep {
    if !wctx.is_alg {
        return StageStep::Continue;
    }
    let ctx = wctx.ctx;
    match lower_solve_problem_for_why_not(
        ctx.ir,
        &crate::solve::lower::SolveLowerRequest {
            snap_id: wctx.snap_id,
            ch: wctx.ch,
            targets: &wctx.req.targets,
            law_module: wctx.req.law_module.as_deref(),
            explicit_bindings: &wctx.req.bindings,
            freeze_slots: &[],
            control: ctx.control,
        },
        &wctx.param_dependent_goal_indices,
    ) {
        Ok(SolveLowerOutcome::Ready(prob)) => {
            let search_set: BTreeSet<&str> = prob.search_vars.iter().map(String::as_str).collect();
            for (gi, g) in wctx.ch.goal_exprs.iter().enumerate() {
                let fvs = collect_free_var_polarities(
                    g,
                    &ctx.ir.visibility_cover.views,
                    PolarityMode::Logical,
                );
                if fvs.keys().any(|v| search_set.contains(v.as_str())) {
                    wctx.param_dependent_goals
                        .insert(format_typed_expr_surface(g));
                    wctx.param_dependent_goal_indices.insert(gi);
                }
            }
            let param_goal_expr_summary: String = wctx
                .param_dependent_goal_indices
                .iter()
                .filter_map(|&gi| wctx.ch.goal_exprs.get(gi))
                .map(format_typed_expr_surface)
                .collect::<Vec<_>>()
                .join(" && ");
            for (i, a) in inputs.norm_assigns.iter().enumerate() {
                if fixed_slots_set.contains(&(a.subject.clone(), a.field.clone())) {
                    continue;
                }
                let matching_slot = prob
                    .allow_slots
                    .iter()
                    .find(|s| s.subject_id == a.subject && s.field_name == a.field);
                if matching_slot.is_none() && a.changed_from_baseline {
                    let assigned_s = display_opt_val(a.value.as_ref());
                    let msg = format!(
                        "slot `{}.{}` (={}) is not permitted by any active `allow` clause in `{}`",
                        a.subject, a.field, assigned_s, wctx.ch.qname
                    );
                    state.violation_findings.push(Finding {
                        id: format!("f_whynot_alg_slot_{i}"),
                        kind: FindingKind::Obstruction,
                        severity: Severity::Blocking,
                        code: FindingCode::Domain(
                            archsig_ir::DomainFindingCode::WhyNotAllowOutOfScope,
                        ),
                        title: msg.clone(),
                        detail: archsig_ir::finding_detail::why_not_allow_detail(
                            "slot_not_allowed",
                            &a.subject,
                            &a.field,
                            assigned_s,
                            None,
                            msg,
                        ),
                        locations: Vec::new(),
                    });
                }
            }

            match check_algebraic_allow_reachability(
                ctx,
                WhyNotAlgArgs {
                    ch: wctx.ch,
                    prob: &prob,
                    assign_map: &inputs.assign_map,
                    param_dependent_goal_indices: &wctx.param_dependent_goal_indices,
                    param_goal_expr_summary: &param_goal_expr_summary,
                    when_tuples,
                },
            ) {
                AlgReachability::Reachable(sol) => {
                    state.alg_params_unique = sol.is_unique;
                    state.alg_fp_solutions = sol.fp_solutions;
                    state.effective_invertibles = sol.invertibles;
                    state.extra_scalar_env = match build_scalar_env(wctx.ch, &sol.sample_params) {
                        Ok(env) => env,
                        Err(e) => return StageStep::done(Err(eval_err_to_ir(e))),
                    };
                    match check_invertibles_on_sample(
                        ctx,
                        &state.effective_invertibles,
                        &sol.sample_params,
                        &prob.domain,
                        state.alg_params_unique,
                        &mut state.violation_findings,
                        &mut state.undet_findings,
                    ) {
                        Ok(true) => state.alg_undetermined = true,
                        Ok(false) => {}
                        Err((signal, detail)) => {
                            return StageStep::done(finalize_interrupted(
                                ctx,
                                "solve",
                                wctx.canon,
                                signal,
                                detail,
                                state.backends.clone(),
                                wctx.inputs_doc.clone(),
                            ));
                        }
                    }
                    state.witness_param_lits = Some(sol.sample_params);
                }
                AlgReachability::JointGoalUnsat {
                    goal_kind,
                    expression,
                    detail,
                } => {
                    state.joint_goal_decided = true;
                    state.violation_findings.push(Finding {
                        id: format!("f_whynot_joint_{goal_kind}"),
                        kind: FindingKind::Obstruction,
                        severity: Severity::Blocking,
                        code: FindingCode::Domain(
                            archsig_ir::DomainFindingCode::WhyNotGoalViolated,
                        ),
                        title: detail.clone(),
                        detail: archsig_ir::finding_detail::why_not_goal_detail(
                            goal_kind, expression, detail,
                        ),
                        locations: Vec::new(),
                    });
                }
                AlgReachability::Unreachable(cause) => {
                    let (subj, field, assigned) = cause.blamed_slot.unwrap_or_else(|| {
                        let rep = inputs
                            .norm_assigns
                            .iter()
                            .find(|a| {
                                prob.allow_slots
                                    .iter()
                                    .any(|s| s.subject_id == a.subject && s.field_name == a.field)
                            })
                            .unwrap_or(&inputs.norm_assigns[0]);
                        (
                            rep.subject.clone(),
                            rep.field.clone(),
                            display_opt_val(rep.value.as_ref()),
                        )
                    });
                    state.violation_findings.push(Finding {
                        id: "f_whynot_alg_unreach".to_owned(),
                        kind: FindingKind::Obstruction,
                        severity: Severity::Blocking,
                        code: FindingCode::Domain(
                            archsig_ir::DomainFindingCode::WhyNotAllowOutOfScope,
                        ),
                        title: cause.detail.clone(),
                        detail: archsig_ir::finding_detail::why_not_allow_detail_with_pinned(
                            "algebraic_allow_unreachable",
                            &subj,
                            &field,
                            assigned,
                            None,
                            &cause.pinned_unspecified_slots,
                            cause.detail,
                        ),
                        locations: Vec::new(),
                    });
                    if let Err(err) = check_overlay_only_invertibles(
                        wctx,
                        &prob,
                        inputs,
                        when_tuples,
                        &mut state.violation_findings,
                    ) {
                        match err {
                            crate::poly_lower::PolyLowerError::Cancelled { signal, detail } => {
                                return StageStep::done(wctx.interrupted(
                                    state.backends.clone(),
                                    signal,
                                    detail,
                                ));
                            }
                            crate::poly_lower::PolyLowerError::ResourceLimitExceeded {
                                info,
                                detail,
                            } => {
                                state.alg_undetermined = true;
                                let f = build_whynot_undet_finding(
                                    &mut state.next_actions,
                                    "f_whynot_inv_limit",
                                    UndeterminedCode::ResourceLimitExceeded,
                                    Some(&info),
                                    detail,
                                    &[],
                                );
                                state.undet_findings.push(f);
                            }
                            _ => {}
                        }
                    }
                }
                AlgReachability::Undetermined {
                    code,
                    limit_info,
                    detail,
                    missing_slots,
                } => {
                    state.alg_undetermined = true;
                    let missing_set: BTreeSet<SlotKey> = missing_slots.iter().cloned().collect();
                    state.missing_all.extend(missing_set.iter().cloned());
                    let ms = slot_keys_to_missing_slots(ctx.ir, wctx.snap_id, &missing_set);
                    let f = build_whynot_undet_finding(
                        &mut state.next_actions,
                        "f_whynot_alg_undet",
                        code,
                        limit_info.as_ref(),
                        detail,
                        &ms,
                    );
                    state.undet_findings.push(f);
                }
                AlgReachability::Interrupted { signal, detail } => {
                    return StageStep::done(wctx.interrupted(
                        state.backends.clone(),
                        signal,
                        detail,
                    ));
                }
            }
            state.lowered_prob = Some(*prob);
        }
        Ok(SolveLowerOutcome::Interrupted { signal, detail }) => {
            return StageStep::done(wctx.interrupted(state.backends.clone(), signal, detail));
        }
        Ok(SolveLowerOutcome::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
            ..
        }) => {
            state.alg_undetermined = true;
            state.missing_all.extend(missing_slots.iter().cloned());
            let ms = slot_keys_to_missing_slots(ctx.ir, wctx.snap_id, &missing_slots);
            let f = build_whynot_undet_finding(
                &mut state.next_actions,
                "f_whynot_alg_lower_undet",
                code,
                limit_info.as_ref(),
                detail,
                &ms,
            );
            state.undet_findings.push(f);
        }
        Err(e) => return StageStep::done(Err(e)),
    }
    state.app_checks.push(ApplicabilityCheck {
        name: "algebraic_allow_reachability".to_owned(),
        passed: !state.alg_undetermined,
        detail: if state.alg_undetermined {
            format!(
                "algebraic allow reachability undetermined for `{}`",
                wctx.ch.qname
            )
        } else {
            format!(
                "algebraic allow reachability decided for `{}`",
                wctx.ch.qname
            )
        },
    });
    StageStep::Continue
}

/// `allow` が到達不能であっても、探索パラメータに依存せずターゲットオーバーレイ上で直接定数評価できる
/// `invertible` 制約（例: `invertible e.even_x'`）の単元違反を短絡せず検出する。
fn check_overlay_only_invertibles(
    wctx: &WhyNotCtx<'_>,
    prob: &LoweredSolveProblem,
    inputs: &NormalizedWhyNotInputs,
    when_tuples: Option<&[BTreeMap<String, IrValue>]>,
    violation_findings: &mut Vec<Finding>,
) -> Result<(), crate::poly_lower::PolyLowerError> {
    if wctx.ch.invertible_exprs.is_empty() {
        return Ok(());
    }
    let tuples: Vec<BTreeMap<String, String>> = match when_tuples {
        Some(ts) => ts
            .iter()
            .map(|m| {
                m.iter()
                    .filter_map(|(k, v)| match v {
                        IrValue::SubjectRef { subject, .. } => Some((k.clone(), subject.clone())),
                        _ => None,
                    })
                    .collect()
            })
            .collect(),
        None => {
            let entity_params: Vec<(String, archsig_lang::check::schema::ResolvedType)> = wctx
                .ch
                .params
                .iter()
                .filter(|(_, ty)| ty.target_qname().is_some())
                .cloned()
                .collect();
            match resolve_entity_tuples(
                wctx.snap_id,
                wctx.snap,
                &entity_params,
                &prob.explicit_bindings,
                wctx.ctx.ir.limits.max_enum_points,
            ) {
                Ok(t) => t,
                Err(_) => return Ok(()),
            }
        }
    };
    let mut post_overrides: BTreeMap<(String, String), archsig_shigure::ir::term::PolyExpr> =
        BTreeMap::new();
    for ((subj, field), opt_val) in &inputs.assign_map {
        let Some(val) = opt_val else {
            post_overrides.insert(
                (subj.clone(), field.clone()),
                archsig_shigure::ir::term::PolyExpr::unobserved(format!("{subj}.{field}"), None),
            );
            continue;
        };
        let fty = wctx
            .snap
            .subjects
            .get(subj)
            .and_then(|s| s.fields.get(field))
            .map(|fs| match fs {
                archsig_ir::FieldState::Known { ty, .. }
                | archsig_ir::FieldState::Missing { ty } => ty,
            });
        if let Some(lit) = fty.and_then(|ty| scalar_from_typed_ir_value(val, ty, &prob.domain)) {
            post_overrides.insert(
                (subj.clone(), field.clone()),
                archsig_shigure::ir::term::PolyExpr::constant(lit),
            );
        }
    }
    let empty_args = BTreeMap::new();
    let empty_params: BTreeMap<String, ScalarLit> = BTreeMap::new();
    let max_bits = wctx.ctx.ir.limits.max_bigint_bits;
    for (ti, tup) in tuples.iter().enumerate() {
        let env = build_tuple_poly_env(TupleEnvArgs {
            ir: wctx.ctx.ir,
            snap_id: wctx.snap_id,
            snap: wctx.snap,
            domain: &prob.domain,
            tup,
            arg_vars: &empty_args,
            post_overrides: &post_overrides,
            separate_pre_post: true,
        });
        for (ii, iexpr) in wctx.ch.invertible_exprs.iter().enumerate() {
            let poly = match expr_to_poly(iexpr, &env, 0) {
                Ok(p) => p,
                Err(e @ crate::poly_lower::PolyLowerError::Cancelled { .. })
                | Err(e @ crate::poly_lower::PolyLowerError::ResourceLimitExceeded { .. }) => {
                    return Err(e);
                }
                Err(_) => continue,
            };
            if let Ok(val) = eval_poly_expr_at_checked(
                &poly,
                &empty_params,
                &prob.domain,
                max_bits,
                wctx.ctx.control,
            ) && !is_unit_scalar(&val, &prob.domain)
            {
                let label = format!("invertible_{ii}_t{ti}");
                let expr_s = format_typed_expr_surface(iexpr);
                let dom_s = match &prob.domain {
                    archsig_shigure::ir::term::CoeffDomain::Z => "Z".to_owned(),
                    archsig_shigure::ir::term::CoeffDomain::Q => "Q".to_owned(),
                    archsig_shigure::ir::term::CoeffDomain::Fp(p) => format!("Fp({p})"),
                };
                let msg = format!(
                    "`invertible` clause `{label}` ({expr_s}) evaluates to non-unit `{val}` in {dom_s}"
                );
                violation_findings.push(Finding {
                    id: format!("f_whynot_inv_overlay_{ii}_t{ti}"),
                    kind: FindingKind::Obstruction,
                    severity: Severity::Blocking,
                    code: FindingCode::Domain(archsig_ir::DomainFindingCode::WhyNotGoalViolated),
                    title: msg.clone(),
                    detail: archsig_ir::finding_detail::why_not_goal_detail(
                        "invertible",
                        expr_s,
                        msg,
                    ),
                    locations: Vec::new(),
                });
            }
        }
    }
    Ok(())
}

fn evaluate_fixed_views_and_goals(
    wctx: &WhyNotCtx<'_>,
    overlay: &SnapshotOverlay,
    _slot_info_opt: Option<&FiniteChangeSlotInfo>,
    when_tuples: Option<&[BTreeMap<String, IrValue>]>,
    state: &mut WhyNotState,
) -> StageStep {
    let ctx = wctx.ctx;
    let mut goal_undetermined = false;
    let mut goals_skipped_missing_env = false;

    // Fp で複数解がある場合は、全解に対して `goal` を検査し 1 つでも全 goal を満たす witness があればそれを採用する。
    let multi_fp_handled = if let Some(fp_sols) = &state.alg_fp_solutions
        && fp_sols.len() > 1
        && !wctx.param_dependent_goals.is_empty()
    {
        match eval_fp_multi_solution_goals(
            ctx,
            wctx.snap_id,
            wctx.ch,
            wctx.req,
            overlay,
            when_tuples,
            fp_sols,
        ) {
            Ok(FpMultiGoalOutcome::Matched {
                witness_lits,
                scalar_env,
                failed_views,
            }) => {
                state.witness_param_lits = Some(witness_lits);
                state.extra_scalar_env = scalar_env;
                push_failed_view_findings(&mut state.violation_findings, failed_views);
            }
            Ok(FpMultiGoalOutcome::Undetermined {
                code,
                limit_info,
                detail,
                missing_slots,
            }) => {
                goal_undetermined = true;
                state.missing_all.extend(missing_slots.iter().cloned());
                let ms = slot_keys_to_missing_slots(ctx.ir, wctx.snap_id, &missing_slots);
                let f = build_whynot_undet_finding(
                    &mut state.next_actions,
                    "f_whynot_goal_undet",
                    code,
                    limit_info.as_ref(),
                    detail,
                    &ms,
                );
                state.undet_findings.push(f);
            }
            Ok(FpMultiGoalOutcome::Interrupted { signal, detail }) => {
                return StageStep::done(wctx.interrupted(state.backends.clone(), signal, detail));
            }
            Ok(FpMultiGoalOutcome::AllFailed {
                failed_views,
                failed_goals,
            }) => {
                push_failed_view_findings(&mut state.violation_findings, failed_views);
                for (i, gexpr) in failed_goals.into_iter().enumerate() {
                    let msg = format!(
                        "assignment violates `goal` condition `{gexpr}` across all Fp allow solutions"
                    );
                    state.violation_findings.push(Finding {
                        id: format!("f_whynot_goal_{i}"),
                        kind: FindingKind::Violation,
                        severity: Severity::Blocking,
                        code: FindingCode::Domain(
                            archsig_ir::DomainFindingCode::WhyNotGoalViolated,
                        ),
                        title: msg.clone(),
                        detail: archsig_ir::finding_detail::why_not_goal_detail("goal", gexpr, msg),
                        locations: Vec::new(),
                    });
                }
            }
            Err(e) => return StageStep::done(Err(e)),
        }
        true
    } else {
        false
    };

    if !multi_fp_handled {
        // `allow` 未到達・未決等で探索パラメータ値が無い場合、パラメータ参照 goal で unbound variable エラーを
        // 起こさないよう、パラメータ非依存 goal と `fix` view のみを検査する。
        let missing_search_env = wctx
            .scalar_param_names
            .iter()
            .any(|v| !state.extra_scalar_env.contains_key(*v))
            || state.lowered_prob.as_ref().is_some_and(|p| {
                p.search_vars
                    .iter()
                    .any(|v| !state.extra_scalar_env.contains_key(v))
            });
        let filtered_ch_storage;
        let eval_ch = if missing_search_env && !wctx.param_dependent_goals.is_empty() {
            if !state.joint_goal_decided {
                goals_skipped_missing_env = true;
            }
            if !wctx.is_alg {
                // F-4: 非代数 change の離散スカラー引数参照 goal は黙殺せず Undetermined を積む。
                goal_undetermined = true;
                let msg = format!(
                    "parameter-dependent `goal` in non-algebraic change `{}` cannot be evaluated without scalar parameter bindings",
                    wctx.ch.qname
                );
                state.undet_findings.push(make_undetermined_finding(
                    "f_whynot_goal_unbound_param",
                    UndeterminedCode::ApplicabilityConditionNotMet,
                    msg.clone(),
                    msg,
                    &[],
                ));
            }
            let mut cloned = wctx.ch.clone();
            cloned.goal_exprs.retain(|g| {
                !wctx
                    .param_dependent_goals
                    .contains(&format_typed_expr_surface(g))
            });
            filtered_ch_storage = cloned;
            &filtered_ch_storage
        } else {
            wctx.ch
        };
        match check_fixed_views_and_goals_on_overlay(OverlayGoalCheckArgs {
            ir: ctx.ir,
            snap_id: wctx.snap_id,
            ch: eval_ch,
            bindings: &wctx.req.bindings,
            overlay,
            when_active_tuples: when_tuples,
            extra_scalar_env: &state.extra_scalar_env,
            control: Some(ctx.control),
        }) {
            Ok(FiniteOverlayCheckOutcome::Ready {
                failed_views,
                failed_goals,
            }) => {
                push_failed_view_findings(&mut state.violation_findings, failed_views);
                for (i, gexpr) in failed_goals.into_iter().enumerate() {
                    if wctx.is_alg
                        && !state.alg_params_unique
                        && wctx.param_dependent_goals.contains(&gexpr)
                    {
                        // S-1: 自由パラメータが残る場合は特殊解 1 点での goal 不成立から Refuted を結論しない。
                        goal_undetermined = true;
                        let msg = format!(
                            "cannot refute parameter-dependent `goal` `{gexpr}` while free parameters remain in `{}`",
                            wctx.ch.qname
                        );
                        state.undet_findings.push(make_undetermined_finding(
                            format!("f_whynot_goal_free_{i}"),
                            UndeterminedCode::NonlinearPointExistenceOutOfScope,
                            msg.clone(),
                            msg,
                            &[],
                        ));
                    } else {
                        let msg = format!("assignment violates `goal` condition `{gexpr}`");
                        state.violation_findings.push(Finding {
                            id: format!("f_whynot_goal_{i}"),
                            kind: FindingKind::Violation,
                            severity: Severity::Blocking,
                            code: FindingCode::Domain(
                                archsig_ir::DomainFindingCode::WhyNotGoalViolated,
                            ),
                            title: msg.clone(),
                            detail: archsig_ir::finding_detail::why_not_goal_detail(
                                "goal", gexpr, msg,
                            ),
                            locations: Vec::new(),
                        });
                    }
                }
            }
            Ok(FiniteOverlayCheckOutcome::Undetermined {
                code,
                detail,
                missing_slots,
            }) => {
                goal_undetermined = true;
                state.missing_all.extend(missing_slots.iter().cloned());
                let ms = slot_keys_to_missing_slots(ctx.ir, wctx.snap_id, &missing_slots);
                state.undet_findings.push(make_undetermined_finding(
                    "f_whynot_goal_undet",
                    code,
                    detail.clone(),
                    detail,
                    &ms,
                ));
            }
            Err(EvalError::Interrupted { signal, detail }) => {
                return StageStep::done(wctx.interrupted(state.backends.clone(), signal, detail));
            }
            Err(EvalError::Undetermined {
                code,
                limit_info,
                detail,
                missing_slots,
                ..
            }) => {
                goal_undetermined = true;
                state.missing_all.extend(missing_slots.iter().cloned());
                let ms = slot_keys_to_missing_slots(ctx.ir, wctx.snap_id, &missing_slots);
                let f = build_whynot_undet_finding(
                    &mut state.next_actions,
                    "f_whynot_goal_eval_undet",
                    code,
                    limit_info.as_ref(),
                    detail,
                    &ms,
                );
                state.undet_findings.push(f);
            }
            Err(e) => return StageStep::done(Err(eval_err_to_ir(e))),
        }
    }
    state.app_checks.push(ApplicabilityCheck {
        name: "fixed_views_and_goals".to_owned(),
        passed: !goal_undetermined && !goals_skipped_missing_env,
        detail: if goals_skipped_missing_env {
            "parameter-dependent goal(s) skipped because search parameter values were unavailable"
                .to_owned()
        } else if goal_undetermined {
            "fixed views or goals had undetermined dependencies/free parameters".to_owned()
        } else if state.joint_goal_decided {
            "fixed views evaluated on overlay and parameter-dependent goals decided algebraically"
                .to_owned()
        } else {
            "fixed views and goals evaluated on target overlay".to_owned()
        },
    });
    StageStep::Continue
}

fn evaluate_required_invariants(
    wctx: &WhyNotCtx<'_>,
    overlay: SnapshotOverlay,
    eff_targets: &[String],
    state: &mut WhyNotState,
) -> StageStep {
    let ctx = wctx.ctx;
    let mut inv_undetermined = false;
    let eval_res = if wctx.req.law_module.is_some() && eff_targets.is_empty() {
        Ok(Vec::new())
    } else {
        evaluate_invariants(
            ctx.ir,
            &VerifyEvalOptions {
                snapshot: Some(wctx.snap_id.to_owned()),
                targets: eff_targets.to_vec(),
                bindings: wctx.req.bindings.clone(),
                overlay: Some(overlay),
                excluded_subjects: None,
            },
            Some(ctx.control),
        )
    };
    match eval_res {
        Ok(outcomes) => {
            for (idx, out) in outcomes.iter().enumerate() {
                match &out.status {
                    InvariantStatus::Established { .. } => {}
                    InvariantStatus::Refuted {
                        bindings,
                        detail,
                        locations,
                        ..
                    } => {
                        let formatted_bindings: BTreeMap<String, String> = bindings
                            .iter()
                            .map(|(k, v)| (k.clone(), format_ir_value(v)))
                            .collect();
                        state.violation_findings.push(Finding {
                            id: format!("f_whynot_inv_{idx}"),
                            kind: FindingKind::Violation,
                            severity: Severity::Blocking,
                            code: FindingCode::Domain(
                                archsig_ir::DomainFindingCode::WhyNotInvariantViolated,
                            ),
                            title: detail.clone(),
                            detail: archsig_ir::finding_detail::why_not_invariant_detail(
                                &out.qname,
                                &formatted_bindings,
                                detail,
                            ),
                            locations: locations.clone(),
                        });
                    }
                    InvariantStatus::Undetermined {
                        code,
                        limit_info,
                        missing_slots,
                        detail,
                        locations,
                    } => {
                        inv_undetermined = true;
                        state.missing_all.extend(missing_slots.iter().cloned());
                        let ms = slot_keys_to_missing_slots(ctx.ir, wctx.snap_id, missing_slots);
                        let mut f = build_whynot_undet_finding(
                            &mut state.next_actions,
                            format!("f_whynot_inv_undet_{idx}"),
                            *code,
                            limit_info.as_ref(),
                            detail.clone(),
                            &ms,
                        );
                        if f.locations.is_empty() {
                            f.locations = locations.clone();
                        }
                        state.undet_findings.push(f);
                    }
                }
            }
        }
        Err(EvalError::Interrupted { signal, detail }) => {
            return StageStep::done(wctx.interrupted(state.backends.clone(), signal, detail));
        }
        Err(EvalError::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
            ..
        }) => {
            inv_undetermined = true;
            state.missing_all.extend(missing_slots.iter().cloned());
            let ms = slot_keys_to_missing_slots(ctx.ir, wctx.snap_id, &missing_slots);
            let f = build_whynot_undet_finding(
                &mut state.next_actions,
                "f_whynot_inv_eval_undet",
                code,
                limit_info.as_ref(),
                detail,
                &ms,
            );
            state.undet_findings.push(f);
        }
        Err(e) => return StageStep::done(Err(eval_err_to_ir(e))),
    }
    state.app_checks.push(ApplicabilityCheck {
        name: "required_invariants".to_owned(),
        passed: !inv_undetermined,
        detail: if inv_undetermined {
            "one or more required invariants were undetermined on overlay".to_owned()
        } else {
            "all required invariants evaluated on overlay".to_owned()
        },
    });
    StageStep::Continue
}

fn resolve_verdict_and_independent_reeval(
    wctx: &WhyNotCtx<'_>,
    cache_key: Option<&CommandCacheKey>,
    inputs: &NormalizedWhyNotInputs,
    mut state: WhyNotState,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let ctx = wctx.ctx;
    let assigns_desc = inputs
        .norm_assigns
        .iter()
        .map(|a| a.raw_repr.clone())
        .collect::<Vec<_>>()
        .join(", ");

    let (mut verdict, mut summary, mut findings, mut candidates, mut mslots) = if !state
        .violation_findings
        .is_empty()
    {
        let cnt = state.violation_findings.len();
        (
            Verdict::Refuted,
            format!(
                "`{}` rejected assignment ({assigns_desc}): {cnt} violated constraint(s)",
                wctx.ch.qname
            ),
            state.violation_findings,
            Vec::new(),
            Vec::new(),
        )
    } else if !state.missing_all.is_empty() || !state.undet_findings.is_empty() {
        let mslots = slot_keys_to_missing_slots(ctx.ir, wctx.snap_id, &state.missing_all);
        (
            Verdict::Undetermined,
            format!(
                "`{}` cannot determine admissibility of ({assigns_desc}) due to unobserved or inapplicable conditions",
                wctx.ch.qname
            ),
            state.undet_findings,
            Vec::new(),
            mslots,
        )
    } else {
        let mut total_cost = IrRat::from_int(BigInt::from(0));
        for a in &inputs.norm_assigns {
            if !a.changed_from_baseline {
                continue;
            }
            let slot_cost = state
                .lowered_prob
                .as_ref()
                .and_then(|p| {
                    p.allow_slots
                        .iter()
                        .find(|s| s.subject_id == a.subject && s.field_name == a.field)
                        .map(|s| s.cost.clone())
                })
                .or_else(|| {
                    let subj_type = wctx
                        .snap
                        .subjects
                        .get(&a.subject)
                        .map(|s| s.type_qname.as_str());
                    let matched_rule = wctx
                        .ch
                        .allows
                        .iter()
                        .find(|rule| {
                            rule.type_field.1 == a.field
                                && wctx
                                    .req
                                    .bindings
                                    .get(&rule.target_param)
                                    .is_some_and(|(_, subj)| subj == &a.subject)
                        })
                        .or_else(|| {
                            wctx.ch.allows.iter().find(|rule| {
                                rule.type_field.1 == a.field
                                    && subj_type.is_some_and(|tq| {
                                        tq == rule.type_field.0
                                            || tq.rsplit_once('.').is_some_and(|(_, short)| {
                                                short == rule.type_field.0
                                            })
                                    })
                            })
                        });
                    matched_rule.map(|rule| {
                        rule.cost
                            .clone()
                            .or_else(|| wctx.ch.default_cost.clone())
                            .unwrap_or_else(|| IrRat::from_int(BigInt::from(1)))
                    })
                })
                .unwrap_or_else(|| {
                    wctx.ch
                        .default_cost
                        .clone()
                        .unwrap_or_else(|| IrRat::from_int(BigInt::from(1)))
                });
            if let Some(sum) = total_cost.checked_add(&slot_cost) {
                total_cost = sum;
            }
        }
        let cand = build_established_candidate(
            wctx.snap_id,
            &inputs.norm_assigns,
            inputs.ov_json_items.clone(),
            &assigns_desc,
            &total_cost.to_display_string(),
        );
        (
            Verdict::Established,
            format!(
                "`{}` accepts assignment ({assigns_desc}): all fix/allow/goal/invariant checks satisfied",
                wctx.ch.qname
            ),
            Vec::new(),
            vec![cand],
            Vec::new(),
        )
    };

    // S-4: `Established` 候補は独立オーバーレイ・多項式再評価で検算し、未検証の `Refuted`/`Undetermined` には
    // 偽の `reevaluation_verified=true` / `checked=true` を付与しない。
    let when_tuples = match &state.slot_info_opt {
        Some(info) => info.when_active_tuples.as_deref(),
        None => Some(&[][..]),
    };
    let (reevaluation_verified, reevaluation_doc) = if verdict == Verdict::Established {
        match reevaluate_established_candidate(
            ctx,
            ReevalCandidateArgs {
                snap_id: wctx.snap_id,
                ch: wctx.ch,
                req: wctx.req,
                is_alg: wctx.is_alg,
                norm_assigns: &inputs.norm_assigns,
                fixed_slots_set: &state.fixed_slots_set,
                slot_info_opt: state.slot_info_opt.as_deref(),
                when_tuples,
                eff_targets: &state.eff_targets,
                lowered_prob: state.lowered_prob.as_ref(),
                effective_invertibles: &state.effective_invertibles,
                witness_param_lits: state.witness_param_lits.as_ref(),
                extra_scalar_env: &state.extra_scalar_env,
            },
        )? {
            ReevalOutcome::Verified => (
                true,
                WireJson::obj([
                    ("checked", WireJson::Bool(true)),
                    ("mode", WireJson::Str("candidate_overlay_reeval".to_owned())),
                    ("verified", WireJson::Bool(true)),
                ]),
            ),
            ReevalOutcome::Interrupted { signal, detail } => {
                return wctx.interrupted(state.backends, signal, detail);
            }
            ReevalOutcome::Undetermined {
                code,
                limit_info,
                detail,
                missing_slots,
            } => {
                verdict = Verdict::Undetermined;
                summary = format!(
                    "`{}` candidate ({assigns_desc}) cannot be determined during independent reevaluation: {detail}",
                    wctx.ch.qname
                );
                candidates.clear();
                let reeval_ms = slot_keys_to_missing_slots(ctx.ir, wctx.snap_id, &missing_slots);
                mslots = reeval_ms.clone();
                let f = build_whynot_undet_finding(
                    &mut state.next_actions,
                    "f_whynot_reeval_undet",
                    code,
                    limit_info.as_ref(),
                    detail.clone(),
                    &reeval_ms,
                );
                findings = vec![f];
                state.app_checks.push(ApplicabilityCheck {
                    name: "candidate_independent_reevaluation".to_owned(),
                    passed: false,
                    detail: detail.clone(),
                });
                (
                    false,
                    WireJson::obj([
                        ("checked", WireJson::Bool(true)),
                        ("mode", WireJson::Str("candidate_overlay_reeval".to_owned())),
                        ("verified", WireJson::Bool(false)),
                        ("failure", WireJson::Str(detail)),
                    ]),
                )
            }
            ReevalOutcome::Failed(reason) => {
                verdict = Verdict::Undetermined;
                summary = format!(
                    "`{}` candidate ({assigns_desc}) failed independent reevaluation: {reason}",
                    wctx.ch.qname
                );
                candidates.clear();
                findings = vec![make_undetermined_finding(
                    "f_whynot_reeval_failed",
                    UndeterminedCode::ApplicabilityConditionNotMet,
                    reason.clone(),
                    reason.clone(),
                    &[],
                )];
                state.app_checks.push(ApplicabilityCheck {
                    name: "candidate_independent_reevaluation".to_owned(),
                    passed: false,
                    detail: reason.clone(),
                });
                (
                    false,
                    WireJson::obj([
                        ("checked", WireJson::Bool(true)),
                        ("mode", WireJson::Str("candidate_overlay_reeval".to_owned())),
                        ("verified", WireJson::Bool(false)),
                        ("failure", WireJson::Str(reason)),
                    ]),
                )
            }
        }
    } else {
        (
            false,
            WireJson::obj([
                ("checked", WireJson::Bool(false)),
                ("mode", WireJson::Str("direct_constraint_check".to_owned())),
            ]),
        )
    };

    let applicability_satisfied = state.app_checks.iter().all(|c| c.passed);

    finalize_compute_outcome(
        ctx,
        cache_key,
        ComputeOutcomeArgs {
            command: "solve",
            canonical_args: wctx.canon,
            verdict,
            interrupt_kind: None,
            summary,
            findings,
            candidates,
            missing_slots: mslots,
            next_actions: state.next_actions,
            scope_kind: if wctx.is_alg {
                ProofScopeKind::ExactAlgebraicModel
            } else {
                ProofScopeKind::PartialEvaluation
            },
            backends_used: state.backends,
            applicability_satisfied,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified,
            caveat: "why-not evaluates a complete-patch query (unspecified slots stay at baseline) against fix, allow, goal, invertible, and required invariants".to_owned(),
            applicability_checks: state.app_checks,
            certificates: BTreeMap::from([(
                "why_not".to_owned(),
                WireJson::obj([
                    ("change", WireJson::Str(wctx.ch.qname.clone())),
                    ("snapshot", WireJson::Str(wctx.snap_id.to_owned())),
                    ("verdict", WireJson::Str(verdict.as_str().to_owned())),
                ]),
            )]),
            reevaluation_doc,
            inputs_doc: wctx.inputs_doc.clone(),
        },
    )
}

fn build_whynot_undet_finding(
    next_actions: &mut Vec<NextAction>,
    finding_id: impl Into<String>,
    code: UndeterminedCode,
    limit_info: Option<&ResourceLimitInfo>,
    detail: String,
    ms: &[MissingSlot],
) -> Finding {
    if code == UndeterminedCode::ResourceLimitExceeded {
        next_actions.extend(actions_for_undetermined(code, limit_info, &detail));
        if let Some(info) = limit_info {
            return make_resource_limit_finding(finding_id, detail.clone(), detail, info);
        }
    }
    make_undetermined_finding(finding_id, code, detail.clone(), detail, ms)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solve::why_not_reeval::NormAssign;
    use archsig_common::control::Control;
    use archsig_ir::{SourceFreshness, UnifiedIr, lower_bundle};
    use archsig_lang::check::check_bundle;
    use archsig_lang::parser::{
        archmap::parse_archmap_file, law::parse_law_file, schema::parse_schema_file,
        workspace::parse_workspace_file,
    };
    use archsig_lang::span::SourceFile;
    use num_bigint::{BigInt, BigUint};

    fn compile_test_ir(schema: &str, law: &str, map: &str) -> UnifiedIr {
        let ws = "workspace T {\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n}\n";
        let f_ws = SourceFile::new(0, "archsig.workspace".to_owned(), ws.to_owned());
        let f_sc = SourceFile::new(1, "a.atoms".to_owned(), schema.to_owned());
        let f_lw = SourceFile::new(2, "a.law".to_owned(), law.to_owned());
        let f_mp = SourceFile::new(3, "a.archmap".to_owned(), map.to_owned());
        let p_ws = parse_workspace_file(&f_ws).unwrap();
        let p_sc = parse_schema_file(&f_sc).unwrap();
        let p_lw = parse_law_file(&f_lw).unwrap();
        let p_mp = parse_archmap_file(&f_mp).unwrap();
        let checked = check_bundle(
            vec![f_ws, f_sc, f_lw, f_mp],
            &p_ws,
            &[p_sc],
            &[p_lw],
            &[p_mp],
            None,
        )
        .unwrap();
        lower_bundle(&checked, None).unwrap()
    }

    #[test]
    fn issue7072_fp_multi_goal_and_reeval_preserve_resource_limit_info() {
        let schema = r#"
schema S version 1 {
  entity Pt "pt" {
    fval: Fp(5) "f";
  }
}
"#;
        let law = r#"
law L using S {
  view v_quant(a: Pt) : Bool = exists b: Bool . b == b;
  invariant required inv_q(a: Pt) { exists b: Bool . b == b }
  change set_fp(a: Pt, k: Fp(5)) {
    allow a.fval = k * k;
    goal k == 1 mod 5;
  }
}
"#;
        let map = r#"
archmap M using S {
  origin o observed via static_analysis @ "fp.rs:1";
  snapshot s0 by o {
    subject a1: Pt { fval = 1 mod 5; }
  }
}
"#;
        let mut ir = compile_test_ir(schema, law, map);
        ir.limits.max_enum_points = 1;
        let quant_goal = ir.visibility_cover.views["L.v_quant"].body.clone();
        let mut ch = ir.change_model.changes["L.set_fp"].clone();
        ch.goal_exprs.push(quant_goal);

        let snap = &ir.object_model.snapshots["s0"];
        let ctrl = Control::unlimited();
        let ctx = CompileCtx {
            ir: &ir,
            state_dir: None,
            control: &ctrl,
            no_cache: true,
            no_fsync: false,
            source_freshness: SourceFreshness::Fresh,
        };
        let req = SolveRequest::default();
        let wctx = WhyNotCtx {
            ctx: &ctx,
            snap_id: "s0",
            snap,
            ch: &ch,
            canon: "why-not",
            req: &req,
            inputs_doc: WireJson::Null,
            is_alg: true,
            scalar_param_names: BTreeSet::from(["k"]),
            param_dependent_goals: BTreeSet::from(["k == 1 mod 5".to_owned()]),
            param_dependent_goal_indices: BTreeSet::from([0]),
        };
        let fp_sols = vec![
            BTreeMap::from([(
                "k".to_owned(),
                ScalarLit::fp(BigInt::from(1), BigUint::from(5u32)).unwrap(),
            )]),
            BTreeMap::from([(
                "k".to_owned(),
                ScalarLit::fp(BigInt::from(4), BigUint::from(5u32)).unwrap(),
            )]),
        ];
        let mut state = WhyNotState {
            backends: vec![BackendKind::BasicEval, BackendKind::ShigureSolve],
            violation_findings: Vec::new(),
            undet_findings: Vec::new(),
            missing_all: BTreeSet::new(),
            next_actions: Vec::new(),
            app_checks: Vec::new(),
            extra_scalar_env: BTreeMap::new(),
            witness_param_lits: None,
            alg_params_unique: false,
            alg_fp_solutions: Some(fp_sols),
            alg_undetermined: false,
            joint_goal_decided: false,
            lowered_prob: None,
            effective_invertibles: Vec::new(),
            slot_info_opt: None,
            fixed_slots_set: BTreeSet::new(),
            eff_targets: Vec::new(),
        };

        let ov = SnapshotOverlay::for_snapshot("s0");
        assert!(matches!(
            evaluate_fixed_views_and_goals(&wctx, &ov, None, None, &mut state),
            StageStep::Continue
        ));
        assert!(state.undet_findings.iter().any(|f| {
            f.id == "f_whynot_goal_undet"
                && f.code == UndeterminedCode::ResourceLimitExceeded.as_str()
                && matches!(
                    &f.detail,
                    WireJson::Obj(m)
                        if matches!(m.get("limit_name"), Some(WireJson::Str(s)) if s == "max_enum_points")
                )
        }));
        assert!(state.next_actions.iter().any(|a| {
            matches!(a, NextAction::AdjustLimit { limit_name, .. } if limit_name == "max_enum_points")
        }));

        // `reevaluate_established_candidate` must also surface `ReevalOutcome::Undetermined` (not `Failed`).
        let mut ch_finite = ir.change_model.changes["L.set_fp"].clone();
        ch_finite.goal_exprs.clear();
        let slot_info = FiniteChangeSlotInfo {
            allow_domains: BTreeMap::new(),
            fixed_slots: BTreeSet::new(),
            effective_targets: Vec::new(),
            when_active_tuples: None,
        };
        let norm_assigns: Vec<NormAssign> = Vec::new();
        let fixed_slots_set = BTreeSet::new();
        let empty_env = BTreeMap::new();
        let eff_targets = vec!["L.inv_q".to_owned()];
        let reeval = reevaluate_established_candidate(
            &ctx,
            ReevalCandidateArgs {
                snap_id: "s0",
                ch: &ch_finite,
                req: &req,
                is_alg: false,
                norm_assigns: &norm_assigns,
                fixed_slots_set: &fixed_slots_set,
                slot_info_opt: Some(&slot_info),
                when_tuples: None,
                eff_targets: &eff_targets,
                lowered_prob: None,
                effective_invertibles: &[],
                witness_param_lits: None,
                extra_scalar_env: &empty_env,
            },
        )
        .unwrap();
        assert!(matches!(
            reeval,
            ReevalOutcome::Undetermined {
                code: UndeterminedCode::ResourceLimitExceeded,
                limit_info: Some(ref info),
                ..
            } if info.limit_name == "max_enum_points"
        ));
    }

    #[test]
    fn issue7069_s1_why_not_ignores_non_poly_invariants_and_enumerates_all_violations() {
        let schema = r#"
schema S version 1 {
  entity E "e" {
    even_x: Z "even";
    other_y: Z "other";
    pinned_z: Z "pinned";
    q_rate: Q "rate";
  }
}
"#;
        let law = r#"
law L using S {
  invariant required bounds(e: E) {
    e.even_x >= -100 and e.other_y <= 0 and rem(e.even_x, 2) >= -1 and (if e.other_y <= 0 then e.q_rate >= 0 else false)
  }
  change step2_inv(e: E, k: Z) {
    fix e.pinned_z;
    allow e.even_x = e.even_x + 2 * k;
    invertible e.even_x';
  }
  change step2_ok(e: E, k: Z) {
    allow e.even_x = e.even_x + 2 * k;
  }
  change q_shift(e: E, dq: Q) {
    allow e.q_rate = e.q_rate + dq;
  }
}
"#;
        let map = r#"
archmap M using S {
  origin o1 specification via human_adopted note "spec";
  snapshot v1 by o1 {
    subject e1: E {
      even_x = 0;
      other_y = 0;
      pinned_z = 7;
      q_rate = 1/2;
    }
  }
}
"#;
        let ws_src = "workspace T {\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n}\n";
        let f_ws = SourceFile::new(0, "archsig.workspace".to_owned(), ws_src.to_owned());
        let f_sc = SourceFile::new(1, "a.atoms".to_owned(), schema.to_owned());
        let f_lw = SourceFile::new(2, "a.law".to_owned(), law.to_owned());
        let f_mp = SourceFile::new(3, "a.archmap".to_owned(), map.to_owned());
        let p_ws = parse_workspace_file(&f_ws).unwrap();
        let p_sc = parse_schema_file(&f_sc).unwrap();
        let p_lw = parse_law_file(&f_lw).unwrap();
        let p_mp = parse_archmap_file(&f_mp).unwrap();
        let checked = check_bundle(
            vec![f_ws, f_sc, f_lw, f_mp],
            &p_ws,
            &[p_sc],
            &[p_lw],
            &[p_mp],
            None,
        )
        .unwrap();
        let ir = lower_bundle(&checked, None).unwrap();
        let ctrl = Control::unlimited();
        let ctx = CompileCtx {
            ir: &ir,
            state_dir: None,
            control: &ctrl,
            no_cache: true,
            no_fsync: true,
            source_freshness: SourceFreshness::Unchecked,
        };

        // 1. Valid patch on Z change with non-poly required invariant -> Established
        let parsed_ok = parse_why_not_assignments(&["e1.even_x=-2".to_owned()]).unwrap();
        let assigns_ok =
            typecheck_why_not_assignments(&parsed_ok, Some("v1"), &ir, &checked.schemas).unwrap();
        let req_ok = SolveRequest {
            change: "L.step2_ok".to_owned(),
            snapshot: Some("v1".to_owned()),
            targets: Vec::new(),
            law_module: None,
            bindings: BTreeMap::new(),
            mode: crate::solve::SolveMode::WhyNot {
                assignments: assigns_ok,
            },
            ..SolveRequest::default()
        };
        let (env_ok, _) = crate::solve::compile_and_run_solve(&ctx, &req_ok).unwrap();
        assert_eq!(
            env_ok.verdict,
            Verdict::Established,
            "valid Z patch must be established: {env_ok:?}"
        );

        // 2. Valid patch on Q change with Z inequality / rem / if-else required invariant -> Established
        let parsed_q = parse_why_not_assignments(&["e1.q_rate=3/2".to_owned()]).unwrap();
        let assigns_q =
            typecheck_why_not_assignments(&parsed_q, Some("v1"), &ir, &checked.schemas).unwrap();
        let req_q = SolveRequest {
            change: "L.q_shift".to_owned(),
            snapshot: Some("v1".to_owned()),
            targets: Vec::new(),
            law_module: None,
            bindings: BTreeMap::new(),
            mode: crate::solve::SolveMode::WhyNot {
                assignments: assigns_q,
            },
            ..SolveRequest::default()
        };
        let (env_q, _) = crate::solve::compile_and_run_solve(&ctx, &req_q).unwrap();
        assert_eq!(
            env_q.verdict,
            Verdict::Established,
            "valid Q patch with Z invariant must be established: {env_q:?}"
        );

        // 3. Parity mismatch patch -> Refuted with why_not_allow_out_of_scope (NOT undetermined)
        let parsed_odd = parse_why_not_assignments(&["e1.even_x=-1".to_owned()]).unwrap();
        let assigns_odd =
            typecheck_why_not_assignments(&parsed_odd, Some("v1"), &ir, &checked.schemas).unwrap();
        let req_odd = SolveRequest {
            change: "L.step2_inv".to_owned(),
            snapshot: Some("v1".to_owned()),
            targets: Vec::new(),
            law_module: None,
            bindings: BTreeMap::new(),
            mode: crate::solve::SolveMode::WhyNot {
                assignments: assigns_odd,
            },
            ..SolveRequest::default()
        };
        let (env_odd, _) = crate::solve::compile_and_run_solve(&ctx, &req_odd).unwrap();
        assert_eq!(env_odd.verdict, Verdict::Refuted);
        assert!(
            env_odd.findings.iter().any(|f| f.code
                == FindingCode::Domain(archsig_ir::DomainFindingCode::WhyNotAllowOutOfScope)),
            "odd even_x must report why_not_allow_out_of_scope: {:?}",
            env_odd.findings
        );

        // 4. Multi-violation patch: fix + non-allow slot + unreachable allow + invertible + invariant
        //    must ALL be enumerated without short-circuiting.
        let parsed_multi = parse_why_not_assignments(&[
            "e1.even_x=3".to_owned(),
            "e1.other_y=5".to_owned(),
            "e1.pinned_z=9".to_owned(),
        ])
        .unwrap();
        let assigns_multi =
            typecheck_why_not_assignments(&parsed_multi, Some("v1"), &ir, &checked.schemas)
                .unwrap();
        let req_multi = SolveRequest {
            change: "L.step2_inv".to_owned(),
            snapshot: Some("v1".to_owned()),
            targets: Vec::new(),
            law_module: None,
            bindings: BTreeMap::new(),
            mode: crate::solve::SolveMode::WhyNot {
                assignments: assigns_multi,
            },
            ..SolveRequest::default()
        };
        let (env_multi, _) = crate::solve::compile_and_run_solve(&ctx, &req_multi).unwrap();
        assert_eq!(env_multi.verdict, Verdict::Refuted);
        let codes: BTreeSet<&str> = env_multi.findings.iter().map(|f| f.code.as_str()).collect();
        assert!(
            codes.contains("why_not_fix_violated"),
            "missing fix violation: {codes:?}"
        );
        assert!(
            codes.contains("why_not_allow_out_of_scope"),
            "missing allow violation: {codes:?}"
        );
        assert!(
            codes.contains("why_not_goal_violated"),
            "missing invertible/goal violation: {codes:?}"
        );
        assert!(
            codes.contains("why_not_invariant_violated"),
            "missing invariant violation: {codes:?}"
        );

        // 5. `=missing` on algebraic allow slot must NOT fall back to baseline `0` and fabricate
        //    a false `why_not_goal_violated` for `invertible e.even_x'`.
        let parsed_miss = parse_why_not_assignments(&["e1.even_x=missing".to_owned()]).unwrap();
        let assigns_miss =
            typecheck_why_not_assignments(&parsed_miss, Some("v1"), &ir, &checked.schemas).unwrap();
        let req_miss = SolveRequest {
            change: "L.step2_inv".to_owned(),
            snapshot: Some("v1".to_owned()),
            targets: Vec::new(),
            law_module: None,
            bindings: BTreeMap::new(),
            mode: crate::solve::SolveMode::WhyNot {
                assignments: assigns_miss,
            },
            ..SolveRequest::default()
        };
        let (env_miss, _) = crate::solve::compile_and_run_solve(&ctx, &req_miss).unwrap();
        assert_eq!(env_miss.verdict, Verdict::Refuted);
        let miss_codes: BTreeSet<&str> =
            env_miss.findings.iter().map(|f| f.code.as_str()).collect();
        assert!(
            miss_codes.contains("why_not_allow_out_of_scope"),
            "missing allow violation for =missing: {miss_codes:?}"
        );
        assert!(
            !miss_codes.contains("why_not_goal_violated"),
            "=missing must not fall back to baseline 0 for invertible check: {:?}",
            env_miss.findings
        );
    }
}
