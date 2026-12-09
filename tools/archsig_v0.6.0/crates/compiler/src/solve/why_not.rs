//! `archsig solve --change <Change> --why-not <assign>`：指定割当に対する制約違反（`fix` / `allow` / `goal` / `invertible` / `invariant`）の特定。
//!
//! 意味論（完全パッチ照会）:
//! - `--why-not` で指定したスロットのみを変更し、未指定スロットはすべて元のスナップショット値（baseline）を維持する。
//! - 未指定 `allow` スロットの baseline が欠測で到達可能性判定に影響する場合は `undetermined`（`unobserved_dependency` + `missing_slots`）を返す。
//! - 自由パラメータが残る場合は単一特殊解での誤った `refuted` を防ぎ、`goal` 等式の連立求解または `undetermined` を返す。

use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, build_limit_actions_from_code, eval_err_to_ir,
    finalize_compute_outcome, finalize_interrupted, make_undetermined_finding,
    slot_keys_to_missing_slots,
};
use crate::solve::SolveRequest;
use crate::solve::lower::{
    LoweredConstraint, LoweredSolveProblem, SolveLowerOutcome, lower_solve_problem,
};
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
    ChangeSlotInfoOutcome, EvalError, FiniteOverlayCheckOutcome, InvariantStatus,
    OverlayGoalCheckArgs, SlotKey, VerifyEvalOptions, check_fixed_views_and_goals_on_overlay,
    collect_change_slot_info, collect_effective_targets, collect_fixed_slots, evaluate_invariants,
    format_ir_value, values_equal,
};
use archsig_ir::store::CommandCacheKey;
use archsig_ir::typed_walk::{PolarityMode, collect_free_var_polarities};
use archsig_ir::{
    ApplicabilityCheck, BackendKind, EvidenceDoc, Finding, FindingKind, IrChange, IrError,
    IrResult, IrValue, ProofScopeKind, ResponseEnvelope, Severity, UndeterminedCode, Verdict,
    WireJson, format_typed_expr,
};
use archsig_shigure::ir::term::ScalarLit;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) fn run_solve_why_not(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    ch: &IrChange,
    canon: &str,
    cache_key: Option<&CommandCacheKey>,
    req: &SolveRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let inputs_doc = WireJson::obj([
        ("change", WireJson::Str(ch.qname.clone())),
        ("snapshot", WireJson::Str(snap_id.to_owned())),
        (
            "why_not",
            WireJson::Arr(
                req.why_not
                    .iter()
                    .map(|a| WireJson::Str(a.raw_repr.clone()))
                    .collect(),
            ),
        ),
    ]);

    let snap = ctx.ir.object_model.snapshots.get(snap_id).ok_or_else(|| {
        IrError::invalid("unknown_snapshot", format!("unknown snapshot `{snap_id}`"))
    })?;

    let NormalizedWhyNotInputs {
        norm_assigns,
        overlay: ov,
        assign_map,
        ov_json_items,
    } = normalize_why_not_assignments(snap_id, snap, &req.why_not)?;

    let is_alg = crate::solve::needs_algebraic_solver(ch);
    let mut backends = vec![BackendKind::BasicEval];
    if is_alg {
        backends.push(BackendKind::ShigureSolve);
    }
    let mut violation_findings = Vec::new();
    let mut undet_findings = Vec::new();
    let mut missing_all: BTreeSet<SlotKey> = BTreeSet::new();
    let mut next_actions = Vec::new();
    let mut app_checks: Vec<ApplicabilityCheck> = Vec::new();

    let slot_info_opt = match collect_change_slot_info(
        ctx.ir,
        snap_id,
        ch,
        &req.targets,
        &req.bindings,
        !is_alg,
        Some(ctx.control),
    ) {
        Ok(ChangeSlotInfoOutcome::Ready(info)) => Some(info),
        Ok(ChangeSlotInfoOutcome::Undetermined {
            code,
            detail,
            missing_slots,
        }) => {
            if code == UndeterminedCode::UnobservedDependency {
                missing_all.extend(missing_slots.iter().cloned());
                let ms = slot_keys_to_missing_slots(ctx.ir, snap_id, &missing_slots);
                undet_findings.push(make_undetermined_finding(
                    "f_whynot_when_undet",
                    code,
                    detail.clone(),
                    detail,
                    &ms,
                ));
            } else {
                undet_findings.push(make_undetermined_finding(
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
            return finalize_interrupted(ctx, "solve", canon, signal, detail, backends, inputs_doc);
        }
        Err(EvalError::Undetermined {
            code,
            detail,
            missing_slots,
        }) => {
            missing_all.extend(missing_slots.iter().cloned());
            let ms = slot_keys_to_missing_slots(ctx.ir, snap_id, &missing_slots);
            undet_findings.push(make_undetermined_finding(
                "f_whynot_slot_undet",
                code,
                detail.clone(),
                detail,
                &ms,
            ));
            None
        }
        Err(e) => return Err(eval_err_to_ir(e)),
    };
    app_checks.push(ApplicabilityCheck {
        name: "when_guard_applicable".to_owned(),
        passed: slot_info_opt.is_some(),
        detail: if slot_info_opt.is_some() {
            format!(
                "change `{}` when-guard and slot domain applicable",
                ch.qname
            )
        } else {
            format!(
                "change `{}` when-guard or slot domain not applicable",
                ch.qname
            )
        },
    });

    let mut extra_scalar_env: BTreeMap<String, IrValue> = BTreeMap::new();
    let mut witness_param_lits: Option<BTreeMap<String, ScalarLit>> = None;
    let mut alg_params_unique = true;
    let mut alg_fp_solutions: Option<Vec<BTreeMap<String, ScalarLit>>> = None;
    let mut alg_undetermined = false;
    let mut joint_goal_decided = false;
    let mut lowered_prob: Option<LoweredSolveProblem> = None;
    let mut effective_invertibles: Vec<LoweredConstraint> = Vec::new();
    let when_tuples = match &slot_info_opt {
        Some(info) => info.when_active_tuples.as_deref(),
        None => Some(&[][..]),
    };

    let fixed_slots_set = slot_info_opt
        .as_ref()
        .map(|info| info.fixed_slots.clone())
        .unwrap_or_else(|| collect_fixed_slots(snap, ch));

    for (i, a) in norm_assigns.iter().enumerate() {
        let key = (a.subject.clone(), a.field.clone());
        if fixed_slots_set.contains(&key) {
            if a.changed_from_baseline {
                let msg = format!(
                    "`{}` modifies `fix` field `{}.{}` to {}",
                    ch.qname,
                    a.subject,
                    a.field,
                    display_opt_val(a.value.as_ref())
                );
                violation_findings.push(Finding {
                    id: format!("f_whynot_fix_fld_{i}"),
                    kind: FindingKind::Violation,
                    severity: Severity::Blocking,
                    code: "why_not_fix_violated".to_owned(),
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
        if !is_alg && let Some(info) = &slot_info_opt {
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
                    violation_findings.push(Finding {
                        id: format!("f_whynot_allow_range_{i}"),
                        kind: FindingKind::Obstruction,
                        severity: Severity::Blocking,
                        code: "why_not_allow_out_of_scope".to_owned(),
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
                    a.subject, a.field, assigned_s, ch.qname
                );
                violation_findings.push(Finding {
                    id: format!("f_whynot_allow_slot_{i}"),
                    kind: FindingKind::Obstruction,
                    severity: Severity::Blocking,
                    code: "why_not_allow_out_of_scope".to_owned(),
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

    let mut param_dependent_goals: BTreeSet<String> = BTreeSet::new();
    let mut param_dependent_goal_indices: BTreeSet<usize> = BTreeSet::new();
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
    for (gi, g) in ch.goal_exprs.iter().enumerate() {
        let fvs =
            collect_free_var_polarities(g, &ctx.ir.visibility_cover.views, PolarityMode::Logical);
        if fvs.keys().any(|v| scalar_param_names.contains(v.as_str())) {
            param_dependent_goals.insert(format_typed_expr(g));
            param_dependent_goal_indices.insert(gi);
        }
    }

    if is_alg {
        match lower_solve_problem(
            ctx.ir,
            snap_id,
            ch,
            &req.targets,
            &req.bindings,
            ctx.control,
        )? {
            SolveLowerOutcome::Ready(prob) => {
                let search_set: BTreeSet<&str> =
                    prob.search_vars.iter().map(String::as_str).collect();
                for (gi, g) in ch.goal_exprs.iter().enumerate() {
                    let fvs = collect_free_var_polarities(
                        g,
                        &ctx.ir.visibility_cover.views,
                        PolarityMode::Logical,
                    );
                    if fvs.keys().any(|v| search_set.contains(v.as_str())) {
                        param_dependent_goals.insert(format_typed_expr(g));
                        param_dependent_goal_indices.insert(gi);
                    }
                }
                let param_goal_expr_summary: String = param_dependent_goal_indices
                    .iter()
                    .filter_map(|&gi| ch.goal_exprs.get(gi))
                    .map(format_typed_expr)
                    .collect::<Vec<_>>()
                    .join(" && ");
                for (i, a) in norm_assigns.iter().enumerate() {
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
                            a.subject, a.field, assigned_s, ch.qname
                        );
                        violation_findings.push(Finding {
                            id: format!("f_whynot_alg_slot_{i}"),
                            kind: FindingKind::Obstruction,
                            severity: Severity::Blocking,
                            code: "why_not_allow_out_of_scope".to_owned(),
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
                        ch,
                        prob: &prob,
                        assign_map: &assign_map,
                        param_dependent_goal_indices: &param_dependent_goal_indices,
                        param_goal_expr_summary: &param_goal_expr_summary,
                        when_tuples,
                    },
                ) {
                    AlgReachability::Reachable(sol) => {
                        alg_params_unique = sol.is_unique;
                        alg_fp_solutions = sol.fp_solutions;
                        effective_invertibles = sol.invertibles;
                        extra_scalar_env = build_scalar_env(ch, &sol.sample_params);
                        match check_invertibles_on_sample(
                            ctx,
                            &effective_invertibles,
                            &sol.sample_params,
                            &prob.domain,
                            alg_params_unique,
                            &mut violation_findings,
                            &mut undet_findings,
                        ) {
                            Ok(true) => alg_undetermined = true,
                            Ok(false) => {}
                            Err((signal, detail)) => {
                                return finalize_interrupted(
                                    ctx, "solve", canon, signal, detail, backends, inputs_doc,
                                );
                            }
                        }
                        witness_param_lits = Some(sol.sample_params);
                    }
                    AlgReachability::JointGoalUnsat {
                        goal_kind,
                        expression,
                        detail,
                    } => {
                        joint_goal_decided = true;
                        violation_findings.push(Finding {
                            id: format!("f_whynot_joint_{goal_kind}"),
                            kind: FindingKind::Obstruction,
                            severity: Severity::Blocking,
                            code: "why_not_goal_violated".to_owned(),
                            title: detail.clone(),
                            detail: archsig_ir::finding_detail::why_not_goal_detail(
                                goal_kind, expression, detail,
                            ),
                            locations: Vec::new(),
                        });
                    }
                    AlgReachability::Unreachable(cause) => {
                        let (subj, field, assigned) = cause.blamed_slot.unwrap_or_else(|| {
                            let rep = norm_assigns
                                .iter()
                                .find(|a| {
                                    prob.allow_slots.iter().any(|s| {
                                        s.subject_id == a.subject && s.field_name == a.field
                                    })
                                })
                                .unwrap_or(&norm_assigns[0]);
                            (
                                rep.subject.clone(),
                                rep.field.clone(),
                                display_opt_val(rep.value.as_ref()),
                            )
                        });
                        violation_findings.push(Finding {
                            id: "f_whynot_alg_unreach".to_owned(),
                            kind: FindingKind::Obstruction,
                            severity: Severity::Blocking,
                            code: "why_not_allow_out_of_scope".to_owned(),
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
                    }
                    AlgReachability::Undetermined {
                        code,
                        detail,
                        missing_slots,
                    } => {
                        alg_undetermined = true;
                        if code == UndeterminedCode::ResourceLimitExceeded {
                            next_actions
                                .extend(build_limit_actions_from_code(ctx.ir, code, &detail));
                        }
                        let missing_set: BTreeSet<SlotKey> =
                            missing_slots.iter().cloned().collect();
                        missing_all.extend(missing_set.iter().cloned());
                        let ms = slot_keys_to_missing_slots(ctx.ir, snap_id, &missing_set);
                        undet_findings.push(make_undetermined_finding(
                            "f_whynot_alg_undet",
                            code,
                            detail.clone(),
                            detail,
                            &ms,
                        ));
                    }
                    AlgReachability::Interrupted { signal, detail } => {
                        return finalize_interrupted(
                            ctx, "solve", canon, signal, detail, backends, inputs_doc,
                        );
                    }
                }
                lowered_prob = Some(*prob);
            }
            SolveLowerOutcome::Interrupted { signal, detail } => {
                return finalize_interrupted(
                    ctx, "solve", canon, signal, detail, backends, inputs_doc,
                );
            }
            SolveLowerOutcome::Undetermined {
                code,
                detail,
                missing_slots,
                ..
            } => {
                alg_undetermined = true;
                missing_all.extend(missing_slots.iter().cloned());
                let ms = slot_keys_to_missing_slots(ctx.ir, snap_id, &missing_slots);
                undet_findings.push(make_undetermined_finding(
                    "f_whynot_alg_lower_undet",
                    code,
                    detail.clone(),
                    detail,
                    &ms,
                ));
            }
        }
        app_checks.push(ApplicabilityCheck {
            name: "algebraic_allow_reachability".to_owned(),
            passed: !alg_undetermined,
            detail: if alg_undetermined {
                format!(
                    "algebraic allow reachability undetermined for `{}`",
                    ch.qname
                )
            } else {
                format!("algebraic allow reachability decided for `{}`", ch.qname)
            },
        });
    }

    let mut goal_undetermined = false;
    let mut goals_skipped_missing_env = false;

    // Fp で複数解がある場合は、全解に対して `goal` を検査し 1 つでも全 goal を満たす witness があればそれを採用する。
    let multi_fp_handled = if let Some(fp_sols) = &alg_fp_solutions
        && fp_sols.len() > 1
        && !param_dependent_goals.is_empty()
    {
        match eval_fp_multi_solution_goals(ctx, snap_id, ch, req, &ov, when_tuples, fp_sols)? {
            FpMultiGoalOutcome::Matched {
                witness_lits,
                scalar_env,
                failed_views,
            } => {
                witness_param_lits = Some(witness_lits);
                extra_scalar_env = scalar_env;
                push_failed_view_findings(&mut violation_findings, failed_views);
            }
            FpMultiGoalOutcome::Undetermined {
                code,
                detail,
                missing_slots,
            } => {
                goal_undetermined = true;
                missing_all.extend(missing_slots.iter().cloned());
                let ms = slot_keys_to_missing_slots(ctx.ir, snap_id, &missing_slots);
                undet_findings.push(make_undetermined_finding(
                    "f_whynot_goal_undet",
                    code,
                    detail.clone(),
                    detail,
                    &ms,
                ));
            }
            FpMultiGoalOutcome::Interrupted { signal, detail } => {
                return finalize_interrupted(
                    ctx, "solve", canon, signal, detail, backends, inputs_doc,
                );
            }
            FpMultiGoalOutcome::AllFailed {
                failed_views,
                failed_goals,
            } => {
                push_failed_view_findings(&mut violation_findings, failed_views);
                for (i, gexpr) in failed_goals.into_iter().enumerate() {
                    let msg = format!(
                        "assignment violates `goal` condition `{gexpr}` across all Fp allow solutions"
                    );
                    violation_findings.push(Finding {
                        id: format!("f_whynot_goal_{i}"),
                        kind: FindingKind::Violation,
                        severity: Severity::Blocking,
                        code: "why_not_goal_violated".to_owned(),
                        title: msg.clone(),
                        detail: archsig_ir::finding_detail::why_not_goal_detail("goal", gexpr, msg),
                        locations: Vec::new(),
                    });
                }
            }
        }
        true
    } else {
        false
    };

    if !multi_fp_handled {
        // `allow` 未到達・未決等で探索パラメータ値が無い場合、パラメータ参照 goal で unbound variable エラーを
        // 起こさないよう、パラメータ非依存 goal と `fix` view のみを検査する。
        let missing_search_env = scalar_param_names
            .iter()
            .any(|v| !extra_scalar_env.contains_key(*v))
            || lowered_prob.as_ref().is_some_and(|p| {
                p.search_vars
                    .iter()
                    .any(|v| !extra_scalar_env.contains_key(v))
            });
        let filtered_ch_storage;
        let eval_ch = if missing_search_env && !param_dependent_goals.is_empty() {
            if !joint_goal_decided {
                goals_skipped_missing_env = true;
            }
            if !is_alg {
                // F-4: 非代数 change の離散スカラー引数参照 goal は黙殺せず Undetermined を積む。
                goal_undetermined = true;
                let msg = format!(
                    "parameter-dependent `goal` in non-algebraic change `{}` cannot be evaluated without scalar parameter bindings",
                    ch.qname
                );
                undet_findings.push(make_undetermined_finding(
                    "f_whynot_goal_unbound_param",
                    UndeterminedCode::ApplicabilityConditionNotMet,
                    msg.clone(),
                    msg,
                    &[],
                ));
            }
            let mut cloned = ch.clone();
            cloned
                .goal_exprs
                .retain(|g| !param_dependent_goals.contains(&format_typed_expr(g)));
            filtered_ch_storage = cloned;
            &filtered_ch_storage
        } else {
            ch
        };
        match check_fixed_views_and_goals_on_overlay(OverlayGoalCheckArgs {
            ir: ctx.ir,
            snap_id,
            ch: eval_ch,
            bindings: &req.bindings,
            overlay: &ov,
            when_active_tuples: when_tuples,
            extra_scalar_env: &extra_scalar_env,
            control: Some(ctx.control),
        }) {
            Ok(FiniteOverlayCheckOutcome::Ready {
                failed_views,
                failed_goals,
            }) => {
                push_failed_view_findings(&mut violation_findings, failed_views);
                for (i, gexpr) in failed_goals.into_iter().enumerate() {
                    if is_alg && !alg_params_unique && param_dependent_goals.contains(&gexpr) {
                        // S-1: 自由パラメータが残る場合は特殊解 1 点での goal 不成立から Refuted を結論しない。
                        goal_undetermined = true;
                        let msg = format!(
                            "cannot refute parameter-dependent `goal` `{gexpr}` while free parameters remain in `{}`",
                            ch.qname
                        );
                        undet_findings.push(make_undetermined_finding(
                            format!("f_whynot_goal_free_{i}"),
                            UndeterminedCode::NonlinearPointExistenceOutOfScope,
                            msg.clone(),
                            msg,
                            &[],
                        ));
                    } else {
                        let msg = format!("assignment violates `goal` condition `{gexpr}`");
                        violation_findings.push(Finding {
                            id: format!("f_whynot_goal_{i}"),
                            kind: FindingKind::Violation,
                            severity: Severity::Blocking,
                            code: "why_not_goal_violated".to_owned(),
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
                missing_all.extend(missing_slots.iter().cloned());
                let ms = slot_keys_to_missing_slots(ctx.ir, snap_id, &missing_slots);
                undet_findings.push(make_undetermined_finding(
                    "f_whynot_goal_undet",
                    code,
                    detail.clone(),
                    detail,
                    &ms,
                ));
            }
            Err(EvalError::Interrupted { signal, detail }) => {
                return finalize_interrupted(
                    ctx, "solve", canon, signal, detail, backends, inputs_doc,
                );
            }
            Err(EvalError::Undetermined {
                code,
                detail,
                missing_slots,
            }) => {
                goal_undetermined = true;
                missing_all.extend(missing_slots.iter().cloned());
                let ms = slot_keys_to_missing_slots(ctx.ir, snap_id, &missing_slots);
                undet_findings.push(make_undetermined_finding(
                    "f_whynot_goal_eval_undet",
                    code,
                    detail.clone(),
                    detail,
                    &ms,
                ));
            }
            Err(e) => return Err(eval_err_to_ir(e)),
        }
    }
    app_checks.push(ApplicabilityCheck {
        name: "fixed_views_and_goals".to_owned(),
        passed: !goal_undetermined && !goals_skipped_missing_env,
        detail: if goals_skipped_missing_env {
            "parameter-dependent goal(s) skipped because search parameter values were unavailable"
                .to_owned()
        } else if goal_undetermined {
            "fixed views or goals had undetermined dependencies/free parameters".to_owned()
        } else if joint_goal_decided {
            "fixed views evaluated on overlay and parameter-dependent goals decided algebraically"
                .to_owned()
        } else {
            "fixed views and goals evaluated on target overlay".to_owned()
        },
    });

    let eff_targets = match (
        slot_info_opt.as_ref().map(|i| i.effective_targets.clone()),
        lowered_prob.as_ref().map(|p| p.active_targets.clone()),
    ) {
        (Some(t), _) | (None, Some(t)) => t,
        (None, None) => {
            collect_effective_targets(ctx.ir, ch, &req.targets).map_err(eval_err_to_ir)?
        }
    };

    let mut inv_undetermined = false;
    let eval_res = evaluate_invariants(
        ctx.ir,
        &VerifyEvalOptions {
            snapshot: Some(snap_id.to_owned()),
            targets: eff_targets.clone(),
            bindings: req.bindings.clone(),
            overlay: Some(ov),
            excluded_subjects: None,
        },
        Some(ctx.control),
    );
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
                        violation_findings.push(Finding {
                            id: format!("f_whynot_inv_{idx}"),
                            kind: FindingKind::Violation,
                            severity: Severity::Blocking,
                            code: "why_not_invariant_violated".to_owned(),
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
                        missing_slots,
                        detail,
                        locations,
                    } => {
                        inv_undetermined = true;
                        missing_all.extend(missing_slots.iter().cloned());
                        let ms = slot_keys_to_missing_slots(ctx.ir, snap_id, missing_slots);
                        let mut f = make_undetermined_finding(
                            format!("f_whynot_inv_undet_{idx}"),
                            *code,
                            detail.clone(),
                            detail.clone(),
                            &ms,
                        );
                        if f.locations.is_empty() {
                            f.locations = locations.clone();
                        }
                        undet_findings.push(f);
                    }
                }
            }
        }
        Err(EvalError::Interrupted { signal, detail }) => {
            return finalize_interrupted(ctx, "solve", canon, signal, detail, backends, inputs_doc);
        }
        Err(EvalError::Undetermined {
            code,
            detail,
            missing_slots,
        }) => {
            inv_undetermined = true;
            missing_all.extend(missing_slots.iter().cloned());
            let ms = slot_keys_to_missing_slots(ctx.ir, snap_id, &missing_slots);
            undet_findings.push(make_undetermined_finding(
                "f_whynot_inv_eval_undet",
                code,
                detail.clone(),
                detail,
                &ms,
            ));
        }
        Err(e) => return Err(eval_err_to_ir(e)),
    }
    app_checks.push(ApplicabilityCheck {
        name: "required_invariants".to_owned(),
        passed: !inv_undetermined,
        detail: if inv_undetermined {
            "one or more required invariants were undetermined on overlay".to_owned()
        } else {
            "all required invariants evaluated on overlay".to_owned()
        },
    });

    let assigns_desc = norm_assigns
        .iter()
        .map(|a| a.raw_repr.clone())
        .collect::<Vec<_>>()
        .join(", ");

    let (mut verdict, mut summary, mut findings, mut candidates, mslots) = if !violation_findings
        .is_empty()
    {
        let cnt = violation_findings.len();
        (
            Verdict::Refuted,
            format!(
                "`{}` rejected assignment ({assigns_desc}): {cnt} violated constraint(s)",
                ch.qname
            ),
            violation_findings,
            Vec::new(),
            Vec::new(),
        )
    } else if !missing_all.is_empty() || !undet_findings.is_empty() {
        let mslots = slot_keys_to_missing_slots(ctx.ir, snap_id, &missing_all);
        (
            Verdict::Undetermined,
            format!(
                "`{}` cannot determine admissibility of ({assigns_desc}) due to unobserved or inapplicable conditions",
                ch.qname
            ),
            undet_findings,
            Vec::new(),
            mslots,
        )
    } else {
        let cand =
            build_established_candidate(snap_id, &norm_assigns, ov_json_items, &assigns_desc);
        (
            Verdict::Established,
            format!(
                "`{}` accepts assignment ({assigns_desc}): all fix/allow/goal/invariant checks satisfied",
                ch.qname
            ),
            Vec::new(),
            vec![cand],
            Vec::new(),
        )
    };

    // S-4: `Established` 候補は独立オーバーレイ・多項式再評価で検算し、未検証の `Refuted`/`Undetermined` には
    // 偽の `reevaluation_verified=true` / `checked=true` を付与しない。
    let (reevaluation_verified, reevaluation_doc) = if verdict == Verdict::Established {
        match reevaluate_established_candidate(
            ctx,
            ReevalCandidateArgs {
                snap_id,
                ch,
                req,
                is_alg,
                norm_assigns: &norm_assigns,
                fixed_slots_set: &fixed_slots_set,
                slot_info_opt: slot_info_opt.as_deref(),
                when_tuples,
                eff_targets: &eff_targets,
                lowered_prob: lowered_prob.as_ref(),
                effective_invertibles: &effective_invertibles,
                witness_param_lits: witness_param_lits.as_ref(),
                extra_scalar_env: &extra_scalar_env,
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
                return finalize_interrupted(
                    ctx, "solve", canon, signal, detail, backends, inputs_doc,
                );
            }
            ReevalOutcome::Failed(reason) => {
                verdict = Verdict::Undetermined;
                summary = format!(
                    "`{}` candidate ({assigns_desc}) failed independent reevaluation: {reason}",
                    ch.qname
                );
                candidates.clear();
                findings = vec![make_undetermined_finding(
                    "f_whynot_reeval_failed",
                    UndeterminedCode::ApplicabilityConditionNotMet,
                    reason.clone(),
                    reason.clone(),
                    &[],
                )];
                app_checks.push(ApplicabilityCheck {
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

    let applicability_satisfied = app_checks.iter().all(|c| c.passed);

    finalize_compute_outcome(
        ctx,
        cache_key,
        ComputeOutcomeArgs {
            command: "solve",
            canonical_args: canon,
            verdict,
            interrupt_kind: None,
            summary,
            findings,
            candidates,
            missing_slots: mslots,
            next_actions,
            scope_kind: if is_alg {
                ProofScopeKind::ExactAlgebraicModel
            } else {
                ProofScopeKind::PartialEvaluation
            },
            backends_used: backends,
            applicability_satisfied,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified,
            caveat: "why-not evaluates a complete-patch query (unspecified slots stay at baseline) against fix, allow, goal, invertible, and required invariants".to_owned(),
            applicability_checks: app_checks,
            certificates: BTreeMap::from([(
                "why_not".to_owned(),
                WireJson::obj([
                    ("change", WireJson::Str(ch.qname.clone())),
                    ("snapshot", WireJson::Str(snap_id.to_owned())),
                    ("verdict", WireJson::Str(verdict.as_str().to_owned())),
                ]),
            )]),
            reevaluation_doc,
            inputs_doc,
        },
    )
}
