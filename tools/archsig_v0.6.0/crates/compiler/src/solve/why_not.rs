//! `archsig solve --change <Change> --why-not <assign>`：指定割当に対する制約違反（`fix` / `allow` / `goal` / `invertible` / `invariant`）の特定。

use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, build_limit_actions_from_code, eval_err_to_ir,
    finalize_compute_outcome, finalize_interrupted, make_undetermined_finding,
    slot_keys_to_missing_slots,
};
use crate::solve::SolveRequest;
use crate::solve::lower::{LoweredSolveProblem, SolveLowerOutcome, lower_solve_problem};
use crate::solve::restore::{eval_poly_expr_at, is_unit_scalar, scalar_to_typed_ir_value};
use crate::solve::why_not_alg::{AlgReachability, check_algebraic_allow_reachability};
use archsig_eval::repair::{format_repair_assignments, format_repair_scope};
use archsig_eval::{
    ChangeSlotInfoOutcome, EvalError, FiniteOverlayCheckOutcome, InvariantStatus,
    OverlayGoalCheckArgs, SlotKey, SnapshotOverlay, VerifyEvalOptions,
    check_fixed_views_and_goals_on_overlay, collect_change_slot_info, collect_effective_targets,
    collect_fixed_slots, encode_opt_ir_value, evaluate_invariants, format_ir_value,
    normalize_value_for_type, values_equal,
};
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, FieldState, Finding, FindingKind, IrChange, IrError,
    IrResult, IrValue, ProofScopeKind, ResponseEnvelope, Severity, UndeterminedCode, Verdict,
    WireJson,
};
use archsig_lang::check::schema::ResolvedType;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, PartialEq, Eq)]
struct NormAssign {
    subject: String,
    field: String,
    value: Option<IrValue>,
    raw_repr: String,
    changed_from_baseline: bool,
}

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
        IrError::invalid(
            "unknown_snapshot",
            format!("unknown snapshot `{snap_id}`"),
        )
    })?;

    let mut norm_assigns = Vec::with_capacity(req.why_not.len());
    let mut ov = SnapshotOverlay::default();
    let mut assign_map: BTreeMap<(String, String), Option<IrValue>> = BTreeMap::new();
    let mut ov_json_items = Vec::with_capacity(req.why_not.len());

    for a in &req.why_not {
        let subj = snap.subjects.get(&a.subject).ok_or_else(|| {
            IrError::invalid(
                "unknown_subject",
                format!("unknown subject `{}` in snapshot `{snap_id}`", a.subject),
            )
        })?;
        let base_state = subj.fields.get(&a.field);
        let field_ty = base_state.map(|st| match st {
            FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty,
        });
        let norm_val = match (&a.value, field_ty) {
            (Some(v), Some(ty)) => Some(normalize_value_for_type(v, ty)),
            (Some(v), None) => Some(v.clone()),
            (None, _) => None,
        };
        let changed = match (base_state, &norm_val) {
            (Some(FieldState::Known { value: bv, ty, .. }), Some(nv)) => {
                let bnorm = normalize_value_for_type(bv, ty);
                !values_equal(&bnorm, nv)
            }
            (Some(FieldState::Known { .. }), None) => true,
            (Some(FieldState::Missing { .. }) | None, Some(_)) => true,
            (Some(FieldState::Missing { .. }) | None, None) => false,
        };
        let ov_key = (a.subject.clone(), a.field.clone());
        match &norm_val {
            Some(v) => ov.insert_known(ov_key.clone(), v.clone()),
            None => ov.insert_missing(ov_key.clone()),
        }
        assign_map.insert(ov_key, norm_val.clone());
        ov_json_items.push(WireJson::obj([
            ("subject", WireJson::Str(a.subject.clone())),
            ("field", WireJson::Str(a.field.clone())),
            ("value", encode_opt_ir_value(norm_val.as_ref())),
        ]));
        norm_assigns.push(NormAssign {
            subject: a.subject.clone(),
            field: a.field.clone(),
            value: norm_val,
            raw_repr: a.raw_repr.clone(),
            changed_from_baseline: changed,
        });
    }

    let is_alg = crate::solve::needs_algebraic_solver(ch);
    let mut backends = vec![BackendKind::BasicEval];
    if is_alg {
        backends.push(BackendKind::ShigureSolve);
    }
    let mut violation_findings = Vec::new();
    let mut undet_findings = Vec::new();
    let mut missing_all: BTreeSet<SlotKey> = BTreeSet::new();
    let mut next_actions = Vec::new();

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
            return finalize_interrupted(
                ctx,
                "solve",
                canon,
                signal,
                detail,
                backends,
                inputs_doc,
            );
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

    let mut extra_scalar_env: BTreeMap<String, IrValue> = BTreeMap::new();
    let mut lowered_prob: Option<LoweredSolveProblem> = None;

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
        if !is_alg
            && let Some(info) = &slot_info_opt
        {
            if let Some(allowed) = info.allow_domains.get(&key) {
                let in_range = a
                    .value
                    .as_ref()
                    .is_some_and(|v| allowed.iter().any(|av| values_equal(av, v)));
                if !in_range {
                    let allowed_strs: Vec<String> =
                        allowed.iter().map(format_ir_value).collect();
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

                match check_algebraic_allow_reachability(ctx, &prob, &assign_map) {
                    AlgReachability::Reachable(param_lits) => {
                        for (pname, lit) in &param_lits {
                            let pty = ch
                                .params
                                .iter()
                                .find(|(n, _)| n == pname)
                                .map(|(_, t)| t.clone())
                                .unwrap_or(ResolvedType::Q);
                            extra_scalar_env
                                .insert(pname.clone(), scalar_to_typed_ir_value(lit, &pty));
                        }
                        for (idx, inv_c) in prob.invertibles.iter().enumerate() {
                            match eval_poly_expr_at(&inv_c.poly, &param_lits, &prob.domain) {
                                Ok(val) if !is_unit_scalar(&val, &prob.domain) => {
                                    let msg = format!(
                                        "assignment violates invertible unit constraint `{}`",
                                        inv_c.label
                                    );
                                    violation_findings.push(Finding {
                                        id: format!("f_whynot_invertible_{idx}"),
                                        kind: FindingKind::Obstruction,
                                        severity: Severity::Blocking,
                                        code: "why_not_goal_violated".to_owned(),
                                        title: msg.clone(),
                                        detail: archsig_ir::finding_detail::why_not_goal_detail(
                                            "invertible",
                                            &inv_c.label,
                                            msg,
                                        ),
                                        locations: inv_c.locations.clone(),
                                    });
                                }
                                Ok(_) => {}
                                Err(err_msg) => {
                                    undet_findings.push(make_undetermined_finding(
                                        format!("f_whynot_invertible_undet_{idx}"),
                                        UndeterminedCode::NonlinearPointExistenceOutOfScope,
                                        err_msg.clone(),
                                        err_msg,
                                        &[],
                                    ));
                                }
                            }
                        }
                    }
                    AlgReachability::Unreachable(detail) => {
                        let rep = norm_assigns
                            .iter()
                            .find(|a| {
                                prob.allow_slots
                                    .iter()
                                    .any(|s| s.subject_id == a.subject && s.field_name == a.field)
                            })
                            .unwrap_or(&norm_assigns[0]);
                        violation_findings.push(Finding {
                            id: "f_whynot_alg_unreach".to_owned(),
                            kind: FindingKind::Obstruction,
                            severity: Severity::Blocking,
                            code: "why_not_allow_out_of_scope".to_owned(),
                            title: detail.clone(),
                            detail: archsig_ir::finding_detail::why_not_allow_detail(
                                "algebraic_allow_unreachable",
                                &rep.subject,
                                &rep.field,
                                display_opt_val(rep.value.as_ref()),
                                None,
                                detail,
                            ),
                            locations: Vec::new(),
                        });
                    }
                    AlgReachability::Undetermined { code, detail } => {
                        if code == UndeterminedCode::ResourceLimitExceeded {
                            next_actions.extend(build_limit_actions_from_code(ctx.ir, code, &detail));
                        }
                        undet_findings.push(make_undetermined_finding(
                            "f_whynot_alg_undet",
                            code,
                            detail.clone(),
                            detail,
                            &[],
                        ));
                    }
                    AlgReachability::Interrupted { signal, detail } => {
                        return finalize_interrupted(
                            ctx,
                            "solve",
                            canon,
                            signal,
                            detail,
                            backends,
                            inputs_doc,
                        );
                    }
                }
                lowered_prob = Some(*prob);
            }
            SolveLowerOutcome::Interrupted { signal, detail } => {
                return finalize_interrupted(
                    ctx,
                    "solve",
                    canon,
                    signal,
                    detail,
                    backends,
                    inputs_doc,
                );
            }
            SolveLowerOutcome::Undetermined {
                code,
                detail,
                missing_slots,
                ..
            } => {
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
    }

    let when_tuples = match &slot_info_opt {
        Some(info) => info.when_active_tuples.as_deref(),
        None => Some(&[][..]),
    };
    match check_fixed_views_and_goals_on_overlay(OverlayGoalCheckArgs {
        ir: ctx.ir,
        snap_id,
        ch,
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
            for (i, vq) in failed_views.into_iter().enumerate() {
                let msg = format!("assignment fails to preserve `fix` view `{vq}`");
                violation_findings.push(Finding {
                    id: format!("f_whynot_fix_view_{i}"),
                    kind: FindingKind::Violation,
                    severity: Severity::Blocking,
                    code: "why_not_fix_violated".to_owned(),
                    title: msg.clone(),
                    detail: archsig_ir::finding_detail::why_not_fix_detail("view", vq, msg),
                    locations: Vec::new(),
                });
            }
            for (i, gexpr) in failed_goals.into_iter().enumerate() {
                let msg = format!("assignment violates `goal` condition `{gexpr}`");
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
        Ok(FiniteOverlayCheckOutcome::Undetermined {
            code,
            detail,
            missing_slots,
        }) => {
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
                "f_whynot_goal_eval_undet",
                code,
                detail.clone(),
                detail,
                &ms,
            ));
        }
        Err(e) => return Err(eval_err_to_ir(e)),
    }

    let eff_targets = match (
        slot_info_opt.as_ref().map(|i| i.effective_targets.clone()),
        lowered_prob.as_ref().map(|p| p.active_targets.clone()),
    ) {
        (Some(t), _) | (None, Some(t)) => t,
        (None, None) => collect_effective_targets(ctx.ir, ch, &req.targets).map_err(eval_err_to_ir)?,
    };

    let eval_res = evaluate_invariants(
        ctx.ir,
        &VerifyEvalOptions {
            snapshot: Some(snap_id.to_owned()),
            targets: eff_targets,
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

    let assigns_desc = norm_assigns
        .iter()
        .map(|a| a.raw_repr.clone())
        .collect::<Vec<_>>()
        .join(", ");

    let (verdict, summary, findings, candidates, mslots) = if !violation_findings.is_empty() {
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
        let mut concrete_assigns = BTreeMap::new();
        let mut scope = BTreeSet::new();
        for a in &norm_assigns {
            if let Some(v) = &a.value {
                concrete_assigns.insert((a.subject.clone(), a.field.clone()), v.clone());
            }
            if a.changed_from_baseline {
                scope.insert((a.subject.clone(), a.field.clone()));
            }
        }
        let payload = WireJson::obj([
            ("snapshot", WireJson::Str(snap_id.to_owned())),
            ("assignments", WireJson::Arr(ov_json_items)),
            (
                "scope",
                WireJson::Arr(
                    scope
                        .iter()
                        .map(|(s, f)| WireJson::Str(format!("{s}.{f}")))
                        .collect(),
                ),
            ),
        ]);
        let label = if concrete_assigns.is_empty() {
            assigns_desc.clone()
        } else {
            format!(
                "assign {} [scope: {}]",
                format_repair_assignments(&concrete_assigns),
                format_repair_scope(&scope)
            )
        };
        (
            Verdict::Established,
            format!(
                "`{}` accepts assignment ({assigns_desc}): all fix/allow/goal/invariant checks satisfied",
                ch.qname
            ),
            Vec::new(),
            vec![CandidateEntry {
                index: 0,
                kind: "repair_candidate".to_owned(),
                label,
                cost: Some("0".to_owned()),
                payload,
            }],
            Vec::new(),
        )
    };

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
            applicability_satisfied: verdict != Verdict::Undetermined,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: verdict != Verdict::Undetermined,
            caveat: "why-not evaluation checks specific assigned slot(s) against fix, allow, goal, and required invariants".to_owned(),
            applicability_checks: Vec::new(),
            certificates: BTreeMap::from([(
                "why_not".to_owned(),
                WireJson::obj([
                    ("change", WireJson::Str(ch.qname.clone())),
                    ("snapshot", WireJson::Str(snap_id.to_owned())),
                    ("verdict", WireJson::Str(verdict.as_str().to_owned())),
                ]),
            )]),
            reevaluation_doc: WireJson::obj([(
                "checked",
                WireJson::Bool(verdict != Verdict::Undetermined),
            )]),
            inputs_doc,
        },
    )
}

fn display_opt_val(val: Option<&IrValue>) -> String {
    val.map_or_else(|| "missing".to_owned(), format_ir_value)
}
