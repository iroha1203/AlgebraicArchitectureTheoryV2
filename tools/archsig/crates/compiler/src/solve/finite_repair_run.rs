//! `solve` 経路 1: 有限修復オーケストレーション・終端化・候補シリアライズ。

use super::SolveRequest;
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, actions_for_undetermined, eval_err_to_ir,
    finalize_compute_outcome, finalize_interrupted, make_resource_limit_finding,
};
use crate::solve::finite_repair::{
    FiniteRepairOptions, FiniteRepairSolution, FiniteRepairStatus, format_repair_assignments,
    format_repair_scope, solve_finite_repair_with_options,
};
use crate::solve::lower::{EntityTupleError, resolve_entity_tuples};
use archsig_eval::{EvalError, SlotKey};
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    ApplicabilityCheck, BackendKind, CandidateEntry, EvidenceDoc, Finding, FindingCode,
    FindingKind, HumanGate, IrChange, IrResult, NextAction, ProofScopeKind, ResourceLimitInfo,
    ResponseEnvelope, Severity, UndeterminedCode, Verdict, WireJson, encode_ir_value,
};
use archsig_lang::check::schema::ResolvedType;
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn run_finite_repair_path(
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
    ]);
    // `--bind` の事前整合検査
    if !req.bindings.is_empty() {
        let snap = &ctx.ir.object_model.snapshots[snap_id];
        let ent_params: Vec<(String, ResolvedType)> = ch
            .params
            .iter()
            .filter(|(_, t)| {
                matches!(
                    t,
                    ResolvedType::Entity(_)
                        | ResolvedType::Ref(_)
                        | ResolvedType::Owned { .. }
                        | ResolvedType::Arrow(_)
                )
            })
            .cloned()
            .collect();
        match resolve_entity_tuples(
            snap_id,
            snap,
            &ent_params,
            &req.bindings,
            ctx.ir.limits.max_enum_points,
        ) {
            Ok(_) => {}
            Err(EntityTupleError::Usage(e)) => return Err(e),
            Err(EntityTupleError::LimitExceeded { max_pts, actual }) => {
                return finalize_finite_undetermined(FiniteUndetArgs {
                    ctx,
                    snap_id,
                    canon,
                    cache_key,
                    change_qname: &ch.qname,
                    targets: &req.targets,
                    bindings: &req.bindings,
                    code: UndeterminedCode::ResourceLimitExceeded,
                    limit_info: Some(archsig_ir::ResourceLimitInfo::new(
                        "max_enum_points",
                        max_pts as u64,
                        actual as u64,
                    )),
                    detail: format!(
                        "entity tuple count {actual} exceeds max_enum_points={max_pts}"
                    ),
                    missing_slots: &BTreeSet::new(),
                    inputs_doc: inputs_doc.clone(),
                });
            }
        }
    }

    let outcome = match solve_finite_repair_with_options(
        ctx.ir,
        &ch.qname,
        Some(snap_id),
        &req.targets,
        &req.bindings,
        FiniteRepairOptions {
            max_candidates: req.max_candidates(),
            base_overlay: None,
            law_module: req.law_module.as_deref(),
            require_complete: false,
        },
        Some(ctx.control),
    ) {
        Ok(o) => o,
        Err(EvalError::Interrupted { signal, detail }) => {
            return finalize_interrupted(
                ctx,
                "solve",
                canon,
                signal,
                detail,
                vec![BackendKind::FiniteRepair],
                inputs_doc.clone(),
            );
        }
        Err(EvalError::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
            ..
        }) => {
            return finalize_finite_undetermined(FiniteUndetArgs {
                ctx,
                snap_id,
                canon,
                cache_key,
                change_qname: &ch.qname,
                targets: &req.targets,
                bindings: &req.bindings,
                code,
                limit_info,
                detail,
                missing_slots: &missing_slots,
                inputs_doc: inputs_doc.clone(),
            });
        }
        Err(e) => return Err(eval_err_to_ir(e)),
    };

    match outcome.status {
        FiniteRepairStatus::Established {
            solutions,
            minimal_scopes,
            unique,
        } => {
            let cap = req.max_candidates().unwrap_or(solutions.len());
            let candidates: Vec<CandidateEntry> = solutions
                .iter()
                .take(cap)
                .enumerate()
                .map(|(idx, s)| finite_solution_to_candidate(idx, s))
                .collect();
            let all_ok = solutions.iter().all(|s| s.reevaluation_verified);
            let min_scope_wires: Vec<WireJson> = minimal_scopes
                .iter()
                .map(|sc| WireJson::Str(format_repair_scope(sc)))
                .collect();
            let mut certs = BTreeMap::new();
            certs.insert(
                "finite_repair".to_owned(),
                WireJson::obj([
                    ("unique", WireJson::Bool(unique)),
                    ("total_solutions", WireJson::Nat(solutions.len() as u64)),
                    ("minimal_scopes", WireJson::Arr(min_scope_wires)),
                ]),
            );
            let fcr_cert =
                match crate::solve::part7_groupoid::build_finite_carrier_reconstruction_cert(
                    ctx, &solutions,
                ) {
                    Ok(c) => c,
                    Err(archsig_eval::EvalError::Interrupted { signal, detail }) => {
                        return finalize_interrupted(
                            ctx,
                            "solve",
                            canon,
                            signal,
                            detail,
                            vec![BackendKind::FiniteRepair],
                            inputs_doc,
                        );
                    }
                    Err(e) => return Err(crate::shigure_bridge::eval_err_to_ir(e)),
                };
            certs.insert("finite_carrier_reconstruction".to_owned(), fcr_cert);
            let next_actions = if solutions.len() > 1 {
                vec![NextAction::AskHuman {
                    gate: HumanGate::ChooseAmongSolutions,
                    options: (0..candidates.len()).map(|i| format!("#{i}")).collect(),
                    reason: format!(
                        "{} finite repair candidates satisfy all targets; choose one",
                        solutions.len()
                    ),
                }]
            } else {
                Vec::new()
            };
            let first_label = candidates
                .first()
                .map(|c| format!("; #0: {}", c.label))
                .unwrap_or_default();
            finalize_compute_outcome(
                ctx,
                cache_key,
                ComputeOutcomeArgs {
                    command: "solve",
                    canonical_args: canon,
                    verdict: Verdict::Established,
                    interrupt_kind: None,
                    summary: format!(
                        "{}: found {} finite repair candidate(s) (unique={unique}, {} minimal scope(s)){first_label}",
                        ch.qname,
                        solutions.len(),
                        minimal_scopes.len()
                    ),
                    findings: Vec::new(),
                    candidates,
                    missing_slots: Vec::new(),
                    next_actions,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    backends_used: vec![BackendKind::FiniteRepair],
                    applicability_satisfied: true,
                    bounded: false,
                    vacuously_true_empty_fiber: false,
                    reevaluation_verified: all_ok,
                    caveat:
                        "exact finite-domain enumeration with independent invariant reevaluation"
                            .to_owned(),
                    applicability_checks: vec![ApplicabilityCheck {
                        name: "finite_domain_repair".to_owned(),
                        passed: true,
                        detail: format!("evaluated {} candidate solutions", solutions.len()),
                    }],
                    certificates: certs,
                    reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(all_ok))]),
                    inputs_doc: inputs_doc.clone(),
                },
            )
        }
        FiniteRepairStatus::Refuted { detail } => {
            let mut findings = vec![Finding {
                id: "f_fin_ref".to_owned(),
                kind: FindingKind::Obstruction,
                severity: Severity::Blocking,
                code: FindingCode::Domain(archsig_ir::DomainFindingCode::FiniteRepairUnsatisfiable),
                title: format!("`{}` の有限修復候補は存在しません", ch.qname),
                detail: WireJson::obj([("detail", WireJson::Str(detail.clone()))]),
                locations: Vec::new(),
            }];
            let mut ref_certs = BTreeMap::new();
            ref_certs.insert(
                "finite_repair".to_owned(),
                WireJson::obj([("unsatisfiable", WireJson::Bool(true))]),
            );
            ref_certs.insert(
                "finite_carrier_reconstruction".to_owned(),
                WireJson::obj([
                    (
                        "theorem",
                        WireJson::Str("SHIGURE_Thm_23.2_Finite".to_owned()),
                    ),
                    ("solvable", WireJson::Bool(false)),
                    ("all_candidates_eliminated", WireJson::Bool(true)),
                    ("refutation_witness", WireJson::Str(detail.clone())),
                    ("verified", WireJson::Bool(true)),
                ]),
            );
            match crate::solve::refuted_hints::collect_goal_pre_state_warnings(
                ctx.ir,
                ctx.control,
                snap_id,
                ch,
                &req.bindings,
                None,
            ) {
                Ok(warns) => findings.extend(warns),
                Err((sig, idetail)) => {
                    return finalize_interrupted(
                        ctx,
                        "solve",
                        canon,
                        sig,
                        idetail,
                        vec![BackendKind::BasicEval],
                        WireJson::obj([
                            ("change", WireJson::Str(ch.qname.clone())),
                            ("snapshot", WireJson::Str(snap_id.to_owned())),
                        ]),
                    );
                }
            }
            let mut next_actions = Vec::new();
            if let Ok((active_invs, _)) = crate::solve::lower::resolve_active_targets(
                ctx.ir,
                ch,
                &req.targets,
                req.law_module.as_deref(),
            ) {
                let active_names: Vec<String> =
                    active_invs.into_iter().map(|i| i.qname.clone()).collect();
                match crate::solve::refuted_hints::analyze_out_of_scope_subject_violations(
                    ctx,
                    snap_id,
                    ch,
                    req,
                    &active_names,
                    &ref_certs,
                ) {
                    Ok(Some((oos_finding, oos_actions))) => {
                        findings.push(oos_finding);
                        next_actions.extend(oos_actions);
                    }
                    Ok(None) => {}
                    Err((sig, idetail)) => {
                        return finalize_interrupted(
                            ctx,
                            "solve",
                            canon,
                            sig,
                            idetail,
                            vec![BackendKind::BasicEval],
                            WireJson::obj([
                                ("change", WireJson::Str(ch.qname.clone())),
                                ("snapshot", WireJson::Str(snap_id.to_owned())),
                            ]),
                        );
                    }
                }
            }
            next_actions.push(NextAction::AskHuman {
                gate: HumanGate::ReviewConstraintsOrScope,
                options: vec!["expand_allow_scope".to_owned(), "relax_goal".to_owned()],
                reason: "no finite assignment within `allow` scope satisfies all constraints"
                    .to_owned(),
            });
            finalize_compute_outcome(
                ctx,
                cache_key,
                ComputeOutcomeArgs {
                    command: "solve",
                    canonical_args: canon,
                    verdict: Verdict::Refuted,
                    interrupt_kind: None,
                    summary: detail,
                    findings,
                    candidates: Vec::new(),
                    missing_slots: Vec::new(),
                    next_actions,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    backends_used: vec![BackendKind::FiniteRepair],
                    applicability_satisfied: true,
                    bounded: false,
                    vacuously_true_empty_fiber: false,
                    reevaluation_verified: true,
                    caveat: "exhaustive finite search proved no valid assignment exists".to_owned(),
                    applicability_checks: Vec::new(),
                    certificates: ref_certs,
                    reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
                    inputs_doc: inputs_doc.clone(),
                },
            )
        }
        FiniteRepairStatus::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
        } => finalize_finite_undetermined(FiniteUndetArgs {
            ctx,
            snap_id,
            canon,
            cache_key,
            change_qname: &ch.qname,
            targets: &req.targets,
            bindings: &req.bindings,
            code,
            limit_info,
            detail,
            missing_slots: &missing_slots,
            inputs_doc,
        }),
    }
}

struct FiniteUndetArgs<'a> {
    ctx: &'a CompileCtx<'a>,
    snap_id: &'a str,
    canon: &'a str,
    cache_key: Option<&'a CommandCacheKey>,
    change_qname: &'a str,
    targets: &'a [String],
    bindings: &'a BTreeMap<String, (String, String)>,
    code: UndeterminedCode,
    limit_info: Option<ResourceLimitInfo>,
    detail: String,
    missing_slots: &'a std::collections::BTreeSet<SlotKey>,
    inputs_doc: WireJson,
}

fn finalize_finite_undetermined(
    args: FiniteUndetArgs<'_>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let FiniteUndetArgs {
        ctx,
        snap_id,
        canon,
        cache_key,
        change_qname,
        targets,
        bindings,
        code,
        limit_info,
        detail,
        missing_slots,
        inputs_doc,
    } = args;
    let mslots = crate::shigure_bridge::slot_keys_to_missing_slots(ctx.ir, snap_id, missing_slots);

    let qh_report = if code == UndeterminedCode::UnobservedDependency && !missing_slots.is_empty() {
        match crate::partial_quantifier::analyze_repair_quantifier_hierarchy(
            ctx,
            snap_id,
            change_qname,
            targets,
            bindings,
            missing_slots,
        )? {
            crate::partial_quantifier::QuantifierReportOutcome::Ready(r) => Some(*r),
            crate::partial_quantifier::QuantifierReportOutcome::Unavailable => None,
            crate::partial_quantifier::QuantifierReportOutcome::Interrupted(signal, det) => {
                return finalize_interrupted(
                    ctx,
                    "solve",
                    canon,
                    signal,
                    det,
                    vec![BackendKind::FiniteRepair, BackendKind::Partial],
                    inputs_doc.clone(),
                );
            }
        }
    } else {
        None
    };

    if let Some(qh) = &qh_report {
        if qh.detail.q_holds
            && let Some(sol) = &qh.common_unique_solution
        {
            let candidate = finite_solution_to_candidate(0, sol);
            let mut certs = BTreeMap::new();
            certs.insert("quantifier_hierarchy".to_owned(), qh.to_wire_json());
            certs.insert(
                "finite_repair".to_owned(),
                WireJson::obj([
                    ("unique", WireJson::Bool(true)),
                    ("total_solutions", WireJson::Nat(1)),
                    (
                        "minimal_scopes",
                        WireJson::Arr(vec![WireJson::Str(format_repair_scope(&sol.changed_scope))]),
                    ),
                ]),
            );
            return finalize_compute_outcome(
                ctx,
                cache_key,
                ComputeOutcomeArgs {
                    command: "solve",
                    canonical_args: canon,
                    verdict: Verdict::Established,
                    interrupt_kind: None,
                    summary: format!(
                        "{change_qname}: unique repair satisfies all {} completion(s) (Q=true); #0: {}",
                        qh.completion_count, candidate.label
                    ),
                    findings: Vec::new(),
                    candidates: vec![candidate],
                    missing_slots: mslots,
                    next_actions: Vec::new(),
                    scope_kind: ProofScopeKind::PartialEvaluation,
                    backends_used: vec![BackendKind::FiniteRepair, BackendKind::Partial],
                    applicability_satisfied: qh.checks.iter().all(|c| c.passed),
                    bounded: false,
                    vacuously_true_empty_fiber: false,
                    reevaluation_verified: sol.reevaluation_verified,
                    caveat:
                        "unique candidate satisfies all completions (quantifier hierarchy Q holds)"
                            .to_owned(),
                    applicability_checks: qh.checks.clone(),
                    certificates: certs,
                    reevaluation_doc: WireJson::obj([(
                        "checked",
                        WireJson::Bool(sol.reevaluation_verified),
                    )]),
                    inputs_doc: inputs_doc.clone(),
                },
            );
        }

        if qh.all_infeasible {
            let ref_detail = format!(
                "`{change_qname}` has no valid finite repair across all {} completion(s) (E=false)",
                qh.completion_count
            );
            let finding = Finding {
                id: "f_fin_ref".to_owned(),
                kind: FindingKind::Obstruction,
                severity: Severity::Blocking,
                code: FindingCode::Domain(archsig_ir::DomainFindingCode::FiniteRepairUnsatisfiable),
                title: format!("`{change_qname}` の有限修復候補は存在しません"),
                detail: WireJson::obj([("detail", WireJson::Str(ref_detail.clone()))]),
                locations: Vec::new(),
            };
            let mut certs = BTreeMap::new();
            certs.insert("quantifier_hierarchy".to_owned(), qh.to_wire_json());
            certs.insert(
                "finite_repair".to_owned(),
                WireJson::obj([("unsatisfiable", WireJson::Bool(true))]),
            );
            return finalize_compute_outcome(
                ctx,
                cache_key,
                ComputeOutcomeArgs {
                    command: "solve",
                    canonical_args: canon,
                    verdict: Verdict::Refuted,
                    interrupt_kind: None,
                    summary: ref_detail,
                    findings: vec![finding],
                    candidates: Vec::new(),
                    missing_slots: mslots,
                    next_actions: vec![NextAction::AskHuman {
                        gate: HumanGate::ReviewConstraintsOrScope,
                        options: vec!["expand_allow_scope".to_owned(), "relax_goal".to_owned()],
                        reason: "no finite assignment satisfies all constraints in any completion"
                            .to_owned(),
                    }],
                    scope_kind: ProofScopeKind::PartialEvaluation,
                    backends_used: vec![BackendKind::FiniteRepair, BackendKind::Partial],
                    applicability_satisfied: qh.checks.iter().all(|c| c.passed),
                    bounded: false,
                    vacuously_true_empty_fiber: false,
                    reevaluation_verified: true,
                    caveat: "exhaustive completion search proved no valid repair exists".to_owned(),
                    applicability_checks: qh.checks.clone(),
                    certificates: certs,
                    reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
                    inputs_doc: inputs_doc.clone(),
                },
            );
        }
    }

    let mut acts = Vec::new();
    match code {
        UndeterminedCode::UnobservedDependency => {
            let reason = match &qh_report {
                Some(qh)
                    if !qh.detail.required_slot_sets.is_empty()
                        && !qh.detail.required_slot_sets[0].is_empty() =>
                {
                    format!(
                        "unobserved slots block definitive solve verdict (minimal distinguishing set: [{}])",
                        qh.detail.required_slot_sets[0].join(", ")
                    )
                }
                _ => "unobserved slots block definitive solve verdict".to_owned(),
            };
            acts.push(NextAction::RunCommand {
                command: "archsig plan-obs --from <handle>".to_owned(),
                reason,
            });
            if let Some(qh) = &qh_report
                && let Some(first_set) = qh.detail.required_slot_sets.first()
            {
                for m in &mslots {
                    let lbl = format!("{}.{}.{}", m.snapshot, m.subject, m.field);
                    if first_set.contains(&lbl) {
                        acts.push(NextAction::RecordObservation {
                            snapshot: m.snapshot.clone(),
                            subject: m.subject.clone(),
                            field: m.field.clone(),
                            suggested_locations: m.suggested_locations.clone(),
                            reason: "minimal distinguishing slot in quantifier hierarchy"
                                .to_owned(),
                        });
                    }
                }
            }
        }
        UndeterminedCode::ResourceLimitExceeded => {
            acts.extend(actions_for_undetermined(
                UndeterminedCode::ResourceLimitExceeded,
                limit_info.as_ref(),
                &detail,
            ));
        }
        _ => {}
    }

    let mut certs = BTreeMap::new();
    let mut backends_used = vec![BackendKind::FiniteRepair];
    let mut applicability_checks = Vec::new();
    let mut applicability_ok = code == UndeterminedCode::UnobservedDependency;
    if let Some(qh) = qh_report {
        certs.insert("quantifier_hierarchy".to_owned(), qh.to_wire_json());
        backends_used.push(BackendKind::Partial);
        applicability_ok &= qh.checks.iter().all(|c| c.passed);
        applicability_checks = qh.checks;
    }

    let finding = if code == UndeterminedCode::ResourceLimitExceeded
        && let Some(info) = &limit_info
    {
        make_resource_limit_finding("f_fin_undet", detail.clone(), detail.clone(), info)
    } else if code == UndeterminedCode::GuardedOperationRequiresModelCheck {
        crate::shigure_bridge::make_guarded_undetermined_finding(
            "f_fin_undet",
            detail.clone(),
            detail.clone(),
            crate::shigure_bridge::collect_ir_guarded_operations(ctx.ir),
            Some(snap_id),
        )
    } else {
        let mut extras = vec![("change", WireJson::Str(change_qname.to_owned()))];
        if code == UndeterminedCode::UnobservedDependency || !mslots.is_empty() {
            extras.push((
                "missing_slots",
                WireJson::Arr(
                    crate::shigure_bridge::missing_slot_labels(&mslots)
                        .into_iter()
                        .map(WireJson::Str)
                        .collect(),
                ),
            ));
        }
        Finding {
            id: "f_fin_undet".to_owned(),
            kind: FindingKind::UndeterminedReason,
            severity: Severity::Blocking,
            code: FindingCode::Undetermined(code),
            title: detail.clone(),
            detail: archsig_ir::finding_detail::undetermined_detail_with_extras(
                code,
                detail.clone(),
                &extras,
            ),
            locations: Vec::new(),
        }
    };

    finalize_compute_outcome(
        ctx,
        cache_key,
        ComputeOutcomeArgs {
            command: "solve",
            canonical_args: canon,
            verdict: Verdict::Undetermined,
            interrupt_kind: None,
            summary: detail,
            findings: vec![finding],
            candidates: Vec::new(),
            missing_slots: mslots,
            next_actions: acts,
            scope_kind: ProofScopeKind::PartialEvaluation,
            backends_used,
            applicability_satisfied: applicability_ok,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: false,
            caveat: "finite repair could not conclude definitively".to_owned(),
            applicability_checks,
            certificates: certs,
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
            inputs_doc,
        },
    )
}

fn finite_solution_to_candidate(idx: usize, s: &FiniteRepairSolution) -> CandidateEntry {
    let assign_json: Vec<WireJson> = s
        .assignments
        .iter()
        .map(|((subj, field), val)| {
            WireJson::obj([
                ("subject", WireJson::Str(subj.clone())),
                ("field", WireJson::Str(field.clone())),
                ("value", encode_ir_value(val)),
            ])
        })
        .collect();
    let scope_json: Vec<WireJson> = s
        .changed_scope
        .iter()
        .map(|(subj, field)| WireJson::Str(format!("{subj}.{field}")))
        .collect();
    CandidateEntry {
        index: idx,
        kind: "repair".to_owned(),
        label: if s.assignments.is_empty() {
            "noop".to_owned()
        } else {
            format_repair_assignments(&s.assignments)
        },
        cost: Some(s.total_cost.to_display_string()),
        payload: WireJson::obj([
            ("snapshot", WireJson::Str(s.snapshot_id.clone())),
            ("assignments", WireJson::Arr(assign_json)),
            ("changed_scope", WireJson::Arr(scope_json)),
            (
                "total_cost",
                WireJson::Str(s.total_cost.to_display_string()),
            ),
            (
                "reevaluation_verified",
                WireJson::Bool(s.reevaluation_verified),
            ),
        ]),
    }
}
