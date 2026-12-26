//! 経路 6: `solve --optimize scope,cost` → `repair_obs`（保存則・整数十分性・パレート前線）。

use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, actions_for_undetermined, build_shigure_provenance,
    eval_err_to_ir, finalize_compute_outcome, finalize_interrupted,
    make_guarded_undetermined_finding, make_resource_limit_finding, map_silence_reason,
    raw_slots_to_keys, run_shigure_guarded, run_shigure_validated, shigure_checks_to_ir,
    silence_reason_guarded_operations, silence_reason_limit_info, silence_reason_unobserved_slots,
    slot_keys_to_missing_slots,
};
use crate::solve::SolveRequest;
use crate::solve::optimize_lower::{OptimizeLowerErr, build_symbolic_optimize_model};
use crate::solve::optimize_verify::{
    ParetoVerifyOutcome, QueryCollectCtx, collect_optimize_queries, verify_pareto_front_at_v0,
};
use archsig_eval::EvalError;
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, Finding, FindingCode, FindingKind, HumanGate,
    IrChange, IrResult, NextAction, ProofScopeKind, ResourceLimitInfo, ResponseEnvelope, Severity,
    UndeterminedCode, Verdict, WireJson,
};
use archsig_shigure::ir::provenance::{MathClause, OriginKind, Provenance, SourceRef};
use archsig_shigure::ir::repair_obs::{CheckedRepairObsTask, RepairObsTaskSpec};
use archsig_shigure::ir::result::Verdict as ShVerdict;
use archsig_shigure::solver::solve_repair_obs_task;
use std::collections::{BTreeMap, BTreeSet};

pub fn run_solve_optimize(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    ch: &IrChange,
    canon: &str,
    cache_key: Option<&CommandCacheKey>,
    req: &SolveRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let crate::solve::SolveMode::Optimize {
        axes,
        max_candidates: _,
    } = &req.mode
    else {
        return Err(archsig_ir::IrError::usage(
            "invalid_mode",
            "expected optimize solve mode",
        ));
    };
    let inputs_doc = WireJson::obj([
        ("change", WireJson::Str(ch.qname.clone())),
        ("snapshot", WireJson::Str(snap_id.to_owned())),
        (
            "optimize",
            WireJson::Arr(axes.iter().cloned().map(WireJson::Str).collect()),
        ),
    ]);

    if let Some(res) = try_run_finite_optimize(ctx, snap_id, ch, canon, cache_key, req)? {
        return Ok(res);
    }

    let prob = match crate::solve::lower::lower_solve_problem_in_module(
        ctx.ir,
        snap_id,
        ch,
        &req.targets,
        req.law_module.as_deref(),
        &req.bindings,
        ctx.control,
    )? {
        crate::solve::lower::SolveLowerOutcome::Ready(p) => p,
        crate::solve::lower::SolveLowerOutcome::Interrupted { signal, detail } => {
            return finalize_interrupted(
                ctx,
                "solve",
                canon,
                signal,
                detail,
                vec![BackendKind::RepairObs],
                inputs_doc,
            );
        }
        crate::solve::lower::SolveLowerOutcome::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
            ..
        } => {
            let acts = undet_actions_for_opt(code, &detail, limit_info.as_ref());
            return finalize_opt_undet(OptUndetArgs {
                ctx,
                snap_id,
                canon,
                cache_key,
                ch,
                code,
                limit_info,
                detail,
                missing_slots,
                guarded_operations: Vec::new(),
                acts,
                inputs_doc,
            });
        }
    };

    if prob.allow_slots.is_empty() {
        return finalize_opt_undet(OptUndetArgs {
            ctx,
            snap_id,
            canon,
            cache_key,
            ch,
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            limit_info: None,
            detail: format!(
                "change `{}` has no mutable `allow` slots for `--optimize`",
                ch.qname
            ),
            missing_slots: BTreeSet::new(),
            guarded_operations: Vec::new(),
            acts: Vec::new(),
            inputs_doc,
        });
    }

    if !prob.inequalities_le_zero.is_empty() || !prob.invertibles.is_empty() {
        return finalize_opt_undet(OptUndetArgs {
            ctx,
            snap_id,
            canon,
            cache_key,
            ch,
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            limit_info: None,
            detail: "`--optimize` requires closed affine equalities without inequalities or `invertible`"
                .to_owned(),
            missing_slots: BTreeSet::new(),
            guarded_operations: Vec::new(),
            acts: Vec::new(),
            inputs_doc,
        });
    }

    if let Some(arun) = crate::solve::ariadne_solve::try_ariadne_optimize_scope_from_prob(
        ctx, &prob, canon, cache_key, req,
    )? {
        return Ok((arun.envelope, arun.evidence));
    }

    let mut prov = build_shigure_provenance(ctx.ir, vec![MathClause::AatCh21Thm21Dot34]);
    let default_origin = prov
        .origins
        .first()
        .cloned()
        .unwrap_or_else(|| SourceRef::new("solve_optimize", OriginKind::StaticAnalysis));
    if prov.origins.is_empty() {
        prov = Provenance::new(
            vec![default_origin.clone()],
            vec![MathClause::AatCh21Thm21Dot34],
        );
    }

    let model = match build_symbolic_optimize_model(
        ctx,
        ch,
        &prob,
        &default_origin,
        |input_slots, input_idx_map, input_vars, orig| {
            collect_optimize_queries(&QueryCollectCtx {
                ctx,
                ch,
                prob: &prob,
                input_slots,
                input_idx_map,
                input_vars,
                default_origin: orig,
            })
        },
    ) {
        Ok(m) => m,
        Err(OptimizeLowerErr::Interrupted { signal, detail }) => {
            return finalize_interrupted(
                ctx,
                "solve",
                canon,
                signal,
                detail,
                vec![BackendKind::RepairObs],
                inputs_doc,
            );
        }
        Err(OptimizeLowerErr::Undetermined {
            code,
            detail,
            missing_slots,
            limit_info,
        }) => {
            let acts = undet_actions_for_opt(code, &detail, limit_info.as_ref());
            return finalize_opt_undet(OptUndetArgs {
                ctx,
                snap_id,
                canon,
                cache_key,
                ch,
                code,
                limit_info,
                detail,
                missing_slots,
                guarded_operations: Vec::new(),
                acts,
                inputs_doc,
            });
        }
    };

    let task = RepairObsTaskSpec {
        name: format!("opt:{}", ch.qname),
        coeff_domain: prob.domain.clone(),
        adaptive: None,
        conservation: model.conservation.clone(),
        integer_sufficiency: model.integer_sufficiency.clone(),
        overwrite_pareto: Some(model.pareto.clone()),
        provenance: prov,
        undeclared_unobserved_slots: Vec::new(),
    };

    let checked = match run_shigure_validated(ctx.ir, ctx.control, "repair_obs_validation", || {
        CheckedRepairObsTask::validate(task)
    }) {
        Ok(c) => c,
        Err(EvalError::Interrupted { signal, detail }) => {
            return finalize_interrupted(
                ctx,
                "solve",
                canon,
                signal,
                detail,
                vec![BackendKind::RepairObs],
                inputs_doc,
            );
        }
        Err(EvalError::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
            guarded_operations,
        }) => {
            let acts = actions_for_undetermined(code, limit_info.as_ref(), &detail);
            return finalize_opt_undet(OptUndetArgs {
                ctx,
                snap_id,
                canon,
                cache_key: None,
                ch,
                code,
                limit_info,
                detail,
                missing_slots,
                guarded_operations,
                acts,
                inputs_doc,
            });
        }
        Err(e) => {
            return finalize_opt_undet(OptUndetArgs {
                ctx,
                snap_id,
                canon,
                cache_key,
                ch,
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: format!("repair_obs spec validation failed: {e}"),
                missing_slots: BTreeSet::new(),
                guarded_operations: Vec::new(),
                acts: Vec::new(),
                inputs_doc,
            });
        }
    };

    let sh_out = match run_shigure_guarded(ctx.ir, ctx.control, || solve_repair_obs_task(&checked))
    {
        Ok(o) => o,
        Err(EvalError::Interrupted { signal, detail }) => {
            return finalize_interrupted(
                ctx,
                "solve",
                canon,
                signal,
                detail,
                vec![BackendKind::RepairObs],
                inputs_doc,
            );
        }
        Err(EvalError::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
            guarded_operations,
        }) => {
            let acts = actions_for_undetermined(code, limit_info.as_ref(), &detail);
            return finalize_opt_undet(OptUndetArgs {
                ctx,
                snap_id,
                canon,
                cache_key: None,
                ch,
                code,
                limit_info,
                detail,
                missing_slots,
                guarded_operations,
                acts,
                inputs_doc,
            });
        }
        Err(e) => return Err(eval_err_to_ir(e)),
    };

    let checks = shigure_checks_to_ir(&sh_out.applicability);
    let mut certs = BTreeMap::new();
    let mut candidates = Vec::new();
    let mut findings = Vec::new();
    let mut internal_ok = true;
    let mut pareto_scope_edges: Vec<(String, Vec<String>)> = Vec::new();

    if let Some(ro) = &sh_out.repair_obs() {
        certs.insert("repair_obs".to_owned(), ro.to_json());
        if let Some(cons) = &ro.conservation {
            let c_ok = cons.complex_condition_verified
                && cons.scopes.iter().all(|s| {
                    s.field_identity_verified != Some(false)
                        && s.group_identity_verified != Some(false)
                });
            if !c_ok {
                internal_ok = false;
            }
        }
        if let Some(isuf) = &ro.integer_sufficiency {
            if !isuf.snf_verified {
                internal_ok = false;
            }
            if !isuf.decidability_sufficient || !isuf.concrete_output_sufficient {
                findings.push(Finding {
                    id: "f_opt_int_suf".to_owned(),
                    kind: FindingKind::Obstruction,
                    severity: Severity::Warning,
                    code: FindingCode::Domain(
                        archsig_ir::DomainFindingCode::IntegerObservationInsufficient,
                    ),
                    title: format!(
                        "整数観測十分性: 可解性判定={} / 具体出力={}",
                        isuf.decidability_sufficient, isuf.concrete_output_sufficient
                    ),
                    detail: isuf.to_json(),
                    locations: Vec::new(),
                });
            }
        }
        if let Some(pareto) = &ro.overwrite_pareto {
            if !pareto.linear_invertibility_verified
                || !pareto.face_linear_compatibility_verified
                || !pareto.scope_evaluations.iter().all(|s| s.reeval_verified)
            {
                internal_ok = false;
            }
            for (idx, pt) in pareto.pareto_front.iter().enumerate() {
                let s_edges = model
                    .pareto
                    .scopes
                    .iter()
                    .find(|s| s.id == pt.scope_id)
                    .map(|s| s.edges.clone())
                    .unwrap_or_default();
                pareto_scope_edges.push((pt.scope_id.clone(), s_edges));
                let query_set: Vec<WireJson> = pt
                    .optimal_query_set
                    .iter()
                    .cloned()
                    .map(WireJson::Str)
                    .collect();
                candidates.push(CandidateEntry {
                    index: idx,
                    kind: "pareto_point".to_owned(),
                    label: format!(
                        "{} (scope_cost={}, obs_cost={})",
                        pt.scope_id, pt.scope_cost, pt.min_observation_cost
                    ),
                    cost: Some(format!("{}+{}", pt.scope_cost, pt.min_observation_cost)),
                    payload: WireJson::obj([
                        ("scope_id", WireJson::Str(pt.scope_id.clone())),
                        ("scope_cost", WireJson::Str(pt.scope_cost.clone())),
                        (
                            "min_observation_cost",
                            WireJson::Str(pt.min_observation_cost.clone()),
                        ),
                        (
                            "supported_by_positive_weights",
                            WireJson::Bool(pt.supported_by_positive_weights),
                        ),
                        ("optimal_query_set", WireJson::Arr(query_set)),
                    ]),
                });
            }
        }
    }

    let (concrete_ok, reeval_doc) =
        match verify_pareto_front_at_v0(ctx, &prob, &model, &pareto_scope_edges) {
            ParetoVerifyOutcome::Done { all_ok, doc } => (all_ok, doc),
            ParetoVerifyOutcome::Interrupted { signal, detail } => {
                return finalize_interrupted(
                    ctx,
                    "solve",
                    canon,
                    signal,
                    detail,
                    vec![BackendKind::RepairObs],
                    inputs_doc,
                );
            }
            ParetoVerifyOutcome::Undetermined {
                code,
                limit_info,
                detail,
                missing_slots,
            } => {
                let acts = undet_actions_for_opt(code, &detail, limit_info.as_ref());
                return finalize_opt_undet(OptUndetArgs {
                    ctx,
                    snap_id,
                    canon,
                    cache_key,
                    ch,
                    code,
                    limit_info,
                    detail,
                    missing_slots,
                    guarded_operations: Vec::new(),
                    acts,
                    inputs_doc,
                });
            }
        };
    let reeval_verified = internal_ok && concrete_ok;

    match &sh_out.verdict {
        ShVerdict::Established => {
            if !reeval_verified {
                return finalize_opt_undet(OptUndetArgs {
                    ctx,
                    snap_id,
                    canon,
                    cache_key,
                    ch,
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    limit_info: None,
                    detail: format!(
                        "{}: Pareto candidate failed internal check or concrete v0 reevaluation",
                        ch.qname
                    ),
                    missing_slots: BTreeSet::new(),
                    guarded_operations: Vec::new(),
                    acts: Vec::new(),
                    inputs_doc,
                });
            }
            finalize_compute_outcome(
                ctx,
                cache_key,
                ComputeOutcomeArgs {
                    command: "solve",
                    canonical_args: canon,
                    verdict: Verdict::Established,
                    interrupt_kind: None,
                    summary: format!(
                        "{}: computed {} Pareto-optimal repair scope(s) × observation plan(s)",
                        ch.qname,
                        candidates.len()
                    ),
                    findings,
                    candidates,
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    backends_used: vec![BackendKind::RepairObs],
                    applicability_satisfied: true,
                    bounded: false,
                    vacuously_true_empty_fiber: false,
                    reevaluation_verified: true,
                    caveat:
                        "exact scope × observation cost Pareto frontier (conservation/SNF/overwrite)"
                            .to_owned(),
                    applicability_checks: checks,
                    certificates: certs,
                    reevaluation_doc: reeval_doc,
                    inputs_doc,
                },
            )
        }
        ShVerdict::Refuted => finalize_compute_outcome(
            ctx,
            cache_key,
            ComputeOutcomeArgs {
                command: "solve",
                canonical_args: canon,
                verdict: Verdict::Refuted,
                interrupt_kind: None,
                summary: format!(
                    "{}: provided observations are insufficient for concrete repair optimization",
                    ch.qname
                ),
                findings,
                candidates,
                missing_slots: Vec::new(),
                next_actions: vec![NextAction::AskHuman {
                    gate: HumanGate::ReviewConstraintsOrScope,
                    options: vec!["add_observe_cost".to_owned(), "widen_allow".to_owned()],
                    reason: "add integer/linear observation queries or widen allowed repair scope"
                        .to_owned(),
                }],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                backends_used: vec![BackendKind::RepairObs],
                applicability_satisfied: true,
                bounded: false,
                vacuously_true_empty_fiber: false,
                reevaluation_verified: reeval_verified,
                caveat: "verified observation-sufficiency refutation pair extracted".to_owned(),
                applicability_checks: checks,
                certificates: certs,
                reevaluation_doc: reeval_doc,
                inputs_doc,
            },
        ),
        ShVerdict::Undetermined(reason) => {
            let limit_info = silence_reason_limit_info(reason);
            let (code, detail, acts) = map_silence_reason(reason);
            let missing_slots =
                raw_slots_to_keys(Some(snap_id), silence_reason_unobserved_slots(reason));
            let guarded_operations = silence_reason_guarded_operations(reason).to_vec();
            finalize_opt_undet(OptUndetArgs {
                ctx,
                snap_id,
                canon,
                cache_key,
                ch,
                code,
                limit_info,
                detail,
                missing_slots,
                guarded_operations,
                acts,
                inputs_doc,
            })
        }
    }
}

struct OptUndetArgs<'a> {
    ctx: &'a CompileCtx<'a>,
    snap_id: &'a str,
    canon: &'a str,
    cache_key: Option<&'a CommandCacheKey>,
    ch: &'a IrChange,
    code: UndeterminedCode,
    limit_info: Option<ResourceLimitInfo>,
    detail: String,
    missing_slots: BTreeSet<archsig_eval::SlotKey>,
    guarded_operations: Vec<String>,
    acts: Vec<NextAction>,
    inputs_doc: WireJson,
}

fn undet_actions_for_opt(
    code: UndeterminedCode,
    detail: &str,
    limit_info: Option<&ResourceLimitInfo>,
) -> Vec<NextAction> {
    if code == UndeterminedCode::UnobservedDependency {
        return vec![NextAction::RunCommand {
            command: "archsig plan-obs --from <handle>".to_owned(),
            reason: "unobserved slots block optimization".to_owned(),
        }];
    }
    actions_for_undetermined(code, limit_info, detail)
}

fn finalize_opt_undet(args: OptUndetArgs<'_>) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let OptUndetArgs {
        ctx,
        snap_id,
        canon,
        cache_key,
        ch,
        code,
        limit_info,
        detail,
        missing_slots,
        guarded_operations,
        acts,
        inputs_doc,
    } = args;
    let mslots = slot_keys_to_missing_slots(ctx.ir, snap_id, &missing_slots);
    let finding = if code == UndeterminedCode::ResourceLimitExceeded
        && let Some(info) = &limit_info
    {
        make_resource_limit_finding("f_opt_undet", detail.clone(), detail.clone(), info)
    } else if code == UndeterminedCode::GuardedOperationRequiresModelCheck {
        make_guarded_undetermined_finding(
            "f_opt_undet",
            detail.clone(),
            detail.clone(),
            guarded_operations,
            Some(snap_id),
        )
    } else {
        let mut extras = vec![("change", WireJson::Str(ch.qname.clone()))];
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
            id: "f_opt_undet".to_owned(),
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
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: vec![BackendKind::RepairObs],
            applicability_satisfied: false,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: false,
            caveat: "repair optimization applicability condition failed".to_owned(),
            applicability_checks: Vec::new(),
            certificates: BTreeMap::new(),
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
            inputs_doc,
        },
    )
}

fn try_run_finite_optimize(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    ch: &IrChange,
    canon: &str,
    cache_key: Option<&CommandCacheKey>,
    req: &SolveRequest,
) -> IrResult<Option<(ResponseEnvelope, EvidenceDoc)>> {
    use crate::solve::finite_repair::{
        FiniteRepairOptions, FiniteRepairSolution, FiniteRepairStatus, format_repair_assignments,
        format_repair_scope, solve_finite_repair_with_options,
    };
    use archsig_lang::check::schema::ResolvedType;

    let crate::solve::SolveMode::Optimize {
        axes,
        max_candidates,
    } = &req.mode
    else {
        return Ok(None);
    };
    let max_candidates = *max_candidates;
    let inputs_doc = WireJson::obj([
        ("change", WireJson::Str(ch.qname.clone())),
        ("snapshot", WireJson::Str(snap_id.to_owned())),
        (
            "optimize",
            WireJson::Arr(axes.iter().cloned().map(WireJson::Str).collect()),
        ),
    ]);

    // 有限離散（Data enum / Bool）の allow を含み、かつ無限スカラーパラメータを持たない場合のみ対象とする
    let has_infinite_param = ch
        .params
        .iter()
        .any(|(_, ty)| matches!(ty, ResolvedType::Z | ResolvedType::Q | ResolvedType::Text));
    if has_infinite_param {
        return Ok(None);
    }
    let has_discrete_allow = ch.allows.iter().any(|a| {
        let (tq, fname) = &a.type_field;
        let entity_field = ctx
            .ir
            .object_model
            .entities
            .get(tq)
            .and_then(|e| e.fields.iter().find(|f| f.name == *fname));
        let arrow_field = ctx
            .ir
            .object_model
            .arrows
            .get(tq)
            .and_then(|ar| ar.fields.iter().find(|f| f.name == *fname));
        entity_field
            .or(arrow_field)
            .is_some_and(|f| matches!(f.ty, ResolvedType::Data(_) | ResolvedType::Bool))
    });
    if !has_discrete_allow {
        return Ok(None);
    }

    // 未観測の allow 対象スロットは変更有無・真の最小費用を確定できないため fail-closed（UnobservedDependency）
    if let Some(snap) = ctx.ir.object_model.snapshots.get(snap_id) {
        let allow_type_fields: BTreeSet<&(String, String)> =
            ch.allows.iter().map(|a| &a.type_field).collect();
        let mut missing_allow_slots: BTreeSet<archsig_eval::SlotKey> = BTreeSet::new();
        for (sid, subj) in &snap.subjects {
            for (fname, fstate) in &subj.fields {
                if fstate.is_missing()
                    && allow_type_fields.contains(&(subj.type_qname.clone(), fname.clone()))
                {
                    missing_allow_slots.insert(archsig_eval::SlotKey::new(snap_id, sid, fname));
                }
            }
        }
        if !missing_allow_slots.is_empty() {
            let detail = format!(
                "finite optimization for `{}` requires baseline observation on all editable allow slots",
                ch.qname
            );
            let acts = undet_actions_for_opt(UndeterminedCode::UnobservedDependency, &detail, None);
            return Ok(Some(finalize_opt_undet(OptUndetArgs {
                ctx,
                snap_id,
                canon,
                cache_key,
                ch,
                code: UndeterminedCode::UnobservedDependency,
                limit_info: None,
                detail,
                missing_slots: missing_allow_slots,
                guarded_operations: Vec::new(),
                acts,
                inputs_doc,
            })?));
        }
    }

    let outcome = match solve_finite_repair_with_options(
        ctx.ir,
        &ch.qname,
        Some(snap_id),
        &req.targets,
        &req.bindings,
        FiniteRepairOptions {
            max_candidates: None,
            base_overlay: None,
            law_module: req.law_module.as_deref(),
            require_complete: false,
        },
        Some(ctx.control),
    ) {
        Ok(o) => o,
        Err(EvalError::Interrupted { signal, detail }) => {
            return Ok(Some(finalize_interrupted(
                ctx,
                "solve",
                canon,
                signal,
                detail,
                vec![BackendKind::FiniteRepair],
                inputs_doc.clone(),
            )?));
        }
        Err(e) => return Err(eval_err_to_ir(e)),
    };

    match outcome.status {
        FiniteRepairStatus::Established {
            solutions,
            minimal_scopes,
            ..
        } => {
            let has_scope = axes.iter().any(|a| a == "scope");
            let has_cost = axes.iter().any(|a| a == "cost");
            let mut selected: Vec<&FiniteRepairSolution> = if has_scope && has_cost {
                solutions
                    .iter()
                    .filter(|s| {
                        !solutions.iter().any(|o| {
                            let scope_le = o.changed_scope.is_subset(&s.changed_scope);
                            let cost_le = o.total_cost <= s.total_cost;
                            let strict = (o.changed_scope.len() < s.changed_scope.len())
                                || (o.total_cost < s.total_cost);
                            scope_le && cost_le && strict
                        })
                    })
                    .collect()
            } else if has_scope {
                solutions
                    .iter()
                    .filter(|s| minimal_scopes.contains(&s.changed_scope))
                    .collect()
            } else {
                let min_cost = solutions.iter().map(|s| &s.total_cost).min();
                solutions
                    .iter()
                    .filter(|s| min_cost.is_some_and(|mc| &s.total_cost == mc))
                    .collect()
            };
            selected.sort_by(|a, b| {
                a.total_cost
                    .cmp(&b.total_cost)
                    .then_with(|| a.changed_scope.len().cmp(&b.changed_scope.len()))
                    .then_with(|| a.changed_scope.cmp(&b.changed_scope))
                    .then_with(|| a.assignments.cmp(&b.assignments))
            });
            if let Some(lim) = max_candidates {
                selected.truncate(lim);
            }

            let candidates: Vec<CandidateEntry> = selected
                .iter()
                .enumerate()
                .map(|(idx, sol)| {
                    let assigns: Vec<WireJson> = sol
                        .assignments
                        .iter()
                        .map(|((s, f), v)| {
                            WireJson::obj([
                                ("subject", WireJson::Str(s.clone())),
                                ("field", WireJson::Str(f.clone())),
                                ("value", archsig_ir::encode_ir_value(v)),
                            ])
                        })
                        .collect();
                    let scope_vec: Vec<WireJson> = sol
                        .changed_scope
                        .iter()
                        .map(|(s, f)| WireJson::Str(format!("{s}.{f}")))
                        .collect();
                    let cost_str = sol.total_cost.to_display_string();
                    CandidateEntry {
                        index: idx,
                        kind: "repair_solution".to_owned(),
                        label: format!(
                            "{} (scope={}, cost={cost_str})",
                            format_repair_assignments(&sol.assignments),
                            format_repair_scope(&sol.changed_scope)
                        ),
                        cost: Some(cost_str.clone()),
                        payload: WireJson::obj([
                            ("snapshot", WireJson::Str(sol.snapshot_id.clone())),
                            ("assignments", WireJson::Arr(assigns)),
                            ("changed_scope", WireJson::Arr(scope_vec)),
                            ("scope_cost", WireJson::Str(cost_str.clone())),
                            ("total_cost", WireJson::Str(cost_str)),
                            (
                                "reevaluation_verified",
                                WireJson::Bool(sol.reevaluation_verified),
                            ),
                        ]),
                    }
                })
                .collect();

            let mut certs = BTreeMap::new();
            certs.insert(
                "finite_optimize".to_owned(),
                WireJson::obj([
                    (
                        "axes",
                        WireJson::Arr(axes.iter().cloned().map(WireJson::Str).collect()),
                    ),
                    ("total_solutions", WireJson::Nat(solutions.len() as u64)),
                    ("optimal_count", WireJson::Nat(candidates.len() as u64)),
                    (
                        "minimal_scopes",
                        WireJson::Arr(
                            minimal_scopes
                                .iter()
                                .map(|sc| {
                                    WireJson::Arr(
                                        sc.iter()
                                            .map(|(s, f)| WireJson::Str(format!("{s}.{f}")))
                                            .collect(),
                                    )
                                })
                                .collect(),
                        ),
                    ),
                ]),
            );
            let mut next_actions = Vec::new();
            if !candidates.is_empty() {
                next_actions.push(NextAction::RunCommand {
                    command: "archsig verify --on <handle>#0".to_owned(),
                    reason: "independently re-verify the optimal finite repair candidate"
                        .to_owned(),
                });
            }
            let summary = format!(
                "solve --optimize {} on `{}`: {} optimal finite repair candidate(s) (of {} valid solution(s))",
                axes.join(","),
                ch.qname,
                candidates.len(),
                solutions.len()
            );
            let all_verified = selected.iter().all(|s| s.reevaluation_verified);
            Ok(Some(finalize_compute_outcome(
                ctx,
                cache_key,
                ComputeOutcomeArgs {
                    command: "solve",
                    canonical_args: canon,
                    verdict: Verdict::Established,
                    interrupt_kind: None,
                    summary,
                    findings: Vec::new(),
                    candidates,
                    missing_slots: Vec::new(),
                    next_actions,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    backends_used: vec![BackendKind::FiniteRepair],
                    applicability_satisfied: true,
                    bounded: false,
                    vacuously_true_empty_fiber: false,
                    reevaluation_verified: all_verified,
                    caveat: "exact finite enumeration optimization over discrete allow choices"
                        .to_owned(),
                    applicability_checks: Vec::new(),
                    certificates: certs,
                    reevaluation_doc: WireJson::obj([
                        ("checked", WireJson::Bool(all_verified)),
                        ("checked_candidates", WireJson::Nat(selected.len() as u64)),
                    ]),
                    inputs_doc: inputs_doc.clone(),
                },
            )?))
        }
        FiniteRepairStatus::Refuted { detail } => {
            let finding = Finding {
                id: "f_opt_finite_refuted".to_owned(),
                kind: FindingKind::Obstruction,
                severity: Severity::Blocking,
                code: FindingCode::Domain(archsig_ir::DomainFindingCode::FiniteRepairUnsatisfiable),
                title: detail.clone(),
                detail: WireJson::obj([
                    ("change", WireJson::Str(ch.qname.clone())),
                    ("reason", WireJson::Str(detail.clone())),
                ]),
                locations: Vec::new(),
            };
            Ok(Some(finalize_compute_outcome(
                ctx,
                cache_key,
                ComputeOutcomeArgs {
                    command: "solve",
                    canonical_args: canon,
                    verdict: Verdict::Refuted,
                    interrupt_kind: None,
                    summary: detail,
                    findings: vec![finding],
                    candidates: Vec::new(),
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    backends_used: vec![BackendKind::FiniteRepair],
                    applicability_satisfied: true,
                    bounded: false,
                    vacuously_true_empty_fiber: false,
                    reevaluation_verified: true,
                    caveat: "exhausted all finite discrete repair candidates".to_owned(),
                    applicability_checks: Vec::new(),
                    certificates: BTreeMap::new(),
                    reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
                    inputs_doc: inputs_doc.clone(),
                },
            )?))
        }
        FiniteRepairStatus::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
        } => {
            let acts = undet_actions_for_opt(code, &detail, limit_info.as_ref());
            Ok(Some(finalize_opt_undet(OptUndetArgs {
                ctx,
                snap_id,
                canon,
                cache_key,
                ch,
                code,
                limit_info,
                detail,
                missing_slots,
                guarded_operations: Vec::new(),
                acts,
                inputs_doc: inputs_doc.clone(),
            })?))
        }
    }
}
