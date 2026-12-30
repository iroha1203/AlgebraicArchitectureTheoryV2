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

    if !prob.inequalities_le_zero.is_empty() && prob.invertibles.is_empty() {
        if matches!(prob.domain, archsig_shigure::ir::term::CoeffDomain::Q) {
            return run_solve_optimize_rational_halfspace(
                ctx,
                RationalHalfspaceArgs {
                    snap_id,
                    canon,
                    cache_key,
                    req,
                    ch,
                    prob: &prob,
                    axes,
                    inputs_doc,
                },
            );
        }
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
            detail: "`--optimize` requires closed affine equalities (or Q linear inequalities) without `invertible`"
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
    let mut eval_scope_edges: Vec<(String, Vec<String>)> = Vec::new();
    let mut has_pareto_scopes = false;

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
            for ev in &pareto.scope_evaluations {
                if ev.min_observation_cost.is_none() {
                    continue;
                }
                let s_edges = model
                    .pareto
                    .scopes
                    .iter()
                    .find(|s| s.id == ev.scope_id)
                    .map(|s| s.edges.clone())
                    .unwrap_or_default();
                eval_scope_edges.push((ev.scope_id.clone(), s_edges));
            }
            has_pareto_scopes = !eval_scope_edges.is_empty();
        }
    }

    let (concrete_ok, solvable_scopes, reeval_doc) =
        match verify_pareto_front_at_v0(ctx, &prob, &model, &eval_scope_edges) {
            ParetoVerifyOutcome::Done {
                all_ok,
                solvable_scopes,
                doc,
            } => (all_ok, solvable_scopes, doc),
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

    let edge_to_slot: BTreeMap<String, String> = model
        .pareto
        .edges
        .iter()
        .zip(prob.allow_slots.iter())
        .map(|(e, s)| (e.id.clone(), format!("{}.{}", s.subject_id, s.field_name)))
        .collect();
    if let Some(ro) = &sh_out.repair_obs()
        && let Some(pareto) = &ro.overwrite_pareto
    {
        candidates = build_v0_solvable_pareto_candidates(
            &pareto.scope_evaluations,
            &model.pareto.scopes,
            &solvable_scopes,
            axes,
            &edge_to_slot,
        );
        let mut scopes_map = Vec::new();
        for sc in &model.pareto.scopes {
            if solvable_scopes.contains(&sc.id) {
                let slots: Vec<WireJson> = sc
                    .edges
                    .iter()
                    .filter_map(|eid| edge_to_slot.get(eid).cloned())
                    .map(WireJson::Str)
                    .collect();
                scopes_map.push((sc.id.as_str(), WireJson::Arr(slots)));
            }
        }
        certs.insert(
            "pareto_scopes".to_owned(),
            WireJson::obj([
                ("snapshot", WireJson::Str(snap_id.to_owned())),
                ("change", WireJson::Str(ch.qname.clone())),
                (
                    "targets",
                    WireJson::Arr(req.targets.iter().cloned().map(WireJson::Str).collect()),
                ),
                ("scopes", WireJson::obj(scopes_map)),
            ]),
        );
    }

    let v0_all_unsolvable = has_pareto_scopes && solvable_scopes.is_empty();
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
            if v0_all_unsolvable {
                let msg = format!(
                    "{}: no allowed repair scope is solvable at snapshot `{}`",
                    ch.qname, snap_id
                );
                findings.push(Finding {
                    id: "f_opt_v0_refuted".to_owned(),
                    kind: FindingKind::Obstruction,
                    severity: Severity::Blocking,
                    code: FindingCode::Domain(
                        archsig_ir::DomainFindingCode::FiniteRepairUnsatisfiable,
                    ),
                    title: msg.clone(),
                    detail: WireJson::obj([
                        ("change", WireJson::Str(ch.qname.clone())),
                        ("snapshot", WireJson::Str(snap_id.to_owned())),
                        ("detail", WireJson::Str(msg.clone())),
                    ]),
                    locations: Vec::new(),
                });
                return finalize_compute_outcome(
                    ctx,
                    cache_key,
                    ComputeOutcomeArgs {
                        command: "solve",
                        canonical_args: canon,
                        verdict: Verdict::Refuted,
                        interrupt_kind: None,
                        summary: msg,
                        findings,
                        candidates: Vec::new(),
                        missing_slots: Vec::new(),
                        next_actions: vec![NextAction::AskHuman {
                            gate: HumanGate::ReviewConstraintsOrScope,
                            options: vec!["widen_allow".to_owned(), "relax_goal".to_owned()],
                            reason: "all allowed repair scopes are unsatisfiable at the current snapshot"
                                .to_owned(),
                        }],
                        scope_kind: ProofScopeKind::ExactAlgebraicModel,
                        backends_used: vec![BackendKind::RepairObs],
                        applicability_satisfied: true,
                        bounded: false,
                        vacuously_true_empty_fiber: false,
                        reevaluation_verified: true,
                        caveat: "verified all allowed repair scopes unsatisfiable at current snapshot"
                            .to_owned(),
                        applicability_checks: checks,
                        certificates: certs,
                        reevaluation_doc: reeval_doc,
                        inputs_doc,
                    },
                );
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
    let has_multi_allow_on_same_field = {
        let mut counts: BTreeMap<&(String, String), usize> = BTreeMap::new();
        for a in &ch.allows {
            *counts.entry(&a.type_field).or_insert(0) += 1;
        }
        counts.values().any(|&c| c > 1)
    };
    let has_discrete_allow = has_multi_allow_on_same_field
        || ch.allows.iter().any(|a| {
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
            entity_field.or(arrow_field).is_some_and(|f| {
                matches!(
                    f.ty,
                    ResolvedType::Data(_) | ResolvedType::Bool | ResolvedType::Set(_)
                )
            })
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
                    ("detail", WireJson::Str(detail.clone())),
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

fn parse_rat_str(s: &str) -> Option<archsig_shigure::algebra::scalar::Rat> {
    use archsig_shigure::algebra::scalar::Rat;
    use num_bigint::BigInt;
    if let Some((num_s, den_s)) = s.split_once('/') {
        let num = BigInt::parse_bytes(num_s.trim().as_bytes(), 10)?;
        let den = BigInt::parse_bytes(den_s.trim().as_bytes(), 10)?;
        Rat::new(num, den)
    } else {
        let num = BigInt::parse_bytes(s.trim().as_bytes(), 10)?;
        Some(Rat::from_int(num))
    }
}

fn is_supported_pareto_2d(
    pts: &[(
        archsig_shigure::algebra::scalar::Rat,
        archsig_shigure::algebra::scalar::Rat,
    )],
    pos: usize,
) -> bool {
    use archsig_shigure::algebra::RingCoeff;
    if pts.len() <= 2 || pos == 0 || pos + 1 == pts.len() {
        return true;
    }
    let (ref xk, ref yk) = pts[pos];
    let mut best_left_slope: Option<archsig_shigure::algebra::scalar::Rat> = None;
    for (xi, yi) in &pts[..pos] {
        let dx = xk.sub_ref(xi);
        let dy = yi.sub_ref(yk);
        if let Some(inv_dx) = dx.inv() {
            let slope = dy.mul_ref(&inv_dx);
            best_left_slope = Some(match best_left_slope {
                Some(cur) if cur <= slope => cur,
                _ => slope,
            });
        }
    }
    let mut best_right_slope: Option<archsig_shigure::algebra::scalar::Rat> = None;
    for (xj, yj) in &pts[pos + 1..] {
        let dx = xj.sub_ref(xk);
        let dy = yk.sub_ref(yj);
        if let Some(inv_dx) = dx.inv() {
            let slope = dy.mul_ref(&inv_dx);
            best_right_slope = Some(match best_right_slope {
                Some(cur) if cur >= slope => cur,
                _ => slope,
            });
        }
    }
    match (best_left_slope, best_right_slope) {
        (Some(ls), Some(rs)) => ls >= rs,
        _ => true,
    }
}

fn build_v0_solvable_pareto_candidates(
    scope_evals: &[archsig_shigure::ir::result::repair_obs::ScopeEvaluationEntry],
    model_scopes: &[archsig_shigure::ir::repair_obs::OverwriteScopeSpec],
    solvable_scopes: &BTreeSet<String>,
    axes: &[String],
    edge_to_slot: &BTreeMap<String, String>,
) -> Vec<CandidateEntry> {
    use archsig_shigure::algebra::scalar::Rat;

    let prefer_scope_count = axes.len() == 1 && axes[0] == "scope";
    let scope_by_id: BTreeMap<&str, &archsig_shigure::ir::repair_obs::OverwriteScopeSpec> =
        model_scopes.iter().map(|s| (s.id.as_str(), s)).collect();

    struct ParetoRow<'a> {
        ev: &'a archsig_shigure::ir::result::repair_obs::ScopeEvaluationEntry,
        primary: Rat,
        obs: Rat,
        scope_cost: Rat,
        scope_size: usize,
        slots: Vec<String>,
    }

    let mut entries: Vec<ParetoRow<'_>> = Vec::new();
    for ev in scope_evals {
        if !solvable_scopes.contains(&ev.scope_id) {
            continue;
        }
        let Some(obs_str) = ev.min_observation_cost.as_deref() else {
            continue;
        };
        let Some(sc) = scope_by_id.get(ev.scope_id.as_str()).copied() else {
            continue;
        };
        let Some(m_s) = parse_rat_str(obs_str) else {
            continue;
        };
        let scope_size = sc.edges.len();
        let primary = if prefer_scope_count {
            Rat::from_int(num_bigint::BigInt::from(scope_size as u64))
        } else {
            sc.cost.clone()
        };
        let slots: Vec<String> = sc
            .edges
            .iter()
            .filter_map(|eid| edge_to_slot.get(eid).cloned())
            .collect();
        entries.push(ParetoRow {
            ev,
            primary,
            obs: m_s,
            scope_cost: sc.cost.clone(),
            scope_size,
            slots,
        });
    }

    let mut nondominated: Vec<&ParetoRow<'_>> = Vec::new();
    for row in &entries {
        let dominated = entries.iter().any(|other| {
            other.primary <= row.primary
                && other.obs <= row.obs
                && (other.primary < row.primary || other.obs < row.obs)
        });
        if !dominated {
            nondominated.push(row);
        }
    }
    nondominated.sort_by(|a, b| {
        a.primary
            .cmp(&b.primary)
            .then_with(|| a.obs.cmp(&b.obs))
            .then_with(|| {
                if prefer_scope_count {
                    a.scope_cost.cmp(&b.scope_cost)
                } else {
                    a.scope_size.cmp(&b.scope_size)
                }
            })
            .then_with(|| a.ev.scope_id.cmp(&b.ev.scope_id))
    });

    let mut distinct_pts: Vec<(Rat, Rat)> = Vec::new();
    for row in &nondominated {
        if distinct_pts.last() != Some(&(row.primary.clone(), row.obs.clone())) {
            distinct_pts.push((row.primary.clone(), row.obs.clone()));
        }
    }

    nondominated
        .into_iter()
        .enumerate()
        .map(|(idx, row)| {
            let pos = distinct_pts
                .iter()
                .position(|p| p.0 == row.primary && p.1 == row.obs)
                .unwrap_or(0);
            let supported = is_supported_pareto_2d(&distinct_pts, pos);
            let w_str = row.scope_cost.to_string();
            let m_str = row.obs.to_string();
            let query_set: Vec<WireJson> = row
                .ev
                .optimal_query_sets
                .first()
                .cloned()
                .unwrap_or_default()
                .into_iter()
                .map(WireJson::Str)
                .collect();
            let slots_wire: Vec<WireJson> = row.slots.iter().cloned().map(WireJson::Str).collect();
            CandidateEntry {
                index: idx,
                kind: "pareto_point".to_owned(),
                label: format!(
                    "{} (scope_size={}, scope_cost={}, obs_cost={})",
                    row.ev.scope_id, row.scope_size, w_str, m_str
                ),
                cost: Some(format!("{w_str}+{m_str}")),
                payload: WireJson::obj([
                    ("scope_id", WireJson::Str(row.ev.scope_id.clone())),
                    ("scope_size", WireJson::Nat(row.scope_size as u64)),
                    ("scope_slots", WireJson::Arr(slots_wire)),
                    ("scope_cost", WireJson::Str(w_str)),
                    ("min_observation_cost", WireJson::Str(m_str)),
                    ("supported_by_positive_weights", WireJson::Bool(supported)),
                    ("optimal_query_set", WireJson::Arr(query_set)),
                ]),
            }
        })
        .collect()
}

struct RationalHalfspaceArgs<'a> {
    snap_id: &'a str,
    canon: &'a str,
    cache_key: Option<&'a CommandCacheKey>,
    req: &'a SolveRequest,
    ch: &'a IrChange,
    prob: &'a crate::solve::lower::LoweredSolveProblem,
    axes: &'a [String],
    inputs_doc: WireJson,
}

fn run_solve_optimize_rational_halfspace(
    ctx: &CompileCtx<'_>,
    args: RationalHalfspaceArgs<'_>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let RationalHalfspaceArgs {
        snap_id,
        canon,
        cache_key,
        req,
        ch,
        prob,
        axes,
        inputs_doc,
    } = args;
    use archsig_shigure::algebra::scalar::Rat;

    let k = prob.allow_slots.len();
    let max_scopes = ctx.ir.limits.max_enum_points.min(4096);
    if k > 20 || (1usize << k) > max_scopes {
        let info = archsig_ir::ResourceLimitInfo::new(
            "max_enum_points",
            max_scopes as u64,
            1u64.checked_shl(k as u32).unwrap_or(u64::MAX),
        );
        let acts = undet_actions_for_opt(
            UndeterminedCode::ResourceLimitExceeded,
            "scope subset count exceeds budget for Q inequality optimization",
            Some(&info),
        );
        return finalize_opt_undet(OptUndetArgs {
            ctx,
            snap_id,
            canon,
            cache_key,
            ch,
            code: UndeterminedCode::ResourceLimitExceeded,
            limit_info: Some(info),
            detail: format!(
                "Q inequality `--optimize` requires enumerating 2^{k} scopes (limit {max_scopes})"
            ),
            missing_slots: BTreeSet::new(),
            guarded_operations: Vec::new(),
            acts,
            inputs_doc,
        });
    }

    let prefer_scope_count = axes.len() == 1 && axes[0] == "scope";
    let slot_names: Vec<String> = prob
        .allow_slots
        .iter()
        .map(|s| format!("{}.{}", s.subject_id, s.field_name))
        .collect();
    let slot_costs: Vec<Rat> = prob
        .allow_slots
        .iter()
        .map(|s| {
            Rat::new(s.cost.num().clone(), s.cost.den().clone())
                .unwrap_or_else(|| Rat::from_int(num_bigint::BigInt::from(1u64)))
        })
        .collect();

    let mut sub_ctx = *ctx;
    sub_ctx.state_dir = None;
    sub_ctx.no_cache = true;

    struct SolvableScope {
        scope_id: String,
        scope_size: usize,
        scope_cost: Rat,
        slots: Vec<String>,
    }

    let mut solvable: Vec<SolvableScope> = Vec::new();
    let total_masks = 1usize << k;
    for mask in 0..total_masks {
        if let Err(sig) = ctx
            .control
            .checkpoint(archsig_common::control::Checkpoint::Work)
        {
            return finalize_interrupted(
                ctx,
                "solve",
                canon,
                sig,
                "interrupted during Q inequality `--optimize` scope search".to_owned(),
                vec![BackendKind::RationalHalfspace],
                inputs_doc,
            );
        }
        let mut allowed_slots = Vec::new();
        let mut freeze_slots = req.freeze_slots.clone();
        let mut total_cost = Rat::zero();
        for j in 0..k {
            if (mask & (1usize << j)) != 0 {
                allowed_slots.push(slot_names[j].clone());
                total_cost = total_cost + slot_costs[j].clone();
            } else {
                freeze_slots.push(slot_names[j].clone());
            }
        }
        let mut sub_req = req.clone();
        sub_req.mode = crate::solve::SolveMode::default();
        sub_req.from_handle = None;
        sub_req.allow_scope = None;
        sub_req.freeze_slots = freeze_slots;
        let (env, _ev) = crate::solve::compile_and_run_solve_no_reuse(&sub_ctx, &sub_req, 1)?;
        match env.verdict {
            Verdict::Established => {
                let scope_id = if allowed_slots.is_empty() {
                    "scope_empty".to_owned()
                } else {
                    format!("scope_{}", allowed_slots.join("__"))
                };
                solvable.push(SolvableScope {
                    scope_id,
                    scope_size: allowed_slots.len(),
                    scope_cost: total_cost,
                    slots: allowed_slots,
                });
            }
            Verdict::Refuted => {}
            Verdict::Undetermined => {
                let undet_code = env
                    .findings
                    .iter()
                    .find_map(|f| match f.code {
                        FindingCode::Undetermined(c) => Some(c),
                        _ => None,
                    })
                    .unwrap_or(UndeterminedCode::ApplicabilityConditionNotMet);
                let missing_slots: BTreeSet<archsig_eval::SlotKey> = env
                    .missing_slots
                    .into_iter()
                    .map(|ms| archsig_eval::SlotKey::new(ms.snapshot, ms.subject, ms.field))
                    .collect();
                let acts = undet_actions_for_opt(undet_code, &env.summary, None);
                return finalize_opt_undet(OptUndetArgs {
                    ctx,
                    snap_id,
                    canon,
                    cache_key,
                    ch,
                    code: undet_code,
                    limit_info: None,
                    detail: env.summary,
                    missing_slots,
                    guarded_operations: Vec::new(),
                    acts,
                    inputs_doc,
                });
            }
            Verdict::Interrupted => {
                let sig = match env.interrupt_kind {
                    Some(archsig_ir::InterruptKind::Sigint) => archsig_common::control::Signal::Int,
                    Some(archsig_ir::InterruptKind::Sigterm) => {
                        archsig_common::control::Signal::Term
                    }
                    _ => archsig_common::control::Signal::Timeout,
                };
                return finalize_interrupted(
                    ctx,
                    "solve",
                    canon,
                    sig,
                    env.summary,
                    vec![BackendKind::RationalHalfspace],
                    inputs_doc,
                );
            }
            _ => {
                return Err(archsig_ir::IrError::invalid(
                    "optimize_subsolve_error",
                    format!(
                        "unexpected sub-solve verdict `{}` in Q halfspace `--optimize`: {}",
                        env.verdict.as_str(),
                        env.summary
                    ),
                ));
            }
        }
    }

    if solvable.is_empty() {
        return crate::shigure_bridge::finalize_compute_outcome(
            ctx,
            cache_key,
            ComputeOutcomeArgs {
                command: "solve",
                canonical_args: canon,
                verdict: Verdict::Refuted,
                interrupt_kind: None,
                summary: format!(
                    "solve --optimize `{}`: no satisfiable scope under Q linear inequalities",
                    ch.qname
                ),
                findings: vec![Finding {
                    id: "f_opt_halfspace_refuted".to_owned(),
                    kind: FindingKind::Obstruction,
                    severity: Severity::Blocking,
                    code: FindingCode::Domain(
                        archsig_ir::DomainFindingCode::FiniteRepairUnsatisfiable,
                    ),
                    title: format!(
                        "change `{}` has no satisfiable repair scope under Q linear inequalities",
                        ch.qname
                    ),
                    detail: WireJson::obj([
                        ("change", WireJson::Str(ch.qname.clone())),
                        ("snapshot", WireJson::Str(snap_id.to_owned())),
                        (
                            "detail",
                            WireJson::Str(
                                "all repair scopes are unsatisfiable under Q linear inequalities"
                                    .to_owned(),
                            ),
                        ),
                    ]),
                    locations: Vec::new(),
                }],
                candidates: Vec::new(),
                missing_slots: Vec::new(),
                next_actions: vec![NextAction::AskHuman {
                    gate: HumanGate::ReviewConstraintsOrScope,
                    options: vec![
                        "expand_allow_scope".to_owned(),
                        "relax_invariants".to_owned(),
                    ],
                    reason: "no scope satisfies Q linear inequalities".to_owned(),
                }],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                backends_used: vec![BackendKind::RationalHalfspace],
                applicability_satisfied: true,
                bounded: false,
                vacuously_true_empty_fiber: false,
                reevaluation_verified: true,
                caveat: "exhaustive finite scope search over exact rational_halfspace".to_owned(),
                applicability_checks: Vec::new(),
                certificates: BTreeMap::new(),
                reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
                inputs_doc,
            },
        );
    }

    solvable.sort_by(|a, b| {
        if prefer_scope_count {
            a.scope_size
                .cmp(&b.scope_size)
                .then_with(|| a.scope_cost.cmp(&b.scope_cost))
                .then_with(|| a.scope_id.cmp(&b.scope_id))
        } else {
            a.scope_cost
                .cmp(&b.scope_cost)
                .then_with(|| a.scope_size.cmp(&b.scope_size))
                .then_with(|| a.scope_id.cmp(&b.scope_id))
        }
    });

    let has_scope = axes.iter().any(|a| a == "scope");
    let has_cost = axes.iter().any(|a| a == "cost");
    let best_size = solvable[0].scope_size;
    let best_cost = solvable[0].scope_cost.clone();
    let optimal: Vec<&SolvableScope> = if has_scope && has_cost {
        solvable
            .iter()
            .filter(|cand| {
                !solvable.iter().any(|other| {
                    other.scope_size <= cand.scope_size
                        && other.scope_cost <= cand.scope_cost
                        && (other.scope_size < cand.scope_size
                            || other.scope_cost < cand.scope_cost)
                })
            })
            .collect()
    } else {
        solvable
            .iter()
            .filter(|s| s.scope_size == best_size && s.scope_cost == best_cost)
            .collect()
    };

    let mut scopes_map = Vec::new();
    for s in &solvable {
        let slots_w: Vec<WireJson> = s.slots.iter().cloned().map(WireJson::Str).collect();
        scopes_map.push((s.scope_id.as_str(), WireJson::Arr(slots_w)));
    }
    let mut certs = BTreeMap::new();
    certs.insert(
        "pareto_scopes".to_owned(),
        WireJson::obj([
            ("snapshot", WireJson::Str(snap_id.to_owned())),
            ("change", WireJson::Str(ch.qname.clone())),
            (
                "targets",
                WireJson::Arr(req.targets.iter().cloned().map(WireJson::Str).collect()),
            ),
            ("scopes", WireJson::obj(scopes_map)),
        ]),
    );

    let candidates: Vec<CandidateEntry> = optimal
        .iter()
        .enumerate()
        .map(|(idx, s)| {
            let w_str = s.scope_cost.to_string();
            let slots_wire: Vec<WireJson> = s.slots.iter().cloned().map(WireJson::Str).collect();
            CandidateEntry {
                index: idx,
                kind: "pareto_point".to_owned(),
                label: format!(
                    "{} (scope_size={}, scope_cost={}, obs_cost=0)",
                    s.scope_id, s.scope_size, w_str
                ),
                cost: Some(format!("{w_str}+0")),
                payload: WireJson::obj([
                    ("scope_id", WireJson::Str(s.scope_id.clone())),
                    ("scope_size", WireJson::Nat(s.scope_size as u64)),
                    ("scope_slots", WireJson::Arr(slots_wire)),
                    ("scope_cost", WireJson::Str(w_str)),
                    ("min_observation_cost", WireJson::Str("0".to_owned())),
                    ("supported_by_positive_weights", WireJson::Bool(true)),
                    ("optimal_query_set", WireJson::Arr(Vec::new())),
                ]),
            }
        })
        .collect();

    let summary = format!(
        "solve --optimize `{}` (Q halfspace): {} optimal scope(s) (scope_size={}, scope_cost={})",
        ch.qname,
        candidates.len(),
        best_size,
        best_cost
    );

    crate::shigure_bridge::finalize_compute_outcome(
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
            next_actions: vec![NextAction::RunCommand {
                command: "archsig solve --from <handle>#0".to_owned(),
                reason: "synthesize a concrete repair patch restricted to the optimal scope"
                    .to_owned(),
            }],
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: vec![BackendKind::RationalHalfspace],
            applicability_satisfied: true,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: true,
            caveat: "exhaustive finite scope search over exact rational_halfspace".to_owned(),
            applicability_checks: Vec::new(),
            certificates: certs,
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
            inputs_doc,
        },
    )
}
