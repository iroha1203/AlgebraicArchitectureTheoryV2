//! Stage B-4 `triage --aliases`: 別名候補・使用文脈同値性解析（SHIGURE `occurrence` バックエンド、Finding 5 対応）。

use crate::inv_support::entity_matches_qname;
use crate::plan_obs::interp_lower::resolve_entity_type_name;
use crate::poly_lower::provenance_to_source_ref;
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, EvalErrorHandleArgs, UndeterminedOutcomeArgs, eval_err_to_ir,
    finalize_compute_outcome, finalize_interrupted, finalize_undetermined_outcome,
    handle_eval_err_or_undet, handle_eval_error, map_shigure_verdict, run_shigure_guarded,
    run_shigure_validated, shigure_checks_to_ir, slot_keys_to_missing_slots,
};
use crate::triage::TriageRequest;
use archsig_eval::expr::{EvalCtx, eval_expr};
use archsig_eval::value_ops::EvalTrace;
use archsig_eval::{EvalVal, SlotKey, format_ir_value};
use archsig_ir::model::{FieldState, IrExpose, IrSnapshot, IrValue};
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, Finding, FindingCode, FindingKind, HumanGate,
    IrExposeClause, IrResult, NextAction, ProofScopeKind, ResponseEnvelope, Severity,
    SourceLocation, TypedExpr, TypedExprKind, UndeterminedCode, Verdict, WireJson,
    provenance_to_location, resolve_named_decl,
};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::algebra::congruence::{OpOutputRecord, PredicateRecord};
use archsig_shigure::ir::occurrence::{
    CheckedOccurrenceTask, OccurrenceInitialReadoutSpec, OccurrenceOpSpec, OccurrenceReadingSpec,
    OccurrenceRelSpec, OccurrenceSortSpec, OccurrenceTaskSpec,
};
use archsig_shigure::ir::provenance::{MathClause, Provenance};
use archsig_shigure::solve_occurrence_task;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) fn run_triage_aliases(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    req: &TriageRequest,
    cache_key: &CommandCacheKey,
    canonical_args: &str,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let inputs_doc = WireJson::obj([
        ("snapshot", WireJson::Str(snap_id.to_owned())),
        ("aliases", WireJson::Bool(true)),
    ]);
    let Some(snap) = ctx.ir.object_model.snapshots.get(snap_id) else {
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "triage",
                canonical_args,
                code: archsig_ir::UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: format!("snapshot `{snap_id}` not found"),
                backends_used: vec![BackendKind::Occurrence],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: false,
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
            },
        );
    };

    let mut filter_fields: BTreeSet<(String, String)> = BTreeSet::new();
    let has_explicit_filter =
        !req.exposes.is_empty() || req.correspondence.is_some() || !req.targets.is_empty();
    let mut compound_expose_reads: Vec<(&IrExpose, usize, &TypedExpr, &str, &str)> = Vec::new();

    let mut seen_exposes: BTreeSet<String> = BTreeSet::new();
    for e in &req.exposes {
        let (_, exp) = resolve_named_decl(&ctx.ir.visibility_cover.exposes, e, "expose")?;
        if !seen_exposes.insert(exp.qname.clone()) {
            continue;
        }
        if exp.when_expr.is_some() {
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "triage",
                    canonical_args,
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    limit_info: None,
                    detail: format!(
                        "guarded expose `{}` is not supported in `triage --aliases`",
                        exp.qname
                    ),
                    backends_used: vec![BackendKind::Occurrence],
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    vacuously_true_empty_fiber: false,
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                },
            );
        }
        if exp.params.len() != 1 {
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "triage",
                    canonical_args,
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    limit_info: None,
                    detail: format!(
                        "`triage --aliases` expose `{}` must take 1 entity parameter",
                        exp.qname
                    ),
                    backends_used: vec![BackendKind::Occurrence],
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    vacuously_true_empty_fiber: false,
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                },
            );
        }
        let (param_name, param_ty) = &exp.params[0];
        let Some(param_tq) = resolve_entity_type_name(param_ty) else {
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "triage",
                    canonical_args,
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    limit_info: None,
                    detail: format!(
                        "`triage --aliases` expose `{}` parameter must be an entity/arrow type",
                        exp.qname
                    ),
                    backends_used: vec![BackendKind::Occurrence],
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    vacuously_true_empty_fiber: false,
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                },
            );
        };
        let mut compound_idx = 0usize;
        for cl in &exp.clauses {
            if let IrExposeClause::Reads(exprs) = cl {
                for expr in exprs {
                    if let TypedExprKind::FieldAccess { target, field, .. } = &expr.kind
                        && matches!(&target.kind, TypedExprKind::Var(v) if v == param_name)
                    {
                        filter_fields.insert((param_tq.to_owned(), field.clone()));
                    } else {
                        let e_idx = compound_idx;
                        compound_idx += 1;
                        compound_expose_reads.push((
                            exp,
                            e_idx,
                            expr,
                            param_name.as_str(),
                            param_tq,
                        ));
                    }
                }
            }
        }
    }
    if let Some(c) = req.correspondence.as_deref() {
        let (_, cor) = resolve_named_decl(
            &ctx.ir.correspondence_model.correspondences,
            c,
            "correspondence",
        )?;
        filter_fields.extend(cor.support_fields.iter().cloned());
        for vname in &cor.referenced_views {
            if let Ok((_, view)) = resolve_named_decl(&ctx.ir.visibility_cover.views, vname, "view")
            {
                filter_fields.extend(view.support_fields.iter().cloned());
            }
        }
    }
    for t in &req.targets {
        let (_, inv) = resolve_named_decl(&ctx.ir.constraint_system.invariants, t, "target")?;
        filter_fields.extend(inv.support_fields.iter().cloned());
    }

    let mut sort_map: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (subj_id, subj) in &snap.subjects {
        sort_map
            .entry(subj.type_qname.clone())
            .or_default()
            .push(subj_id.clone());
    }

    if sort_map.is_empty() {
        return finalize_compute_outcome(
            ctx,
            Some(cache_key),
            ComputeOutcomeArgs {
                command: "triage",
                canonical_args,
                verdict: Verdict::Established,
                interrupt_kind: None,
                summary: format!("triage --aliases ({snap_id}): no subjects to check"),
                findings: Vec::new(),
                candidates: Vec::new(),
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                backends_used: vec![BackendKind::Occurrence],
                applicability_satisfied: true,
                bounded: false,
                vacuously_true_empty_fiber: false,
                reevaluation_verified: true,
                caveat: "exact congruence/partition analysis over declared aliases".to_owned(),
                applicability_checks: Vec::new(),
                certificates: BTreeMap::new(),
                reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
                inputs_doc,
            },
        );
    }

    let mut sorts: Vec<OccurrenceSortSpec> = sort_map
        .iter()
        .map(|(name, elems)| OccurrenceSortSpec {
            name: name.clone(),
            elements: elems.clone(),
            is_fixed_value: false,
        })
        .collect();
    sorts.sort_by(|a, b| a.name.cmp(&b.name));

    let aliases = ctx
        .ir
        .candidate_family
        .aliases_by_snapshot
        .get(snap_id)
        .map(Vec::as_slice)
        .unwrap_or(&[]);

    let mut pre_conflicts: Vec<Finding> = Vec::new();
    let mut identity_requests: Vec<(String, String, String)> = Vec::new();
    for (idx, alias) in aliases.iter().enumerate() {
        let lhs_s = snap.subjects.get(&alias.lhs);
        let rhs_s = snap.subjects.get(&alias.rhs);
        match (lhs_s, rhs_s) {
            (Some(l), Some(r)) if l.type_qname == r.type_qname => {
                identity_requests.push((
                    l.type_qname.clone(),
                    alias.lhs.clone(),
                    alias.rhs.clone(),
                ));
            }
            (Some(l), Some(r)) => {
                let locs: Vec<SourceLocation> = provenance_to_location(&alias.provenance)
                    .into_iter()
                    .collect();
                pre_conflicts.push(Finding {
                    id: format!("triage.alias.sort_mismatch.{idx}"),
                    kind: FindingKind::Conflict,
                    severity: Severity::Blocking,
                    code: FindingCode::Domain(archsig_ir::DomainFindingCode::AliasSortMismatch),
                    title: format!(
                        "alias `{}` == `{}` crosses sorts `{}` and `{}`",
                        alias.lhs, alias.rhs, l.type_qname, r.type_qname
                    ),
                    detail: WireJson::obj([
                        ("lhs", WireJson::Str(alias.lhs.clone())),
                        ("rhs", WireJson::Str(alias.rhs.clone())),
                        ("lhs_sort", WireJson::Str(l.type_qname.clone())),
                        ("rhs_sort", WireJson::Str(r.type_qname.clone())),
                    ]),
                    locations: locs,
                });
            }
            _ => {
                let locs: Vec<SourceLocation> = provenance_to_location(&alias.provenance)
                    .into_iter()
                    .collect();
                pre_conflicts.push(Finding {
                    id: format!("triage.alias.unknown_subject.{idx}"),
                    kind: FindingKind::Conflict,
                    severity: Severity::Blocking,
                    code: FindingCode::Domain(archsig_ir::DomainFindingCode::AliasUnknownSubject),
                    title: format!(
                        "alias `{}` == `{}` references undeclared subject in `{snap_id}`",
                        alias.lhs, alias.rhs
                    ),
                    detail: WireJson::obj([
                        ("lhs", WireJson::Str(alias.lhs.clone())),
                        ("rhs", WireJson::Str(alias.rhs.clone())),
                    ]),
                    locations: locs,
                });
            }
        }
    }

    if !pre_conflicts.is_empty() {
        return finalize_compute_outcome(
            ctx,
            Some(cache_key),
            ComputeOutcomeArgs {
                command: "triage",
                canonical_args,
                verdict: Verdict::Refuted,
                interrupt_kind: None,
                summary: format!(
                    "triage --aliases ({snap_id}): {} structural alias conflict(s)",
                    pre_conflicts.len()
                ),
                findings: pre_conflicts,
                candidates: Vec::new(),
                missing_slots: Vec::new(),
                next_actions: vec![NextAction::AskHuman {
                    gate: HumanGate::ConfirmObservation,
                    options: vec!["reject_alias".to_owned(), "align_types".to_owned()],
                    reason: "candidate alias spans incompatible entity sorts or unknown subjects"
                        .to_owned(),
                }],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                backends_used: vec![BackendKind::Occurrence],
                applicability_satisfied: true,
                bounded: false,
                vacuously_true_empty_fiber: false,
                reevaluation_verified: true,
                caveat: "structural sort check refuted alias candidate".to_owned(),
                applicability_checks: Vec::new(),
                certificates: BTreeMap::new(),
                reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
                inputs_doc,
            },
        );
    }

    let mut sig =
        collect_occurrence_signature(snap, &sort_map, &filter_fields, has_explicit_filter);
    for &(exp, e_idx, expr, param_name, param_tq) in &compound_expose_reads {
        if let Err(err) = append_compound_expose_read(
            ctx,
            snap,
            &sort_map,
            CompoundReadTarget {
                exp,
                e_idx,
                expr,
                param_name,
                param_tq,
            },
            &mut sig,
        ) {
            return handle_eval_error(
                ctx,
                EvalErrorHandleArgs {
                    command: "triage",
                    canonical_args,
                    cache_key: Some(cache_key),
                    snap_id: Some(snap_id),
                    backends_used: vec![BackendKind::Occurrence],
                    inputs_doc,
                },
                err,
            );
        }
    }
    let missing_slots = slot_keys_to_missing_slots(ctx.ir, snap_id, &sig.missing_slots);
    let undeclared_slots: Vec<String> = sig
        .missing_slots
        .iter()
        .map(|k| format!("{}.{}.{}", k.snapshot, k.subject, k.display_field()))
        .collect();

    let initial_readouts = build_initial_readouts(&sort_map, &sig.base_readings);

    let mut prov = Provenance::new(
        ctx.ir
            .object_model
            .origins
            .values()
            .map(provenance_to_source_ref)
            .collect(),
        vec![MathClause::AatCh17Thm17Dot2, MathClause::AatCh17Thm17Dot6],
    );
    if prov.origins.is_empty() {
        prov.origins
            .push(provenance_to_source_ref(&snap.provenance));
    }

    let spec = OccurrenceTaskSpec {
        name: format!("triage_aliases_{snap_id}"),
        sorts,
        operations: sig.operations,
        relations: sig.relations,
        identity_requests,
        op_records: sig.op_records,
        pred_records: sig.pred_records,
        base_readings: if req.context_closed {
            sig.base_readings.clone()
        } else {
            Vec::new()
        },
        context_closed_17_5: req.context_closed,
        explicit_contexts: if req.context_closed {
            Vec::new()
        } else {
            sig.base_readings
        },
        preserve_full_domains: Vec::new(),
        initial_readouts,
        provenance: prov,
        max_congruence_steps: ctx.ir.limits.max_congruence_steps,
        max_partitions: ctx.ir.limits.max_set_partitions,
        undeclared_unobserved_slots: undeclared_slots,
    };

    let checked = match run_shigure_validated(ctx.ir, ctx.control, "occurrence_validation", || {
        CheckedOccurrenceTask::validate(spec)
    }) {
        Ok(c) => c,
        Err(archsig_eval::EvalError::Invalid(detail)) => {
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "triage",
                    canonical_args,
                    code: archsig_ir::UndeterminedCode::ApplicabilityConditionNotMet,
                    limit_info: None,
                    detail: format!("occurrence task validation failed: {detail}"),
                    backends_used: vec![BackendKind::Occurrence],
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    vacuously_true_empty_fiber: false,
                    missing_slots,
                    next_actions: Vec::new(),
                    inputs_doc,
                },
            );
        }
        Err(e) => {
            return handle_eval_err_or_undet(
                ctx,
                "triage",
                canonical_args,
                vec![BackendKind::Occurrence],
                inputs_doc,
                e,
            );
        }
    };

    let outcome = match run_shigure_guarded(ctx.ir, ctx.control, || solve_occurrence_task(&checked))
    {
        Ok(o) => o,
        Err(archsig_eval::EvalError::Interrupted { signal, detail }) => {
            return finalize_interrupted(
                ctx,
                "triage",
                canonical_args,
                signal,
                detail,
                vec![BackendKind::Occurrence],
                inputs_doc,
            );
        }
        Err(e) => return Err(eval_err_to_ir(e)),
    };

    if let archsig_shigure::ir::result::Verdict::Undetermined(reason) = &outcome.verdict {
        return crate::shigure_bridge::finalize_shigure_undetermined(
            ctx,
            crate::shigure_bridge::ShigureUndetArgs {
                command: "triage",
                canonical_args,
                cache_key: Some(cache_key),
                snap_id: Some(snap_id),
                backends_used: vec![BackendKind::Occurrence],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                extra_missing_slots: missing_slots,
                extra_next_actions: Vec::new(),
                inputs_doc,
            },
            reason,
        );
    }

    let mut verdict = map_shigure_verdict(&outcome.verdict);
    let mut findings = Vec::new();
    let mut candidates = Vec::new();
    let mut certificates = BTreeMap::new();

    if let Some(detail) = &outcome.occurrence() {
        certificates.insert("occurrence".to_owned(), detail.to_json());
        for (i, col) in detail.collisions.iter().enumerate() {
            findings.push(Finding {
                id: format!("triage.occurrence.collision.{i}"),
                kind: FindingKind::Conflict,
                severity: Severity::Blocking,
                code: FindingCode::Domain(archsig_ir::DomainFindingCode::AliasCollision),
                title: col.detail.clone(),
                detail: WireJson::obj([
                    ("kind", WireJson::Str(col.kind.clone())),
                    (
                        "derivation_steps",
                        WireJson::Arr(
                            col.derivation_steps
                                .iter()
                                .cloned()
                                .map(WireJson::Str)
                                .collect(),
                        ),
                    ),
                ]),
                locations: aliases
                    .iter()
                    .filter_map(|a| provenance_to_location(&a.provenance))
                    .collect(),
            });
        }
        for (i, sep) in detail.separating_contexts.iter().enumerate() {
            let mut sep_locs: Vec<SourceLocation> = Vec::new();
            for s in [snap.subjects.get(&sep.lhs), snap.subjects.get(&sep.rhs)]
                .into_iter()
                .flatten()
            {
                if let Some(loc) = provenance_to_location(&s.provenance)
                    && !sep_locs.contains(&loc)
                {
                    sep_locs.push(loc);
                }
            }
            for a in aliases.iter().filter(|a| {
                (a.lhs == sep.lhs && a.rhs == sep.rhs) || (a.lhs == sep.rhs && a.rhs == sep.lhs)
            }) {
                if let Some(loc) = provenance_to_location(&a.provenance)
                    && !sep_locs.contains(&loc)
                {
                    sep_locs.push(loc);
                }
            }
            findings.push(Finding {
                id: format!("triage.occurrence.sep.{i}"),
                kind: FindingKind::Counterexample,
                severity: Severity::Blocking,
                code: FindingCode::Domain(archsig_ir::DomainFindingCode::SeparatingContext),
                title: format!(
                    "`{}` vs `{}` separated by `{}`",
                    sep.lhs, sep.rhs, sep.context_expr
                ),
                detail: WireJson::obj([
                    ("sort", WireJson::Str(sep.sort.clone())),
                    ("lhs", WireJson::Str(sep.lhs.clone())),
                    ("rhs", WireJson::Str(sep.rhs.clone())),
                    ("context_expr", WireJson::Str(sep.context_expr.clone())),
                    ("verified", WireJson::Bool(sep.verified)),
                ]),
                locations: sep_locs,
            });
        }
        let classes_source = detail
            .coarsest_sound_classes
            .as_ref()
            .unwrap_or(&detail.context_equivalence_classes);
        for (sort_name, groups) in classes_source {
            candidates.push(CandidateEntry {
                index: candidates.len(),
                kind: "equivalence_classes".to_owned(),
                label: format!("{sort_name} ({} class(es))", groups.len()),
                cost: None,
                payload: WireJson::Arr(
                    groups
                        .iter()
                        .map(|g| WireJson::Arr(g.iter().cloned().map(WireJson::Str).collect()))
                        .collect(),
                ),
            });
        }
    }

    let mut reeval_ok = outcome.occurrence().is_some_and(|d| {
        d.derivation_verified
            && d.attribute_realization
                .as_ref()
                .and_then(|ar| ar.reevaluation.as_ref())
                .is_none_or(|r| r.matched)
    });

    match crate::triage::quotient_norm::augment_triage_aliases_with_quotient_norm(
        ctx,
        crate::triage::quotient_norm::QuotientAugmentArgs {
            snap,
            snap_id,
            aliases,
            filter_fields: &filter_fields,
            compound_expose_reads: &compound_expose_reads,
            has_explicit_filter,
        },
        crate::triage::quotient_norm::QuotientAugmentOut {
            verdict: &mut verdict,
            findings: &mut findings,
            candidates: &mut candidates,
            certificates: &mut certificates,
            reeval_ok: &mut reeval_ok,
        },
    )? {
        crate::triage::quotient_norm::QuotientAugmentOutcome::Ok => {}
        crate::triage::quotient_norm::QuotientAugmentOutcome::Interrupted(sig, detail) => {
            return finalize_interrupted(
                ctx,
                "triage",
                canonical_args,
                sig,
                detail,
                vec![BackendKind::Occurrence],
                inputs_doc,
            );
        }
        crate::triage::quotient_norm::QuotientAugmentOutcome::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
        } => {
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "triage",
                    canonical_args,
                    code,
                    limit_info,
                    detail,
                    backends_used: vec![BackendKind::Occurrence],
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    vacuously_true_empty_fiber: false,
                    missing_slots,
                    next_actions: Vec::new(),
                    inputs_doc,
                },
            );
        }
    }

    if verdict == Verdict::Refuted && findings.is_empty() {
        let mut steps = Vec::new();
        for a in aliases {
            steps.push(format!("alias candidate `{}` == `{}`", a.lhs, a.rhs));
        }
        if steps.is_empty() {
            steps.push("alias identification contradicted snapshot observations".to_owned());
        }
        findings.push(Finding {
            id: "triage.occurrence.refuted".to_owned(),
            kind: FindingKind::Conflict,
            severity: Severity::Blocking,
            code: FindingCode::Domain(archsig_ir::DomainFindingCode::AliasCollision),
            title: format!("alias candidates conflict on snapshot `{snap_id}`"),
            detail: WireJson::obj([
                ("kind", WireJson::Str("alias_refutation".to_owned())),
                (
                    "derivation_steps",
                    WireJson::Arr(steps.into_iter().map(WireJson::Str).collect()),
                ),
            ]),
            locations: aliases
                .iter()
                .filter_map(|a| provenance_to_location(&a.provenance))
                .collect(),
        });
    }

    let next_actions = if verdict == Verdict::Refuted {
        vec![NextAction::AskHuman {
            gate: HumanGate::ConfirmObservation,
            options: vec!["split_alias".to_owned(), "refine_correspondence".to_owned()],
            reason: "alias identification conflicts with observed behavior or contexts".to_owned(),
        }]
    } else {
        Vec::new()
    };

    finalize_compute_outcome(
        ctx,
        Some(cache_key),
        ComputeOutcomeArgs {
            command: "triage",
            canonical_args,
            verdict,
            interrupt_kind: None,
            summary: format!(
                "triage --aliases ({snap_id}): {} (finding(s): {})",
                verdict.as_str(),
                findings.len()
            ),
            findings,
            candidates,
            missing_slots: Vec::new(),
            next_actions,
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: vec![BackendKind::Occurrence],
            applicability_satisfied: true,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: reeval_ok,
            caveat: "congruence closure and context equivalence over snapshot observations"
                .to_owned(),
            applicability_checks: shigure_checks_to_ir(&outcome.applicability),
            certificates,
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(reeval_ok))]),
            inputs_doc,
        },
    )
}

struct OccurrenceSignature {
    operations: Vec<OccurrenceOpSpec>,
    op_records: Vec<OpOutputRecord>,
    relations: Vec<OccurrenceRelSpec>,
    pred_records: Vec<PredicateRecord>,
    base_readings: Vec<OccurrenceReadingSpec>,
    missing_slots: BTreeSet<SlotKey>,
}

fn collect_occurrence_signature(
    snap: &archsig_ir::model::IrSnapshot,
    sort_map: &BTreeMap<String, Vec<String>>,
    filter_fields: &BTreeSet<(String, String)>,
    has_explicit_filter: bool,
) -> OccurrenceSignature {
    let mut ops_by_key: BTreeMap<String, OccurrenceOpSpec> = BTreeMap::new();
    let mut op_records = Vec::new();
    let mut readings_map: BTreeMap<(String, String), BTreeMap<String, Option<String>>> =
        BTreeMap::new();
    let mut missing_slots = BTreeSet::new();

    for (subj_id, subj) in &snap.subjects {
        let sort = &subj.type_qname;
        for (fname, fstate) in &subj.fields {
            let include = if has_explicit_filter {
                filter_fields.contains(&(sort.clone(), fname.clone()))
                    || filter_fields.iter().any(|(ent, fld)| {
                        fld == fname && (ent == sort || sort.ends_with(&format!(".{ent}")))
                    })
            } else {
                true
            };
            if !include {
                continue;
            }
            let ty = match fstate {
                FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty,
            };
            let is_ref_ty = matches!(
                ty,
                ResolvedType::Ref(_)
                    | ResolvedType::Owned { .. }
                    | ResolvedType::Entity(_)
                    | ResolvedType::Arrow(_)
            );

            match fstate {
                FieldState::Missing { .. } => {
                    missing_slots.insert(SlotKey::new(
                        snap.id.clone(),
                        subj_id.clone(),
                        fname.clone(),
                    ));
                }
                FieldState::Known { value, .. } if is_ref_ty => {
                    if let Some((target_snap, target_id)) = value.as_subject_ref(&snap.id) {
                        if target_snap == snap.id
                            && let Some(target_subj) = snap.subjects.get(target_id)
                        {
                            let op_name = format!("{sort}.{fname}");
                            ops_by_key
                                .entry(op_name.clone())
                                .or_insert_with(|| OccurrenceOpSpec {
                                    name: op_name.clone(),
                                    arg_sorts: vec![sort.clone()],
                                    out_sort: target_subj.type_qname.clone(),
                                    is_total: false,
                                });
                            op_records.push(OpOutputRecord {
                                op_name,
                                arg_sorts: vec![sort.clone()],
                                out_sort: target_subj.type_qname.clone(),
                                args: vec![subj_id.clone()],
                                output: target_id.to_owned(),
                                positive: true,
                            });
                        } else if target_snap != snap.id {
                            readings_map
                                .entry((sort.clone(), fname.clone()))
                                .or_default()
                                .insert(
                                    subj_id.clone(),
                                    Some(format!("@{target_snap}/{target_id}")),
                                );
                        }
                    }
                }
                FieldState::Known { value, .. } => {
                    let resolved = value.resolve_self_snap(&snap.id);
                    let mapped = match resolved.as_ref() {
                        IrValue::None => None,
                        other => Some(format_ir_value(other)),
                    };
                    readings_map
                        .entry((sort.clone(), fname.clone()))
                        .or_default()
                        .insert(subj_id.clone(), mapped);
                }
            }
        }
    }

    let mut base_readings = Vec::new();
    for ((sort, fname), mut vals) in readings_map {
        if let Some(all_elems) = sort_map.get(&sort) {
            for e in all_elems {
                vals.entry(e.clone()).or_insert(None);
            }
        }
        base_readings.push(OccurrenceReadingSpec {
            name: format!("{sort}.{fname}"),
            sort,
            values: vals,
        });
    }

    OccurrenceSignature {
        operations: ops_by_key.into_values().collect(),
        op_records,
        relations: Vec::new(),
        pred_records: Vec::new(),
        base_readings,
        missing_slots,
    }
}

struct CompoundReadTarget<'a> {
    exp: &'a IrExpose,
    e_idx: usize,
    expr: &'a TypedExpr,
    param_name: &'a str,
    param_tq: &'a str,
}

fn append_compound_expose_read(
    ctx: &CompileCtx<'_>,
    snap: &IrSnapshot,
    sort_map: &BTreeMap<String, Vec<String>>,
    tgt: CompoundReadTarget<'_>,
    sig: &mut OccurrenceSignature,
) -> archsig_eval::EvalResult<()> {
    let CompoundReadTarget {
        exp,
        e_idx,
        expr,
        param_name,
        param_tq,
    } = tgt;
    let obs_name = format!("{}#reads_{e_idx}", exp.qname);
    let ev_ctx = EvalCtx {
        ir: ctx.ir,
        snapshot_id: &snap.id,
        overlay: None,
        post_overlay: None,
        control: Some(ctx.control),
        excluded_subjects: None,
    };
    let mut trace = EvalTrace::default();
    for (sort, elems) in sort_map {
        if !entity_matches_qname(sort, param_tq) || elems.is_empty() {
            continue;
        }
        let mut evaluated: BTreeMap<String, Option<IrValue>> = BTreeMap::new();
        for sid in elems {
            let env = BTreeMap::from([(
                param_name.to_owned(),
                EvalVal::Known(IrValue::SubjectRef {
                    snapshot: snap.id.clone(),
                    subject: sid.clone(),
                }),
            )]);
            match eval_expr(&ev_ctx, expr, &env, &mut trace, 0)? {
                EvalVal::Unknown { missing_slots } => {
                    sig.missing_slots.extend(missing_slots);
                    evaluated.insert(sid.clone(), None);
                }
                other => {
                    evaluated.insert(sid.clone(), other.into_ir_value());
                }
            }
        }
        let mut local_targets: Vec<(String, String, String)> = Vec::new();
        let mut all_local_same_sort = evaluated.values().flatten().next().is_some();
        let mut out_sort_opt: Option<String> = None;
        for (sid, val_opt) in &evaluated {
            let Some(val) = val_opt else {
                continue;
            };
            if let IrValue::SubjectRef { snapshot, subject } = val
                && snapshot == &snap.id
                && let Some(target_subj) = snap.subjects.get(subject)
            {
                if let Some(prev) = &out_sort_opt {
                    if prev != &target_subj.type_qname {
                        all_local_same_sort = false;
                        break;
                    }
                } else {
                    out_sort_opt = Some(target_subj.type_qname.clone());
                }
                local_targets.push((sid.clone(), subject.clone(), target_subj.type_qname.clone()));
            } else {
                all_local_same_sort = false;
                break;
            }
        }
        if all_local_same_sort && let Some(out_sort) = out_sort_opt {
            sig.operations.push(OccurrenceOpSpec {
                name: obs_name.clone(),
                arg_sorts: vec![sort.clone()],
                out_sort: out_sort.clone(),
                is_total: false,
            });
            for (sid, target_id, _) in local_targets {
                sig.op_records.push(OpOutputRecord {
                    op_name: obs_name.clone(),
                    arg_sorts: vec![sort.clone()],
                    out_sort: out_sort.clone(),
                    args: vec![sid],
                    output: target_id,
                    positive: true,
                });
            }
            continue;
        }
        let mut reading_vals = BTreeMap::new();
        for sid in elems {
            let mapped = match evaluated.get(sid).and_then(|o| o.as_ref()) {
                None | Some(IrValue::None) => None,
                Some(IrValue::SubjectRef { snapshot, subject }) => {
                    Some(format!("@{snapshot}/{subject}"))
                }
                Some(other) => Some(format_ir_value(other)),
            };
            reading_vals.insert(sid.clone(), mapped);
        }
        sig.base_readings.push(OccurrenceReadingSpec {
            name: obs_name.clone(),
            sort: sort.clone(),
            values: reading_vals,
        });
    }
    Ok(())
}

fn build_initial_readouts(
    sort_map: &BTreeMap<String, Vec<String>>,
    base_readings: &[OccurrenceReadingSpec],
) -> Vec<OccurrenceInitialReadoutSpec> {
    let mut out = Vec::new();
    for (sort, elems) in sort_map {
        if elems.is_empty() {
            continue;
        }
        let readings: Vec<&OccurrenceReadingSpec> =
            base_readings.iter().filter(|r| &r.sort == sort).collect();
        if readings.is_empty() {
            continue;
        }
        let mut values = BTreeMap::new();
        for e in elems {
            let parts: Vec<String> = readings
                .iter()
                .map(|r| {
                    let v = r.values.get(e).and_then(|o| o.as_deref()).unwrap_or("none");
                    format!("{}={v}", r.name)
                })
                .collect();
            values.insert(e.clone(), parts.join(";"));
        }
        out.push(OccurrenceInitialReadoutSpec {
            sort: sort.clone(),
            values,
        });
    }
    out
}
