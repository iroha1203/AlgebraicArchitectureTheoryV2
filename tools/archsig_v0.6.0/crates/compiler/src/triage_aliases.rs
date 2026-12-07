//! Stage B-4 `triage --aliases`: 別名候補・使用文脈同値性解析（SHIGURE `occurrence` バックエンド、Finding 5 対応）。

use crate::poly_lower::provenance_to_source_ref;
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, UndeterminedOutcomeArgs, eval_err_to_ir,
    finalize_compute_outcome, finalize_interrupted, finalize_undetermined_outcome,
    map_shigure_verdict, map_silence_reason, run_shigure_guarded, shigure_checks_to_ir,
    shigure_json_to_wire, slot_keys_to_missing_slots,
};
use crate::triage::{TriageRequest, resolve_named_decl};
use archsig_eval::{SlotKey, format_ir_value};
use archsig_ir::model::{FieldState, IrValue};
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, Finding, FindingKind, HumanGate, IrResult,
    NextAction, ProofScopeKind, ResponseEnvelope, Severity, SourceLocation, Verdict, WireJson,
    provenance_to_location,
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

    for e in &req.exposes {
        let (_, exp) = resolve_named_decl(&ctx.ir.visibility_cover.exposes, e, "expose")?;
        filter_fields.extend(exp.reads_fields.iter().cloned());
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
                    code: "alias_sort_mismatch".to_owned(),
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
                    code: "alias_unknown_subject".to_owned(),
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

    let sig = collect_occurrence_signature(snap, &sort_map, &filter_fields, has_explicit_filter);
    let missing_slots = slot_keys_to_missing_slots(ctx.ir, snap_id, &sig.missing_slots);
    let undeclared_slots: Vec<String> = sig
        .missing_slots
        .iter()
        .map(|k| format!("{}.{}.{}", k.0, k.1, k.2))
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

    let checked = match CheckedOccurrenceTask::validate(spec) {
        Ok(c) => c,
        Err(e) => {
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "triage",
                    canonical_args,
                    code: archsig_ir::UndeterminedCode::ApplicabilityConditionNotMet,
                    detail: format!("occurrence task validation failed: {e:?}"),
                    backends_used: vec![BackendKind::Occurrence],
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    vacuously_true_empty_fiber: false,
                    missing_slots,
                    next_actions: Vec::new(),
                    inputs_doc,
                },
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
        let (code, detail, acts) = map_silence_reason(reason);
        let eff_acts = if code == archsig_ir::UndeterminedCode::UnobservedDependency
            && !missing_slots.is_empty()
        {
            Vec::new()
        } else {
            acts
        };
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "triage",
                canonical_args,
                code,
                detail,
                backends_used: vec![BackendKind::Occurrence],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: false,
                missing_slots,
                next_actions: eff_acts,
                inputs_doc,
            },
        );
    }

    let verdict = map_shigure_verdict(&outcome.verdict);
    let mut findings = Vec::new();
    let mut candidates = Vec::new();
    let mut certificates = BTreeMap::new();

    if let Some(detail) = &outcome.occurrence {
        certificates.insert(
            "occurrence".to_owned(),
            shigure_json_to_wire(&detail.to_json()),
        );
        for (i, col) in detail.collisions.iter().enumerate() {
            findings.push(Finding {
                id: format!("triage.occurrence.collision.{i}"),
                kind: FindingKind::Conflict,
                severity: Severity::Blocking,
                code: "alias_collision".to_owned(),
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
            findings.push(Finding {
                id: format!("triage.occurrence.sep.{i}"),
                kind: FindingKind::Counterexample,
                severity: Severity::Blocking,
                code: "separating_context".to_owned(),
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
                locations: Vec::new(),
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

    let next_actions = if verdict == Verdict::Refuted {
        vec![NextAction::AskHuman {
            gate: HumanGate::ConfirmObservation,
            options: vec!["split_alias".to_owned(), "refine_correspondence".to_owned()],
            reason: "alias identification conflicts with observed behavior or contexts".to_owned(),
        }]
    } else {
        Vec::new()
    };

    let reeval_ok = outcome.occurrence.as_ref().is_some_and(|d| {
        d.derivation_verified
            && d.attribute_realization
                .as_ref()
                .and_then(|ar| ar.reevaluation.as_ref())
                .is_none_or(|r| r.matched)
    });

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
                    missing_slots.insert((snap.id.clone(), subj_id.clone(), fname.clone()));
                }
                FieldState::Known { value, .. } if is_ref_ty => {
                    if let IrValue::SubjectRef {
                        snapshot: target_snap,
                        subject: target_id,
                    } = value
                    {
                        if target_snap == &snap.id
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
                                output: target_id.clone(),
                                positive: true,
                            });
                        } else if target_snap != &snap.id {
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
                    let mapped = match value {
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
