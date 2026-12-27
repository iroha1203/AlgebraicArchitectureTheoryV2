//! `compose --assemble`（モード 1: 3 担当以上モデル統合・共有キー同値閉包・操作自然性・全体 Law 検査）。

use crate::compose::assemble_eval::{AssembleStatus, AssembledSubject, assemble_snapshots};
use crate::compose::assemble_nat::{
    NaturalityOutcome, build_assembled_ir, check_translate_naturality,
};
use crate::compose::{
    ComposeRequest, ComposeUndetArgs, eval_err_to_compose_interrupted_or_ir,
    finalize_compose_undet, finalize_compose_undet_structured, resolve_correspondence_ir,
};
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, UndeterminedOutcomeArgs, finalize_compute_outcome,
    finalize_interrupted, finalize_undetermined_outcome, make_undetermined_finding,
    slot_keys_to_missing_slots,
};
use archsig_eval::{EvalError, InvariantStatus, SlotKey, VerifyEvalOptions, evaluate_invariants};
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    ApplicabilityCheck, BackendKind, CandidateEntry, EvidenceDoc, FieldState, Finding, FindingCode,
    FindingKind, InvariantRole, IrError, IrResult, NextAction, ProofScopeKind, ResponseEnvelope,
    Severity, UndeterminedCode, UnifiedIr, Verdict, WireJson, encode_ir_value,
};
use std::collections::{BTreeMap, BTreeSet};

pub fn run_assemble(
    ctx: &CompileCtx<'_>,
    canon: &str,
    cache_key: Option<&CommandCacheKey>,
    req: &ComposeRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let ComposeRequest::Assemble {
        correspondences,
        snapshots,
        joins,
    } = req
    else {
        return Err(IrError::usage(
            "invalid_mode",
            "expected Assemble compose mode",
        ));
    };
    let inputs_doc = WireJson::obj([
        ("mode", WireJson::Str("assemble".to_owned())),
        (
            "snapshots",
            WireJson::Arr(snapshots.iter().cloned().map(WireJson::Str).collect()),
        ),
        (
            "correspondences",
            WireJson::Arr(correspondences.iter().cloned().map(WireJson::Str).collect()),
        ),
        (
            "joins",
            WireJson::Arr(joins.iter().cloned().map(WireJson::Str).collect()),
        ),
    ]);
    let backends = vec![
        BackendKind::Assemble,
        BackendKind::AssembleMap,
        BackendKind::Localize,
        BackendKind::Diagnose,
    ];

    if snapshots.len() < 2 {
        return Err(IrError::usage(
            "missing_flag",
            "`compose --assemble` requires at least 2 `--snapshots`",
        ));
    }
    if correspondences.is_empty() && joins.is_empty() {
        return Err(IrError::usage(
            "missing_flag",
            "`compose --assemble` requires at least one `--correspondence` or `--join`",
        ));
    }

    let mut join_pairs = Vec::with_capacity(joins.len());
    for raw in joins {
        let Some((lhs, rhs)) = raw.split_once("==") else {
            return Err(IrError::usage(
                "invalid_join",
                format!("invalid `--join` syntax `{raw}`; expected `EntityA.field==EntityB.field`"),
            ));
        };
        let l = lhs.trim();
        let r = rhs.trim();
        let valid_side = |s: &str| {
            s.rsplit_once('.').is_some_and(|(ent, fld)| {
                !ent.is_empty() && !fld.is_empty() && !ent.split('.').any(str::is_empty)
            })
        };
        if !valid_side(l) || !valid_side(r) {
            return Err(IrError::usage(
                "invalid_join",
                format!("`--join` sides must be `[Schema.]Entity.field`, got `{raw}`"),
            ));
        }
        for side in [l, r] {
            let (target_name, fld_name) = side.rsplit_once('.').expect("validated above");
            let mut matching_ents: Vec<&archsig_lang::check::schema::CheckedEntity> = ctx
                .ir
                .object_model
                .entities
                .values()
                .filter(|e| {
                    e.qname == target_name
                        || e.short_name == target_name
                        || crate::inv_support::entity_matches_qname(&e.qname, target_name)
                })
                .collect();
            if matching_ents.is_empty() {
                for snap_id in snapshots {
                    if let Some(snap) = ctx.ir.object_model.snapshots.get(snap_id)
                        && let Some(subj) = snap.subjects.get(target_name)
                        && let Some(ent) = ctx.ir.object_model.entities.get(&subj.type_qname)
                    {
                        matching_ents.push(ent);
                    }
                }
            }
            if matching_ents.is_empty()
                && let Some((head, rest)) = side.split_once('.')
                && rest.contains('.')
            {
                let mut cur_ents: Vec<&archsig_lang::check::schema::CheckedEntity> = Vec::new();
                for snap_id in snapshots {
                    if let Some(snap) = ctx.ir.object_model.snapshots.get(snap_id)
                        && let Some(subj) = snap.subjects.get(head)
                        && let Some(ent) = ctx.ir.object_model.entities.get(&subj.type_qname)
                    {
                        cur_ents.push(ent);
                    }
                }
                if cur_ents.is_empty() {
                    cur_ents = ctx
                        .ir
                        .object_model
                        .entities
                        .values()
                        .filter(|e| {
                            e.qname == head
                                || e.short_name == head
                                || crate::inv_support::entity_matches_qname(&e.qname, head)
                        })
                        .collect();
                }
                let segs: Vec<&str> = rest.split('.').collect();
                for seg in &segs[..segs.len() - 1] {
                    let mut next_ents = Vec::new();
                    for ent in &cur_ents {
                        if let Some(f) = ent.fields.iter().find(|f| f.name == *seg)
                            && let Some(tq) = f.ty.target_qname()
                            && let Some(target_ent) = ctx.ir.object_model.entities.get(tq)
                        {
                            next_ents.push(target_ent);
                        }
                    }
                    cur_ents = next_ents;
                }
                matching_ents = cur_ents;
            }
            if matching_ents.is_empty() {
                return Err(IrError::invalid(
                    "unknown_join_entity",
                    format!(
                        "`--join` references undefined entity or subject `{target_name}` in `{raw}`"
                    ),
                ));
            }
            if !matching_ents
                .iter()
                .any(|e| e.fields.iter().any(|f| f.name == fld_name))
            {
                return Err(IrError::invalid(
                    "unknown_join_field",
                    format!(
                        "`--join` references undefined field `{fld_name}` on `{target_name}` in `{raw}`"
                    ),
                ));
            }
        }
        join_pairs.push((l.to_owned(), r.to_owned()));
    }

    let mut corrs = Vec::with_capacity(correspondences.len());
    for c in correspondences {
        corrs.push(resolve_correspondence_ir(ctx.ir, c)?);
    }

    let outcome = match assemble_snapshots(
        ctx.ir,
        snapshots,
        correspondences,
        &join_pairs,
        Some(ctx.control),
    ) {
        Ok(o) => o,
        Err(e) => {
            return eval_err_to_compose_interrupted_or_ir(ctx, canon, backends, inputs_doc, e);
        }
    };

    match outcome.status {
        AssembleStatus::Refuted {
            conflicts,
            locations,
        } => {
            let findings = conflicts
                .iter()
                .enumerate()
                .map(|(i, msg)| Finding {
                    id: format!("f_asm_conflict_{i}"),
                    kind: FindingKind::Obstruction,
                    severity: Severity::Blocking,
                    code: FindingCode::Domain(archsig_ir::DomainFindingCode::CechOverlapConflict),
                    title: msg.clone(),
                    detail: WireJson::obj([("conflict", WireJson::Str(msg.clone()))]),
                    locations: locations.clone(),
                })
                .collect();
            let mut certs = BTreeMap::new();
            certs.insert(
                "empty_witness".to_owned(),
                WireJson::obj([
                    (
                        "kind",
                        WireJson::Str("assemble_overlap_conflict".to_owned()),
                    ),
                    (
                        "conflicts",
                        WireJson::Arr(conflicts.iter().cloned().map(WireJson::Str).collect()),
                    ),
                ]),
            );
            finalize_compute_outcome(
                ctx,
                cache_key,
                ComputeOutcomeArgs {
                    command: "compose",
                    canonical_args: canon,
                    verdict: Verdict::Refuted,
                    interrupt_kind: None,
                    summary: format!(
                        "assemble detected {} overlap conflict(s) across snapshots",
                        conflicts.len()
                    ),
                    findings,
                    candidates: Vec::new(),
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    backends_used: backends,
                    applicability_satisfied: true,
                    bounded: true,
                    vacuously_true_empty_fiber: false,
                    reevaluation_verified: true,
                    caveat: "conflicting field values across correspondence equivalence class"
                        .to_owned(),
                    applicability_checks: Vec::new(),
                    certificates: certs,
                    reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
                    inputs_doc,
                },
            )
        }
        AssembleStatus::Undetermined {
            code,
            detail,
            locations,
        } => {
            let next_actions = if code == UndeterminedCode::VisibilityInsufficient {
                vec![NextAction::RunCommand {
                    command: "archsig compose --visibility".to_owned(),
                    reason: "insufficient shared visibility across snapshots to merge objects"
                        .to_owned(),
                }]
            } else {
                Vec::new()
            };
            finalize_compose_undet(
                ctx,
                ComposeUndetArgs {
                    canon,
                    cache_key,
                    backends,
                    scope_kind: ProofScopeKind::PartialEvaluation,
                    code,
                    detail,
                    locations,
                    next_actions,
                    inputs_doc,
                },
            )
        }
        AssembleStatus::Established {
            equivalence_classes,
            assembled_subjects,
            cech_overlap_count,
        } => {
            // 操作自然性チェック: correspondence の translate が map 等式に対して実評価可換か検証
            match check_translate_naturality(
                ctx.ir,
                snapshots,
                &assembled_subjects,
                &corrs,
                ctx.control,
            ) {
                Err(e) => {
                    return crate::compose::eval_err_to_compose_interrupted_or_ir(
                        ctx, canon, backends, inputs_doc, e,
                    );
                }
                Ok(Some(NaturalityOutcome::Undetermined {
                    code,
                    detail,
                    missing_slots,
                })) => {
                    let ms = slot_keys_to_missing_slots(
                        ctx.ir,
                        snapshots.first().map_or("", String::as_str),
                        &missing_slots,
                    );
                    return finalize_compose_undet_structured(
                        ctx,
                        ComposeUndetArgs {
                            canon,
                            cache_key,
                            backends,
                            scope_kind: ProofScopeKind::PartialEvaluation,
                            code,
                            detail,
                            locations: Vec::new(),
                            next_actions: Vec::new(),
                            inputs_doc,
                        },
                        None,
                        ms,
                        Vec::new(),
                    );
                }
                Ok(Some(NaturalityOutcome::Refuted(op_conflict))) => {
                    return finalize_compute_outcome(
                        ctx,
                        cache_key,
                        ComputeOutcomeArgs {
                            command: "compose",
                            canonical_args: canon,
                            verdict: Verdict::Refuted,
                            interrupt_kind: None,
                            summary: op_conflict.clone(),
                            findings: vec![Finding {
                                id: "f_asm_nat".to_owned(),
                                kind: FindingKind::Obstruction,
                                severity: Severity::Blocking,
                                code: FindingCode::Domain(
                                    archsig_ir::DomainFindingCode::OperationNaturalityConflict,
                                ),
                                title: op_conflict.clone(),
                                detail: archsig_ir::finding_detail::detail_text(op_conflict),
                                locations: Vec::new(),
                            }],
                            candidates: Vec::new(),
                            missing_slots: Vec::new(),
                            next_actions: Vec::new(),
                            scope_kind: ProofScopeKind::ExactAlgebraicModel,
                            backends_used: backends,
                            applicability_satisfied: true,
                            bounded: true,
                            vacuously_true_empty_fiber: false,
                            reevaluation_verified: true,
                            caveat: "translated operation naturality failed".to_owned(),
                            applicability_checks: Vec::new(),
                            certificates: BTreeMap::new(),
                            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
                            inputs_doc,
                        },
                    );
                }
                Ok(None) => {}
            }

            let (synth_ir, synth_snap) = build_assembled_ir(ctx.ir, snapshots, &assembled_subjects);
            let eval_out = match evaluate_invariants(
                &synth_ir,
                &VerifyEvalOptions {
                    snapshot: Some(synth_snap.clone()),
                    ..Default::default()
                },
                Some(ctx.control),
            ) {
                Ok(out) => out,
                Err(mut e) => {
                    if let EvalError::Undetermined { missing_slots, .. } = &mut e {
                        *missing_slots =
                            map_assembled_missing(ctx.ir, &assembled_subjects, missing_slots);
                    }
                    return crate::compose::eval_err_to_compose_interrupted_or_ir(
                        ctx, canon, backends, inputs_doc, e,
                    );
                }
            };

            let mut missing_keys: BTreeSet<SlotKey> = BTreeSet::new();
            let mut refuted_findings = Vec::new();
            for inv_out in &eval_out {
                match &inv_out.status {
                    InvariantStatus::Refuted {
                        detail, locations, ..
                    } => {
                        refuted_findings.push(Finding {
                            id: format!("f_asm_law_{}", refuted_findings.len()),
                            kind: FindingKind::Obstruction,
                            severity: Severity::Blocking,
                            code: FindingCode::Domain(
                                archsig_ir::DomainFindingCode::GlobalLawViolated,
                            ),
                            title: format!("{}: {detail}", inv_out.qname),
                            detail: WireJson::obj([(
                                "invariant",
                                WireJson::Str(inv_out.qname.clone()),
                            )]),
                            locations: locations.clone(),
                        });
                    }
                    InvariantStatus::Undetermined {
                        code,
                        limit_info,
                        missing_slots,
                        detail,
                        locations,
                        ..
                    } => {
                        if *code == UndeterminedCode::UnobservedDependency {
                            for k in missing_slots {
                                missing_keys.insert(k.clone());
                            }
                        } else {
                            return crate::compose::finalize_compose_undet_with_limit(
                                ctx,
                                ComposeUndetArgs {
                                    canon,
                                    cache_key,
                                    backends,
                                    scope_kind: ProofScopeKind::PartialEvaluation,
                                    code: *code,
                                    detail: detail.clone(),
                                    locations: locations.clone(),
                                    next_actions: Vec::new(),
                                    inputs_doc,
                                },
                                limit_info.clone(),
                            );
                        }
                    }
                    InvariantStatus::Established { .. } => {}
                }
            }

            if !refuted_findings.is_empty() {
                let mut certs = BTreeMap::new();
                certs.insert(
                    "empty_witness".to_owned(),
                    WireJson::obj([(
                        "kind",
                        WireJson::Str("assembled_global_law_violation".to_owned()),
                    )]),
                );
                return finalize_compute_outcome(
                    ctx,
                    cache_key,
                    ComputeOutcomeArgs {
                        command: "compose",
                        canonical_args: canon,
                        verdict: Verdict::Refuted,
                        interrupt_kind: None,
                        summary: format!(
                            "assembled global model violates {} required invariant(s)",
                            refuted_findings.len()
                        ),
                        findings: refuted_findings,
                        candidates: Vec::new(),
                        missing_slots: Vec::new(),
                        next_actions: Vec::new(),
                        scope_kind: ProofScopeKind::ExactAlgebraicModel,
                        backends_used: backends,
                        applicability_satisfied: true,
                        bounded: true,
                        vacuously_true_empty_fiber: false,
                        reevaluation_verified: true,
                        caveat: "global law evaluation failed on assembled model".to_owned(),
                        applicability_checks: Vec::new(),
                        certificates: certs,
                        reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
                        inputs_doc,
                    },
                );
            }

            if !missing_keys.is_empty() {
                let has_explicit_missing = missing_keys.iter().any(|k| {
                    let orig_sub = k.subject.split("#t").next().unwrap_or(k.subject.as_str());
                    assembled_subjects
                        .get(orig_sub)
                        .and_then(|asub| {
                            asub.members.iter().find_map(|(sid, oid)| {
                                ctx.ir
                                    .object_model
                                    .snapshots
                                    .get(sid)
                                    .and_then(|s| s.subjects.get(oid))
                                    .and_then(|o| o.fields.get(&k.field))
                                    .filter(|fs| fs.is_missing())
                            })
                        })
                        .is_some()
                });
                let has_expose = !ctx.ir.visibility_cover.exposes.is_empty();
                if has_expose && !has_explicit_missing {
                    return finalize_compose_undet(
                        ctx,
                        ComposeUndetArgs {
                            canon,
                            cache_key,
                            backends,
                            scope_kind: ProofScopeKind::PartialEvaluation,
                            code: UndeterminedCode::VisibilityInsufficient,
                            detail: "assembled model omits field(s) needed by global laws; extend `expose` visibility".to_owned(),
                            locations: Vec::new(),
                            next_actions: vec![NextAction::RunCommand {
                                command: "archsig compose --visibility".to_owned(),
                                reason: "compute minimal additional expose reads for global laws".to_owned(),
                            }],
                            inputs_doc,
                        },
                    );
                }
                let remapped_missing =
                    map_assembled_missing(ctx.ir, &assembled_subjects, &missing_keys);
                let mslots = slot_keys_to_missing_slots(
                    ctx.ir,
                    snapshots.first().map_or("", String::as_str),
                    &remapped_missing,
                );
                return finalize_compute_outcome(
                    ctx,
                    cache_key,
                    ComputeOutcomeArgs {
                        command: "compose",
                        canonical_args: canon,
                        verdict: Verdict::Undetermined,
                        interrupt_kind: None,
                        summary: "assembled global law evaluation depends on missing slot(s)"
                            .to_owned(),
                        findings: vec![make_undetermined_finding(
                            "f_asm_missing",
                            UndeterminedCode::UnobservedDependency,
                            "missing slot(s) in assembled snapshots",
                            "assembled global law evaluation depends on missing slot(s)",
                            &mslots,
                        )],
                        candidates: Vec::new(),
                        missing_slots: mslots,
                        next_actions: vec![NextAction::RunCommand {
                            command: "archsig plan-obs --from <handle>".to_owned(),
                            reason: "observe missing slots before assembling global model"
                                .to_owned(),
                        }],
                        scope_kind: ProofScopeKind::PartialEvaluation,
                        backends_used: backends,
                        applicability_satisfied: false,
                        bounded: true,
                        vacuously_true_empty_fiber: false,
                        reevaluation_verified: false,
                        caveat: "global law depends on unobserved slots".to_owned(),
                        applicability_checks: Vec::new(),
                        certificates: BTreeMap::new(),
                        reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
                        inputs_doc,
                    },
                );
            }

            let candidate_payload = build_assemble_payload(
                &equivalence_classes,
                &assembled_subjects,
                cech_overlap_count,
            );
            let mut certs = BTreeMap::new();
            certs.insert("assembled_map".to_owned(), candidate_payload.clone());
            certs.insert(
                "cech_overlap".to_owned(),
                WireJson::obj([("edge_count", WireJson::Nat(cech_overlap_count as u64))]),
            );
            if let Err(e) = crate::compose::part7_recon::attach_assemble_part7_certs(
                ctx,
                snapshots,
                &assembled_subjects,
                &synth_ir,
                &synth_snap,
                &mut certs,
            ) {
                if let EvalError::Interrupted { signal, detail } = e {
                    return finalize_interrupted(
                        ctx, "compose", canon, signal, detail, backends, inputs_doc,
                    );
                }
                return Err(crate::shigure_bridge::eval_err_to_ir(e));
            }
            let verified_count = eval_out
                .iter()
                .filter(|e| {
                    matches!(e.status, InvariantStatus::Established { .. })
                        && ctx
                            .ir
                            .constraint_system
                            .invariants
                            .get(&e.qname)
                            .is_some_and(|inv| inv.role == InvariantRole::Required)
                })
                .count();
            let mut checks = vec![
                ApplicabilityCheck {
                    name: "equivalence_classes_nonempty".to_owned(),
                    passed: !equivalence_classes.is_empty(),
                    detail: format!("{} classes", equivalence_classes.len()),
                },
                ApplicabilityCheck {
                    name: "global_required_invariants_verified".to_owned(),
                    passed: true,
                    detail: format!("{verified_count} verified"),
                },
            ];
            let mut verdict = Verdict::Established;
            let mut findings = Vec::new();
            let mut next_actions = Vec::new();
            let mut reeval_ok = true;
            match crate::compose::holonomy_lift::check_compose_holonomy_symmetry(
                ctx,
                correspondences,
                snapshots,
            )? {
                crate::compose::holonomy_lift::HolonomyCheckOutcome::None => {}
                crate::compose::holonomy_lift::HolonomyCheckOutcome::Interrupted(sig, detail) => {
                    return finalize_interrupted(
                        ctx, "compose", canon, sig, detail, backends, inputs_doc,
                    );
                }
                crate::compose::holonomy_lift::HolonomyCheckOutcome::ResourceLimitExceeded(
                    limit_info,
                    detail,
                ) => {
                    return crate::compose::finalize_compose_undet_with_limit(
                        ctx,
                        ComposeUndetArgs {
                            canon,
                            cache_key,
                            backends,
                            scope_kind: ProofScopeKind::BoundedModelCheck,
                            code: UndeterminedCode::ResourceLimitExceeded,
                            detail,
                            locations: Vec::new(),
                            next_actions: Vec::new(),
                            inputs_doc,
                        },
                        limit_info,
                    );
                }
                crate::compose::holonomy_lift::HolonomyCheckOutcome::Undetermined {
                    code,
                    detail,
                    missing_slots,
                } => {
                    return finalize_undetermined_outcome(
                        ctx,
                        cache_key,
                        UndeterminedOutcomeArgs {
                            command: "compose",
                            canonical_args: canon,
                            code,
                            detail,
                            backends_used: backends,
                            scope_kind: ProofScopeKind::PartialEvaluation,
                            vacuously_true_empty_fiber: false,
                            missing_slots,
                            next_actions: Vec::new(),
                            inputs_doc,
                            limit_info: None,
                        },
                    );
                }
                crate::compose::holonomy_lift::HolonomyCheckOutcome::Report { report, finding } => {
                    certs.insert("holonomy_h2".to_owned(), report.to_json());
                    checks.push(ApplicabilityCheck {
                        name: "symmetry_lift_h2_checked".to_owned(),
                        passed: finding.is_none(),
                        detail: format!(
                            "|H|={}, |K|={}",
                            report.visible_group_order, report.vertical_group_order
                        ),
                    });
                    reeval_ok = report.verified;
                    if let Some(f) = finding {
                        verdict = Verdict::Refuted;
                        findings.push(f);
                        next_actions.push(NextAction::RunCommand {
                            command: "archsig compose --merge".to_owned(),
                            reason: "resolve holonomy or H^2 symmetry obstruction".to_owned(),
                        });
                    }
                }
            }

            if verdict == Verdict::Established && !reeval_ok {
                verdict = Verdict::Undetermined;
                findings.push(crate::shigure_bridge::make_undetermined_finding(
                    "f_asm_reeval_fail",
                    UndeterminedCode::ApplicabilityConditionNotMet,
                    "assembled global model failed independent verification",
                    "assembled global model failed independent reevaluation",
                    &[],
                ));
            }
            let (summary, candidates, caveat) = if verdict == Verdict::Refuted {
                (
                    format!(
                        "holonomy or H^2 symmetry obstruction refuted global assembly across {} snapshot(s)",
                        snapshots.len()
                    ),
                    Vec::new(),
                    "holonomy or H^2 symmetry obstruction refuted global assembly".to_owned(),
                )
            } else if verdict == Verdict::Undetermined {
                (
                    format!(
                        "assembled global model could not be verified across {} snapshot(s)",
                        snapshots.len()
                    ),
                    Vec::new(),
                    "independent verification failed or could not complete".to_owned(),
                )
            } else {
                (
                    format!(
                        "assembled {} equivalence class(es) across {} snapshot(s); {verified_count} global law(s) verified",
                        equivalence_classes.len(),
                        snapshots.len()
                    ),
                    vec![CandidateEntry {
                        index: 0,
                        kind: "assembled_model".to_owned(),
                        label: format!(
                            "{} merged object(s) across {} snapshots",
                            assembled_subjects.len(),
                            snapshots.len()
                        ),
                        cost: None,
                        payload: candidate_payload,
                    }],
                    "inclusion, restriction, and global laws verified on assembled snapshot"
                        .to_owned(),
                )
            };

            finalize_compute_outcome(
                ctx,
                cache_key,
                ComputeOutcomeArgs {
                    command: "compose",
                    canonical_args: canon,
                    verdict,
                    interrupt_kind: None,
                    summary,
                    findings,
                    candidates,
                    missing_slots: Vec::new(),
                    next_actions,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    backends_used: backends,
                    applicability_satisfied: reeval_ok,
                    bounded: true,
                    vacuously_true_empty_fiber: false,
                    reevaluation_verified: reeval_ok,
                    caveat,
                    applicability_checks: checks,
                    certificates: certs,
                    reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(reeval_ok))]),
                    inputs_doc,
                },
            )
        }
    }
}

fn map_assembled_missing(
    ir: &UnifiedIr,
    assembled_subjects: &BTreeMap<String, AssembledSubject>,
    missing_keys: &BTreeSet<SlotKey>,
) -> BTreeSet<SlotKey> {
    let mut out = BTreeSet::new();
    for key in missing_keys {
        let base_sub = key
            .subject
            .split("#t")
            .next()
            .unwrap_or(key.subject.as_str());
        if let Some(asub) = assembled_subjects.get(base_sub) {
            for (sid, oid) in &asub.members {
                if let Some(s) = ir.object_model.snapshots.get(sid)
                    && let Some(subj) = s.subjects.get(oid)
                    && subj
                        .fields
                        .get(&key.field)
                        .is_some_and(FieldState::is_missing)
                {
                    out.insert(SlotKey {
                        snapshot: sid.clone(),
                        subject: oid.clone(),
                        field: key.field.clone(),
                        map_key: key.map_key.clone(),
                    });
                }
            }
            if out
                .iter()
                .all(|k| k.field != key.field || k.map_key != key.map_key)
                && let Some((sid, oid)) = asub.members.first()
            {
                out.insert(SlotKey {
                    snapshot: sid.clone(),
                    subject: oid.clone(),
                    field: key.field.clone(),
                    map_key: key.map_key.clone(),
                });
            }
        }
    }
    out
}

fn build_assemble_payload(
    eq_classes: &[Vec<(String, String)>],
    assembled_subjects: &BTreeMap<String, AssembledSubject>,
    cech_overlap_count: usize,
) -> WireJson {
    let classes_wire = WireJson::Arr(
        eq_classes
            .iter()
            .map(|cls| {
                WireJson::Arr(
                    cls.iter()
                        .map(|(s, o)| WireJson::Str(format!("{s}::{o}")))
                        .collect(),
                )
            })
            .collect(),
    );
    let subjects_wire = WireJson::Obj(
        assembled_subjects
            .iter()
            .map(|(rep, asub)| {
                let fields = WireJson::Obj(
                    asub.fields
                        .iter()
                        .map(|(k, v)| (k.clone(), encode_ir_value(v)))
                        .collect(),
                );
                (rep.clone(), fields)
            })
            .collect(),
    );
    WireJson::obj([
        ("equivalence_classes", classes_wire),
        ("assembled_subjects", subjects_wire),
        (
            "cech_overlap_count",
            WireJson::Nat(cech_overlap_count as u64),
        ),
    ])
}
