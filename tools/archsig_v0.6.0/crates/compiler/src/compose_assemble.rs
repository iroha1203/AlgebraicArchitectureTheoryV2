//! `compose --assemble`（モード 1: 3 担当以上モデル統合・共有キー同値閉包・操作自然性・全体 Law 検査）。

use crate::compose::{
    ComposeRequest, ComposeUndetArgs, eval_err_to_compose_interrupted_or_ir,
    finalize_compose_undet, resolve_correspondence_ir,
};
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, eval_err_to_ir, finalize_compute_outcome, finalize_interrupted,
    slot_keys_to_missing_slots,
};
use archsig_eval::assemble::{AssembleStatus, AssembledSubject, assemble_snapshots};
use archsig_eval::{
    EvalError, InvariantStatus, SlotKey, VerifyEvalOptions, encode_ir_value, evaluate_invariants,
};
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    ApplicabilityCheck, BackendKind, CandidateEntry, EvidenceDoc, FieldState, Finding, FindingKind,
    IrError, IrResult, IrSnapshot, IrSubject, NextAction, ProofScopeKind, ProvenanceRef,
    ResponseEnvelope, Severity, UndeterminedCode, UnifiedIr, Verdict, WireJson,
};
use archsig_lang::ast::archmap::{OriginKind, OriginMode};
use archsig_lang::ast::law::{CorrClause, InvariantRole};
use std::collections::{BTreeMap, BTreeSet};

pub fn run_assemble(
    ctx: &CompileCtx<'_>,
    canon: &str,
    cache_key: Option<&CommandCacheKey>,
    req: &ComposeRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let inputs_doc = WireJson::obj([
        ("mode", WireJson::Str("assemble".to_owned())),
        (
            "snapshots",
            WireJson::Arr(req.snapshots.iter().cloned().map(WireJson::Str).collect()),
        ),
        (
            "correspondences",
            WireJson::Arr(
                req.correspondences
                    .iter()
                    .cloned()
                    .map(WireJson::Str)
                    .collect(),
            ),
        ),
        (
            "joins",
            WireJson::Arr(req.joins.iter().cloned().map(WireJson::Str).collect()),
        ),
    ]);
    let backends = vec![
        BackendKind::Assemble,
        BackendKind::AssembleMap,
        BackendKind::Localize,
        BackendKind::Diagnose,
    ];

    if req.snapshots.len() < 2 {
        return Err(IrError::usage(
            "missing_flag",
            "`compose --assemble` requires at least 2 `--snapshots`",
        ));
    }
    if req.correspondences.is_empty() && req.joins.is_empty() {
        return Err(IrError::usage(
            "missing_flag",
            "`compose --assemble` requires at least one `--correspondence` or `--join`",
        ));
    }

    let mut join_pairs = Vec::with_capacity(req.joins.len());
    for raw in &req.joins {
        let Some((lhs, rhs)) = raw.split_once("==") else {
            return Err(IrError::usage(
                "invalid_join",
                format!("invalid `--join` syntax `{raw}`; expected `EntityA.field==EntityB.field`"),
            ));
        };
        let l = lhs.trim();
        let r = rhs.trim();
        if !l.contains('.') || !r.contains('.') {
            return Err(IrError::usage(
                "invalid_join",
                format!("`--join` sides must be `Entity.field`, got `{raw}`"),
            ));
        }
        join_pairs.push((l.to_owned(), r.to_owned()));
    }

    let mut corrs = Vec::with_capacity(req.correspondences.len());
    for c in &req.correspondences {
        corrs.push(resolve_correspondence_ir(ctx.ir, c)?);
    }

    let outcome = match assemble_snapshots(
        ctx.ir,
        &req.snapshots,
        &req.correspondences,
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
                    code: "cech_overlap_conflict".to_owned(),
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
            // 操作自然性チェック: correspondence の translate が参照する操作・写像の整合を確認
            if let Some(op_conflict) = check_translate_naturality(ctx.ir, &corrs) {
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
                            code: "operation_naturality_conflict".to_owned(),
                            title: op_conflict,
                            detail: WireJson::Obj(BTreeMap::new()),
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

            let (synth_ir, synth_snap) =
                build_assembled_ir(ctx.ir, &req.snapshots, &assembled_subjects);
            let eval_out = match evaluate_invariants(
                &synth_ir,
                &VerifyEvalOptions {
                    snapshot: Some(synth_snap),
                    ..Default::default()
                },
                Some(ctx.control),
            ) {
                Ok(out) => out,
                Err(EvalError::Interrupted { signal, detail }) => {
                    return finalize_interrupted(
                        ctx, "compose", canon, signal, detail, backends, inputs_doc,
                    );
                }
                Err(e) => return Err(eval_err_to_ir(e)),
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
                            code: "global_law_violated".to_owned(),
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
                        missing_slots,
                        detail,
                        locations,
                    } => {
                        if *code == UndeterminedCode::UnobservedDependency {
                            for k in missing_slots {
                                missing_keys.insert(k.clone());
                            }
                        } else {
                            return finalize_compose_undet(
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
                let has_explicit_missing = missing_keys.iter().any(|(_, sub, fld)| {
                    assembled_subjects
                        .get(sub)
                        .and_then(|asub| {
                            asub.members.iter().find_map(|(sid, oid)| {
                                ctx.ir
                                    .object_model
                                    .snapshots
                                    .get(sid)
                                    .and_then(|s| s.subjects.get(oid))
                                    .and_then(|o| o.fields.get(fld))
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
                    req.snapshots.first().map_or("", String::as_str),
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
                        findings: vec![Finding {
                            id: "f_asm_missing".to_owned(),
                            kind: FindingKind::UndeterminedReason,
                            severity: Severity::Blocking,
                            code: UndeterminedCode::UnobservedDependency.as_str().to_owned(),
                            title: "missing slot(s) in assembled snapshots".to_owned(),
                            detail: WireJson::Obj(BTreeMap::new()),
                            locations: Vec::new(),
                        }],
                        candidates: Vec::new(),
                        missing_slots: mslots,
                        next_actions: vec![NextAction::RunCommand {
                            command: "archsig plan-obs".to_owned(),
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
            let checks = vec![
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

            finalize_compute_outcome(
                ctx,
                cache_key,
                ComputeOutcomeArgs {
                    command: "compose",
                    canonical_args: canon,
                    verdict: Verdict::Established,
                    interrupt_kind: None,
                    summary: format!(
                        "assembled {} equivalence class(es) across {} snapshot(s); {verified_count} global law(s) verified",
                        equivalence_classes.len(),
                        req.snapshots.len()
                    ),
                    findings: Vec::new(),
                    candidates: vec![CandidateEntry {
                        index: 0,
                        kind: "assembled_model".to_owned(),
                        label: format!(
                            "{} merged object(s) across {} snapshots",
                            assembled_subjects.len(),
                            req.snapshots.len()
                        ),
                        cost: None,
                        payload: candidate_payload,
                    }],
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    backends_used: backends,
                    applicability_satisfied: true,
                    bounded: true,
                    vacuously_true_empty_fiber: false,
                    reevaluation_verified: true,
                    caveat:
                        "inclusion, restriction, and global laws verified on assembled snapshot"
                            .to_owned(),
                    applicability_checks: checks,
                    certificates: certs,
                    reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
                    inputs_doc,
                },
            )
        }
    }
}

fn check_translate_naturality(
    ir: &UnifiedIr,
    corrs: &[&archsig_ir::model::IrCorrespondence],
) -> Option<String> {
    let all_ops: BTreeSet<&str> = ir
        .operation_system
        .operations
        .values()
        .map(|o| o.name.as_str())
        .collect();
    for c in corrs {
        for cl in &c.raw_ast.clauses {
            if let CorrClause::Translate {
                from_op, to_ops, ..
            } = cl
            {
                if !all_ops.contains(from_op.as_str()) {
                    return Some(format!(
                        "correspondence `{}` translate references unknown operation `{from_op}`",
                        c.qname
                    ));
                }
                for target in to_ops {
                    if !all_ops.contains(target.as_str()) {
                        return Some(format!(
                            "correspondence `{}` translate targets unknown operation `{target}`",
                            c.qname
                        ));
                    }
                }
            }
        }
    }
    None
}

fn build_assembled_ir(
    ir: &UnifiedIr,
    snap_ids: &[String],
    assembled_subjects: &BTreeMap<String, AssembledSubject>,
) -> (UnifiedIr, String) {
    let mut out = ir.clone();
    let synth_id = "__assembled".to_owned();
    let mut using_schemas = Vec::new();
    for sid in snap_ids {
        if let Some(snap) = ir.object_model.snapshots.get(sid) {
            for s in &snap.using_schemas {
                if !using_schemas.contains(s) {
                    using_schemas.push(s.clone());
                }
            }
        }
    }

    let mut subjects = BTreeMap::new();
    for (rep, asub) in assembled_subjects {
        let mut type_qname = String::new();
        let mut provenance = ProvenanceRef {
            origin_id: "assembled".to_owned(),
            origin_mode: OriginMode::Observed,
            origin_kind: OriginKind::StaticAnalysis,
            anchor_path: None,
            byte_span: None,
            line_start: None,
            line_end: None,
        };
        let mut fields = BTreeMap::new();

        for (sid, oid) in &asub.members {
            let Some(orig_subj) = ir
                .object_model
                .snapshots
                .get(sid)
                .and_then(|s| s.subjects.get(oid))
            else {
                continue;
            };
            if type_qname.is_empty() {
                type_qname = orig_subj.type_qname.clone();
                provenance = orig_subj.provenance.clone();
            }
            for (fname, fstate) in &orig_subj.fields {
                if !fields.contains_key(fname) {
                    let eff = if let Some(val) = asub.fields.get(fname) {
                        FieldState::Known {
                            ty: match fstate {
                                FieldState::Known { ty, .. } | FieldState::Missing { ty } => {
                                    ty.clone()
                                }
                            },
                            value: val.clone(),
                            provenance: match fstate {
                                FieldState::Known { provenance, .. } => provenance.clone(),
                                FieldState::Missing { .. } => orig_subj.provenance.clone(),
                            },
                        }
                    } else {
                        fstate.clone()
                    };
                    fields.insert(fname.clone(), eff);
                }
            }
        }

        // Entity schema の他フィールドも欠測として補完し評価時の未観測追跡を維持する
        if let Some(ent) = ir.object_model.entities.get(&type_qname) {
            for fdecl in &ent.fields {
                fields
                    .entry(fdecl.name.clone())
                    .or_insert_with(|| FieldState::Missing {
                        ty: fdecl.ty.clone(),
                    });
            }
        }

        subjects.insert(
            rep.clone(),
            IrSubject {
                id: rep.clone(),
                type_qname,
                is_arrow: false,
                owned_by: None,
                children: BTreeSet::new(),
                arrow_endpoints: None,
                provenance,
                fields,
                missing_map_keys: BTreeMap::new(),
            },
        );
    }

    out.object_model.snapshots.insert(
        synth_id.clone(),
        IrSnapshot {
            id: synth_id.clone(),
            mode: OriginMode::Observed,
            extends: None,
            provenance: ProvenanceRef {
                origin_id: "assembled".to_owned(),
                origin_mode: OriginMode::Observed,
                origin_kind: OriginKind::StaticAnalysis,
                anchor_path: None,
                byte_span: None,
                line_start: None,
                line_end: None,
            },
            using_schemas,
            subjects,
        },
    );
    (out, synth_id)
}

fn map_assembled_missing(
    ir: &UnifiedIr,
    assembled_subjects: &BTreeMap<String, AssembledSubject>,
    missing_keys: &BTreeSet<SlotKey>,
) -> BTreeSet<SlotKey> {
    let mut out = BTreeSet::new();
    for (_, sub, fld) in missing_keys {
        if let Some(asub) = assembled_subjects.get(sub) {
            for (sid, oid) in &asub.members {
                if let Some(s) = ir.object_model.snapshots.get(sid)
                    && let Some(subj) = s.subjects.get(oid)
                    && subj.fields.get(fld).is_some_and(FieldState::is_missing)
                {
                    out.insert((sid.clone(), oid.clone(), fld.clone()));
                }
            }
            if out.iter().all(|(_, _, f)| f != fld)
                && let Some((sid, oid)) = asub.members.first()
            {
                out.insert((sid.clone(), oid.clone(), fld.clone()));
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
