//! `compose --merge`（モード 2 ディスパッチャ＋2 本 PR 合流: `diagram` + 再評価検算）。

use crate::compose::{
    ComposeRequest, ComposeUndetArgs, ShigureComposeArgs, extend_inv_params,
    finalize_compose_undet, handle_compose_shigure_outcome,
};
use crate::poly_lower::{
    detect_coeff_domain, provenance_to_source_ref, scalar_from_typed_ir_value,
};
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, build_shigure_provenance, eval_err_to_ir,
    finalize_compute_outcome, finalize_interrupted, handle_eval_err_or_undet,
    make_undetermined_finding, run_shigure_guarded, run_shigure_validated,
    slot_keys_to_missing_slots,
};
use archsig_eval::verify_eval::resolve_target_snapshot;
use archsig_eval::{
    EvalError, InvariantStatus, SlotKey, VerifyEvalOptions, evaluate_invariants, format_ir_value,
    values_equal,
};
use archsig_ir::store::{CommandCacheKey, HandleRef, load_handle_checked};
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, FieldState, Finding, FindingCode, FindingKind,
    InvariantRole, IrError, IrResult, IrSnapshot, IrValue, NextAction, ProofScopeKind,
    ResponseEnvelope, Severity, SnapshotOverlay, UndeterminedCode, UnifiedIr, Verdict, WireJson,
    encode_ir_value, extract_overlay_from_handle,
};
use archsig_shigure::ir::change::{ChangeSpec, EditableTarget, ParamDecl};
use archsig_shigure::ir::diagram::{
    CheckedDiagramTask, DiagramEdge, DiagramRelation, DiagramSpec, DiagramVertex,
};
use archsig_shigure::ir::morphism::{MorphismDirection, StateMorphism};
use archsig_shigure::ir::presentation::{
    CoordDecl, ObservationDecl, OperationDecl, PhaseDecl, Presentation, SortDecl, StateComparison,
    TranslatedStep, TranslatedWord, WordTranslation,
};
use archsig_shigure::ir::provenance::MathClause;
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr};
use archsig_shigure::solve_diagram_task;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) fn run_merge_with_preloaded(
    ctx: &CompileCtx<'_>,
    canon: &str,
    cache_key: Option<&CommandCacheKey>,
    req: &ComposeRequest,
    preloaded: Option<(Vec<SnapshotOverlay>, String)>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let ComposeRequest::Merge {
        handles,
        exposes,
        correspondences,
        snapshots: _,
        change: _,
        law_module,
    } = req
    else {
        return Err(IrError::usage(
            "invalid_mode",
            "expected Merge compose mode",
        ));
    };
    if let Some(lm) = law_module.as_deref() {
        if handles.is_empty() {
            return Err(IrError::usage(
                "conflicting_flags",
                "`--law-module` on `archsig compose --merge` requires PR handles",
            ));
        }
        crate::shigure_bridge::validate_law_module_exists(ctx.ir, lm)
            .map_err(|e| IrError::invalid("unknown_law_module", e.message))?;
    }
    if handles.len() >= 3 {
        return crate::compose::merge_multi::run_merge_triple_lift_with_preloaded(
            ctx, canon, cache_key, req, preloaded,
        );
    }
    if handles.is_empty() && exposes.len() >= 3 {
        return crate::compose::merge_multi::run_merge_nonabelian_overlap(
            ctx, canon, cache_key, req,
        );
    }
    if handles.is_empty()
        && exposes.len() < 3
        && crate::compose::holonomy_lift::has_symmetry_correspondences(ctx, correspondences)?
    {
        return crate::compose::holonomy_lift::run_compose_holonomy_symmetry(
            ctx, canon, cache_key, req,
        );
    }
    if handles.len() != 2 {
        return Err(IrError::usage(
            "invalid_merge_args",
            "`compose --merge` requires 2 handles, 3+ handles, or 3+ `--expose` patches",
        ));
    }
    run_merge_two_diagram(ctx, canon, cache_key, req, preloaded)
}

pub(crate) fn load_overlays_from_handles(
    ctx: &CompileCtx<'_>,
    handles: &[String],
) -> IrResult<(Vec<SnapshotOverlay>, String)> {
    let sd = ctx.state_dir.ok_or_else(|| {
        IrError::usage(
            "missing_state_dir",
            "`compose --merge <handles>` requires `.archsig` state directory",
        )
    })?;
    let mut overlays = Vec::with_capacity(handles.len());
    for raw in handles {
        let href = HandleRef::parse(raw)?;
        let loaded = load_handle_checked(sd, &href, &ctx.ir.ir_digest)?;
        let extracted = archsig_ir::extract_handle_assignments(&loaded, &href)?;
        if !extracted.has_assignments_field || extracted.candidate_kind == "pareto_point" {
            return Err(IrError::invalid(
                "empty_candidate",
                format!(
                    "handle `{raw}` (kind `{}`) has no concrete field assignments to merge",
                    extracted.candidate_kind
                ),
            ));
        }
        let ov = extract_overlay_from_handle(&loaded, &href)?;
        overlays.push(ov);
    }
    let mut snap_ids = BTreeSet::new();
    for ov in &overlays {
        if let Some(sid) = &ov.snapshot_id {
            snap_ids.insert(sid.as_str());
        }
    }
    let resolved_snap = if snap_ids.len() > 1 {
        return Err(IrError::usage(
            "snapshot_mismatch",
            "merged PR handles reference distinct base snapshots",
        ));
    } else if let Some(&sid) = snap_ids.iter().next() {
        resolve_target_snapshot(ctx.ir, Some(sid)).map_err(eval_err_to_ir)?
    } else {
        resolve_target_snapshot(ctx.ir, None).map_err(eval_err_to_ir)?
    };
    Ok((overlays, resolved_snap))
}

fn run_merge_two_diagram(
    ctx: &CompileCtx<'_>,
    canon: &str,
    cache_key: Option<&CommandCacheKey>,
    req: &ComposeRequest,
    preloaded: Option<(Vec<SnapshotOverlay>, String)>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let ComposeRequest::Merge {
        handles,
        snapshots,
        law_module,
        ..
    } = req
    else {
        return Err(IrError::usage(
            "invalid_mode",
            "expected Merge compose mode",
        ));
    };
    let mut backends = vec![BackendKind::Localize];
    let mut inputs_pairs = vec![
        ("mode", WireJson::Str("merge_diagram".to_owned())),
        (
            "handles",
            WireJson::Arr(handles.iter().cloned().map(WireJson::Str).collect()),
        ),
    ];
    if let Some(lm) = law_module {
        inputs_pairs.push(("law_module", WireJson::Str(lm.clone())));
    }
    let inputs_doc = WireJson::obj(inputs_pairs);
    let (mut overlays, auto_snap) = match preloaded {
        Some(v) => v,
        None => load_overlays_from_handles(ctx, handles)?,
    };
    let snap_id = if let Some(explicit) = snapshots.first() {
        resolve_target_snapshot(ctx.ir, Some(explicit)).map_err(eval_err_to_ir)?
    } else {
        auto_snap
    };
    let snap = &ctx.ir.object_model.snapshots[&snap_id];
    let ov_b = overlays
        .pop()
        .ok_or_else(|| IrError::usage("invalid_merge_args", "expected 2 PR handles"))?;
    let ov_a = overlays
        .pop()
        .ok_or_else(|| IrError::usage("invalid_merge_args", "expected 2 PR handles"))?;

    // 合流スロットの観測性・競合検査
    let mut all_slots: BTreeSet<(String, String)> = BTreeSet::new();
    all_slots.extend(ov_a.override_keys().cloned());
    all_slots.extend(ov_b.override_keys().cloned());

    let mut missing_keys: BTreeSet<SlotKey> = BTreeSet::new();
    let mut conflicts = Vec::new();
    let mut merged_overrides = BTreeMap::new();

    for key @ (sid, fld) in &all_slots {
        let base_val = match snap.subjects.get(sid).and_then(|s| s.fields.get(fld)) {
            Some(FieldState::Missing { .. }) => {
                missing_keys.insert(SlotKey::new(&snap_id, sid, fld));
                continue;
            }
            Some(FieldState::Known { value, .. }) => value.resolve_self_snap(&snap_id).into_owned(),
            None => continue,
        };
        let va = match ov_a.get_override_key(key) {
            Some(archsig_ir::OverlayEntry::Missing) => {
                missing_keys.insert(SlotKey::new(&snap_id, sid, fld));
                continue;
            }
            Some(archsig_ir::OverlayEntry::Known(v)) => Some(v.resolve_self_snap(&snap_id)),
            None => None,
        };
        let vb = match ov_b.get_override_key(key) {
            Some(archsig_ir::OverlayEntry::Missing) => {
                missing_keys.insert(SlotKey::new(&snap_id, sid, fld));
                continue;
            }
            Some(archsig_ir::OverlayEntry::Known(v)) => Some(v.resolve_self_snap(&snap_id)),
            None => None,
        };
        match (va, vb) {
            (Some(a), Some(b)) => {
                let a_changed = !values_equal(&a, &base_val);
                let b_changed = !values_equal(&b, &base_val);
                if a_changed && b_changed && !values_equal(&a, &b) {
                    conflicts.push(format!(
                        "slot `{sid}.{fld}` modified differently by PR A ({}) and PR B ({})",
                        format_ir_value(&a),
                        format_ir_value(&b)
                    ));
                } else if a_changed {
                    merged_overrides.insert(key.clone(), a.into_owned());
                } else {
                    merged_overrides.insert(key.clone(), b.into_owned());
                }
            }
            (Some(a), None) => {
                merged_overrides.insert(key.clone(), a.into_owned());
            }
            (None, Some(b)) => {
                merged_overrides.insert(key.clone(), b.into_owned());
            }
            (None, None) => {}
        }
    }

    if !missing_keys.is_empty() {
        let mslots = slot_keys_to_missing_slots(ctx.ir, &snap_id, &missing_keys);
        return finalize_compute_outcome(
            ctx,
            cache_key,
            ComputeOutcomeArgs {
                command: "compose",
                canonical_args: canon,
                verdict: Verdict::Undetermined,
                interrupt_kind: None,
                summary: "PR merge depends on missing base snapshot slot(s)".to_owned(),
                findings: vec![make_undetermined_finding(
                    "f_merge_missing",
                    UndeterminedCode::UnobservedDependency,
                    "base snapshot missing slot(s) prevent deterministic merge",
                    "PR merge depends on missing base snapshot slot(s)",
                    &mslots,
                )],
                candidates: Vec::new(),
                missing_slots: mslots,
                next_actions: vec![NextAction::RunCommand {
                    command: "archsig plan-obs --from <handle>".to_owned(),
                    reason: "observe missing slots before merging PR handles".to_owned(),
                }],
                scope_kind: ProofScopeKind::PartialEvaluation,
                backends_used: backends,
                applicability_satisfied: false,
                bounded: true,
                vacuously_true_empty_fiber: false,
                reevaluation_verified: false,
                caveat: "unobserved slot in PR merge base state".to_owned(),
                applicability_checks: Vec::new(),
                certificates: BTreeMap::new(),
                reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
                inputs_doc,
            },
        );
    }

    if !conflicts.is_empty() {
        return finalize_merge_refuted(
            ctx,
            MergeRefutedArgs {
                cache_key,
                canon,
                backends,
                code: archsig_ir::DomainFindingCode::MergeSlotConflict,
                messages: conflicts,
                diagram_wire: WireJson::Obj(Default::default()),
                inputs_doc,
            },
        );
    }

    // 数値図式モデルを構成可能なら shigure `diagram` タスクで可換合流を証明する
    let mut diagram_cert: Option<WireJson> = None;
    let req_invs: Vec<_> = ctx
        .ir
        .constraint_system
        .invariants
        .values()
        .filter(|i| {
            i.role == InvariantRole::Required
                && law_module.as_deref().is_none_or(|lm| i.module == lm)
        })
        .collect();
    let inv_exprs: Vec<_> = req_invs.iter().map(|i| &i.body).collect();
    let mut inv_params = Vec::new();
    extend_inv_params(&req_invs, &mut inv_params);
    let inferred_dom = if inv_exprs.is_empty() {
        CoeffDomain::Q
    } else {
        match detect_coeff_domain(&inv_exprs, &inv_params, ctx.ir) {
            Ok(d) => d,
            Err(e) => {
                return finalize_compose_undet(
                    ctx,
                    ComposeUndetArgs {
                        canon,
                        cache_key,
                        backends,
                        scope_kind: ProofScopeKind::ExactAlgebraicModel,
                        code: UndeterminedCode::UnsupportedCoeffRing,
                        detail: e.message(),
                        locations: Vec::new(),
                        next_actions: Vec::new(),
                        inputs_doc,
                    },
                );
            }
        }
    };

    if let Some(diag_spec) = try_build_merge_diagram_spec(
        ctx.ir,
        snap,
        &inferred_dom,
        &all_slots,
        &ov_a,
        &ov_b,
        &merged_overrides,
    ) {
        backends.push(BackendKind::Diagram);
        match run_shigure_validated(ctx.ir, ctx.control, "diagram_validation", || {
            CheckedDiagramTask::validate(diag_spec)
        }) {
            Ok(checked) => {
                let sh_out =
                    run_shigure_guarded(ctx.ir, ctx.control, || solve_diagram_task(&checked));
                match sh_out {
                    Ok(out) => {
                        if let archsig_shigure::ir::result::Verdict::Undetermined(
                            archsig_shigure::ir::result::SilenceReason::QuotientIdealOutOfScope {
                                detail,
                            },
                        ) = &out.verdict
                        {
                            return finalize_compose_undet(
                                ctx,
                                ComposeUndetArgs {
                                    canon,
                                    cache_key,
                                    backends,
                                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                                    code: UndeterminedCode::QuotientIdealOutOfScope,
                                    detail: detail.clone(),
                                    locations: Vec::new(),
                                    next_actions: Vec::new(),
                                    inputs_doc,
                                },
                            );
                        }
                        if matches!(
                            out.verdict,
                            archsig_shigure::ir::result::Verdict::Undetermined(_)
                        ) {
                            return handle_compose_shigure_outcome(
                                ctx,
                                ShigureComposeArgs {
                                    canon,
                                    cache_key,
                                    backends,
                                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                                    summary: String::new(),
                                    candidates: Vec::new(),
                                    findings: Vec::new(),
                                    next_actions: Vec::new(),
                                    extra_certs: BTreeMap::new(),
                                    inputs_doc,
                                    snap_id: Some(&snap_id),
                                    bounded: true,
                                    reevaluation_verified: false,
                                },
                                &out,
                            );
                        }
                        if matches!(out.verdict, archsig_shigure::ir::result::Verdict::Refuted) {
                            let ver = out.empty_witness.as_ref().is_some_and(|w| w.verified);
                            let reason_msg = format!("diagram merge refuted (verified={ver})");
                            return finalize_merge_refuted(
                                ctx,
                                MergeRefutedArgs {
                                    cache_key,
                                    canon,
                                    backends,
                                    code:
                                        archsig_ir::DomainFindingCode::DiagramCommutativityRefuted,
                                    messages: vec![reason_msg],
                                    diagram_wire: out.to_json(),
                                    inputs_doc,
                                },
                            );
                        }
                        diagram_cert = Some(out.to_json());
                    }
                    Err(e) => {
                        return handle_eval_err_or_undet(
                            ctx, "compose", canon, backends, inputs_doc, e,
                        );
                    }
                }
            }
            Err(EvalError::Invalid(ve)) => {
                return finalize_compose_undet(
                    ctx,
                    ComposeUndetArgs {
                        canon,
                        cache_key,
                        backends,
                        scope_kind: ProofScopeKind::ExactAlgebraicModel,
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        detail: format!("diagram validation failed: {ve}"),
                        locations: Vec::new(),
                        next_actions: Vec::new(),
                        inputs_doc,
                    },
                );
            }
            Err(e) => {
                return handle_eval_err_or_undet(ctx, "compose", canon, backends, inputs_doc, e);
            }
        }
    }

    // 合流オーバーレイ上で全 required invariant を独立再評価検算
    match reevaluate_merged_overlay(
        ctx,
        MergedReevalArgs {
            cache_key,
            canon,
            backends: backends.clone(),
            snap_id: &snap_id,
            merged_overrides: &merged_overrides,
            law_module: law_module.as_deref(),
            missing_finding_id: "f_merge_reeval_missing",
            inputs_doc: inputs_doc.clone(),
        },
    )? {
        MergedReevalOutcome::Established => {}
        MergedReevalOutcome::Refuted(inv_refuted) => {
            return finalize_merge_refuted(
                ctx,
                MergeRefutedArgs {
                    cache_key,
                    canon,
                    backends,
                    code: archsig_ir::DomainFindingCode::MergedInvariantViolated,
                    messages: inv_refuted,
                    diagram_wire: diagram_cert.unwrap_or_else(|| WireJson::Obj(Default::default())),
                    inputs_doc,
                },
            );
        }
        MergedReevalOutcome::Returned(out) => return Ok(out),
    }

    let assign_wire: Vec<WireJson> = merged_overrides
        .iter()
        .map(|((sub, fld), val)| {
            WireJson::obj([
                ("subject", WireJson::Str(sub.clone())),
                ("field", WireJson::Str(fld.clone())),
                ("value", encode_ir_value(val)),
            ])
        })
        .collect();
    let payload = WireJson::obj([
        ("snapshot", WireJson::Str(snap_id.clone())),
        ("assignments", WireJson::Arr(assign_wire)),
    ]);

    let mut certs = BTreeMap::new();
    let has_diagram = diagram_cert.is_some();
    if let Some(dc) = diagram_cert {
        certs.insert("diagram".to_owned(), dc);
    }
    certs.insert("merged_overlay".to_owned(), payload.clone());

    let caveat = if has_diagram {
        "commuting diagram and independent merged invariant re-evaluation verified".to_owned()
    } else {
        "independent merged invariant re-evaluation verified".to_owned()
    };

    finalize_compute_outcome(
        ctx,
        cache_key,
        ComputeOutcomeArgs {
            command: "compose",
            canonical_args: canon,
            verdict: Verdict::Established,
            interrupt_kind: None,
            summary: format!(
                "merged 2 PR handles on snapshot `{snap_id}` ({} updated slot(s); all invariants verified)",
                merged_overrides.len()
            ),
            findings: Vec::new(),
            candidates: vec![CandidateEntry {
                index: 0,
                kind: "merged_change".to_owned(),
                label: format!("{} merged slot assignment(s)", merged_overrides.len()),
                cost: None,
                payload,
            }],
            missing_slots: Vec::new(),
            next_actions: Vec::new(),
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: backends,
            applicability_satisfied: true,
            bounded: true,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: true,
            caveat,
            applicability_checks: Vec::new(),
            certificates: certs,
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
            inputs_doc,
        },
    )
}

struct MergeRefutedArgs<'a> {
    cache_key: Option<&'a CommandCacheKey>,
    canon: &'a str,
    backends: Vec<BackendKind>,
    code: archsig_ir::DomainFindingCode,
    messages: Vec<String>,
    diagram_wire: WireJson,
    inputs_doc: WireJson,
}

fn finalize_merge_refuted(
    ctx: &CompileCtx<'_>,
    args: MergeRefutedArgs<'_>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let MergeRefutedArgs {
        cache_key,
        canon,
        backends,
        code,
        messages,
        diagram_wire,
        inputs_doc,
    } = args;
    let findings = messages
        .iter()
        .enumerate()
        .map(|(i, m)| Finding {
            id: format!("f_merge_ref_{i}"),
            kind: FindingKind::Obstruction,
            severity: Severity::Blocking,
            code: FindingCode::Domain(code),
            title: m.clone(),
            detail: WireJson::obj([("detail", WireJson::Str(m.clone()))]),
            locations: Vec::new(),
        })
        .collect();
    let mut certs = BTreeMap::new();
    certs.insert(
        "empty_witness".to_owned(),
        WireJson::obj([
            ("kind", WireJson::Str(code.as_str().to_owned())),
            (
                "conflicts",
                WireJson::Arr(messages.iter().cloned().map(WireJson::Str).collect()),
            ),
        ]),
    );
    certs.insert("diagram".to_owned(), diagram_wire);
    finalize_compute_outcome(
        ctx,
        cache_key,
        ComputeOutcomeArgs {
            command: "compose",
            canonical_args: canon,
            verdict: Verdict::Refuted,
            interrupt_kind: None,
            summary: messages
                .first()
                .cloned()
                .unwrap_or_else(|| code.as_str().to_owned()),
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
            caveat: "PR merge conflict or post-merge invariant violation".to_owned(),
            applicability_checks: Vec::new(),
            certificates: certs,
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
            inputs_doc,
        },
    )
}

fn try_build_merge_diagram_spec(
    ir: &UnifiedIr,
    snap: &IrSnapshot,
    domain: &CoeffDomain,
    slots: &BTreeSet<(String, String)>,
    ov_a: &SnapshotOverlay,
    ov_b: &SnapshotOverlay,
    merged: &BTreeMap<(String, String), IrValue>,
) -> Option<DiagramSpec> {
    if slots.is_empty() {
        return None;
    }
    let prov = build_shigure_provenance(ir, vec![MathClause::G140F1]);
    if prov.origins.is_empty() {
        return None;
    }
    let sref = prov.origins.first().cloned();

    let mut coords = Vec::new();
    let mut id_map = BTreeMap::new();
    let mut delta_a = BTreeMap::new();
    let mut delta_b = BTreeMap::new();
    let mut delta_m = BTreeMap::new();
    let mut obs_base = Vec::new();
    let mut obs_a = Vec::new();
    let mut obs_b = Vec::new();
    let mut obs_m = Vec::new();

    for (idx, key @ (sid, fld)) in slots.iter().enumerate() {
        let cname = format!("c{idx}");
        let subj = snap.subjects.get(sid)?;
        let FieldState::Known {
            value: base_val,
            ty,
            ..
        } = subj.fields.get(fld)?
        else {
            return None;
        };
        let base_lit = scalar_from_typed_ir_value(base_val, ty, domain)?;
        let va = ov_a
            .get_override_key(key)
            .and_then(archsig_ir::OverlayEntry::as_known)
            .unwrap_or(base_val);
        let vb = ov_b
            .get_override_key(key)
            .and_then(archsig_ir::OverlayEntry::as_known)
            .unwrap_or(base_val);
        let vm = merged.get(key).unwrap_or(base_val);
        let lit_a = scalar_from_typed_ir_value(va, ty, domain)?;
        let lit_b = scalar_from_typed_ir_value(vb, ty, domain)?;
        let lit_m = scalar_from_typed_ir_value(vm, ty, domain)?;

        let da = PolyExpr::Const(lit_a.clone()) - PolyExpr::Const(base_lit.clone());
        let db = PolyExpr::Const(lit_b.clone()) - PolyExpr::Const(base_lit.clone());
        let dm = PolyExpr::Const(lit_m.clone()) - PolyExpr::Const(base_lit);
        let dm_a = PolyExpr::Const(lit_m.clone()) - PolyExpr::Const(lit_a);
        let dm_b = PolyExpr::Const(lit_m) - PolyExpr::Const(lit_b);
        delta_a.insert(cname.clone(), PolyExpr::state(&cname) - da.clone());
        delta_b.insert(cname.clone(), PolyExpr::state(&cname) - db.clone());
        delta_m.insert(
            cname.clone(),
            (
                PolyExpr::state(&cname) - dm_a,
                PolyExpr::state(&cname) - dm_b,
            ),
        );

        coords.push(CoordDecl::symbolic(&cname, "D"));
        id_map.insert(cname.clone(), PolyExpr::state(&cname));
        obs_base.push(PolyExpr::state(&cname));
        obs_a.push(PolyExpr::state(&cname) - da);
        obs_b.push(PolyExpr::state(&cname) - db);
        obs_m.push(PolyExpr::state(&cname) - dm);
    }

    let make_pres = |name: &str, obs_comps: Vec<PolyExpr>| Presentation {
        name: name.to_owned(),
        coeff_domain: domain.clone(),
        sorts: vec![SortDecl {
            name: "D".to_owned(),
            rank: 1,
            coeff_domain: domain.clone(),
            provenance: sref.clone(),
        }],
        phases: vec![PhaseDecl {
            name: "S".to_owned(),
            coords: coords.clone(),
            state_laws: Vec::new(),
            provenance: None,
        }],
        operations: vec![OperationDecl {
            name: "noop".to_owned(),
            source_phase: "S".to_owned(),
            target_phase: "S".to_owned(),
            args: Vec::new(),
            domain_laws: Vec::new(),
            updates: id_map.clone(),
            provenance: None,
        }],
        observations: vec![ObservationDecl {
            name: "obs".to_owned(),
            phase: "S".to_owned(),
            components: obs_comps,
            provenance: None,
        }],
        provenance: prov.clone(),
    };

    let ma_map: BTreeMap<String, PolyExpr> = delta_m
        .iter()
        .map(|(k, (ea, _))| (k.clone(), ea.clone()))
        .collect();
    let mb_map: BTreeMap<String, PolyExpr> = delta_m
        .iter()
        .map(|(k, (_, eb))| (k.clone(), eb.clone()))
        .collect();

    let make_edge =
        |name: &str, src_v: &str, tgt_v: &str, m_src: &str, m_tgt: &str, map, fixed| DiagramEdge {
            name: name.to_owned(),
            source: src_v.to_owned(),
            target: tgt_v.to_owned(),
            morphism: StateMorphism {
                source: m_src.to_owned(),
                target: m_tgt.to_owned(),
                state_comparisons: vec![StateComparison {
                    after_phase: "S".to_owned(),
                    before_phase: "S".to_owned(),
                    map,
                    provenance: None,
                }],
                word_translation: WordTranslation {
                    entries: vec![TranslatedWord {
                        after_operation: "noop".to_owned(),
                        steps: vec![TranslatedStep {
                            before_operation: "noop".to_owned(),
                            arg_exprs: Vec::new(),
                        }],
                        provenance: None,
                    }],
                },
                provenance: None,
            },
            is_fixed: fixed,
            provenance: None,
        };

    let _ = &provenance_to_source_ref;

    Some(DiagramSpec {
        name: "pr_merge_square".to_owned(),
        direction: MorphismDirection::TimeOrder,
        vertices: vec![
            DiagramVertex {
                name: "base".to_owned(),
                presentation: make_pres("P_base", obs_base),
                is_fixed: true,
                provenance: sref.clone(),
            },
            DiagramVertex {
                name: "pr_a".to_owned(),
                presentation: make_pres("P_a", obs_a),
                is_fixed: true,
                provenance: sref.clone(),
            },
            DiagramVertex {
                name: "pr_b".to_owned(),
                presentation: make_pres("P_b", obs_b),
                is_fixed: true,
                provenance: sref.clone(),
            },
            DiagramVertex {
                name: "merged".to_owned(),
                presentation: make_pres("P_merged", obs_m),
                is_fixed: false,
                provenance: sref,
            },
        ],
        edges: vec![
            make_edge("ea", "base", "pr_a", "P_a", "P_base", delta_a, true),
            make_edge("eb", "base", "pr_b", "P_b", "P_base", delta_b, true),
            make_edge("ma", "pr_a", "merged", "P_merged", "P_a", ma_map, false),
            make_edge("mb", "pr_b", "merged", "P_merged", "P_b", mb_map, false),
        ],
        relations: vec![DiagramRelation {
            name: "commute".to_owned(),
            lhs: vec!["ea".to_owned(), "ma".to_owned()],
            rhs: vec!["eb".to_owned(), "mb".to_owned()],
            provenance: None,
        }],
        change_spec: ChangeSpec {
            name: "merge_H".to_owned(),
            coeff_domain: domain.clone(),
            parameters: vec![ParamDecl {
                name: "_k".to_owned(),
                coeff_domain: domain.clone(),
                provenance: None,
            }],
            fixed: Vec::new(),
            editable: vec![EditableTarget::StateComparisonExpr {
                after_phase: "S".to_owned(),
            }],
            provenance: prov.clone(),
        },
        eval_condition: None,
        edge_eval_conditions: BTreeMap::new(),
        provenance: prov,
    })
}

pub(crate) struct MergedReevalArgs<'a> {
    pub(crate) cache_key: Option<&'a CommandCacheKey>,
    pub(crate) canon: &'a str,
    pub(crate) backends: Vec<BackendKind>,
    pub(crate) snap_id: &'a str,
    pub(crate) merged_overrides: &'a BTreeMap<(String, String), IrValue>,
    pub(crate) law_module: Option<&'a str>,
    pub(crate) missing_finding_id: &'a str,
    pub(crate) inputs_doc: WireJson,
}

pub(crate) enum MergedReevalOutcome {
    Established,
    Refuted(Vec<String>),
    Returned((ResponseEnvelope, EvidenceDoc)),
}

/// 合流後の具体オーバーレイ上で全対象不変条件を独立再評価する。
/// `Undetermined` が先に出現しても全不変条件を走査し、確定反例（`Refuted`）が存在すれば
/// `Undetermined` で隠蔽せず `MergedReevalOutcome::Refuted` を優先して返す。
pub(crate) fn reevaluate_merged_overlay(
    ctx: &CompileCtx<'_>,
    args: MergedReevalArgs<'_>,
) -> IrResult<MergedReevalOutcome> {
    let targets = if let Some(lm) = args.law_module {
        let resolved = crate::shigure_bridge::resolve_law_module_targets(ctx.ir, lm, &[])?;
        if resolved.is_empty() {
            return Ok(MergedReevalOutcome::Established);
        }
        resolved
    } else {
        Vec::new()
    };
    let mut merged_overlay = SnapshotOverlay::for_snapshot(args.snap_id.to_owned());
    for (k, v) in args.merged_overrides {
        merged_overlay.insert_known(k.clone(), v.clone());
    }
    let eval_opts = VerifyEvalOptions {
        snapshot: Some(args.snap_id.to_owned()),
        targets,
        overlay: Some(merged_overlay),
        ..Default::default()
    };
    let eval_out = match evaluate_invariants(ctx.ir, &eval_opts, Some(ctx.control)) {
        Ok(o) => o,
        Err(EvalError::Interrupted { signal, detail }) => {
            let out = finalize_interrupted(
                ctx,
                "compose",
                args.canon,
                signal,
                detail,
                args.backends,
                args.inputs_doc,
            )?;
            return Ok(MergedReevalOutcome::Returned(out));
        }
        Err(e) => return Err(eval_err_to_ir(e)),
    };

    let mut inv_refuted = Vec::new();
    let mut all_missing_slots: BTreeSet<SlotKey> = BTreeSet::new();
    let mut first_other_undet: Option<(
        UndeterminedCode,
        String,
        Vec<archsig_ir::SourceLocation>,
        Option<archsig_ir::ResourceLimitInfo>,
    )> = None;

    for inv in &eval_out {
        match &inv.status {
            InvariantStatus::Refuted { detail, .. } => {
                inv_refuted.push(format!("{}: {detail}", inv.qname));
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
                    for sk in missing_slots {
                        all_missing_slots.insert(sk.clone());
                    }
                } else if first_other_undet.is_none() {
                    first_other_undet =
                        Some((*code, detail.clone(), locations.clone(), limit_info.clone()));
                }
            }
            InvariantStatus::Established { .. } => {}
        }
    }

    if !inv_refuted.is_empty() {
        return Ok(MergedReevalOutcome::Refuted(inv_refuted));
    }

    if !all_missing_slots.is_empty() {
        let mslots = slot_keys_to_missing_slots(ctx.ir, args.snap_id, &all_missing_slots);
        let out = finalize_compute_outcome(
            ctx,
            args.cache_key,
            ComputeOutcomeArgs {
                command: "compose",
                canonical_args: args.canon,
                verdict: Verdict::Undetermined,
                interrupt_kind: None,
                summary: "merged invariant re-evaluation depends on missing slot(s)".to_owned(),
                findings: vec![make_undetermined_finding(
                    args.missing_finding_id,
                    UndeterminedCode::UnobservedDependency,
                    "missing slot(s) in merged invariant re-evaluation",
                    "merged invariant re-evaluation depends on missing slot(s)",
                    &mslots,
                )],
                candidates: Vec::new(),
                missing_slots: mslots,
                next_actions: vec![NextAction::RunCommand {
                    command: "archsig plan-obs --from <handle>".to_owned(),
                    reason: "observe missing slots for merged invariant check".to_owned(),
                }],
                scope_kind: ProofScopeKind::PartialEvaluation,
                backends_used: args.backends,
                applicability_satisfied: false,
                bounded: true,
                vacuously_true_empty_fiber: false,
                reevaluation_verified: false,
                caveat: "merged state re-evaluation encountered missing slot".to_owned(),
                applicability_checks: Vec::new(),
                certificates: BTreeMap::new(),
                reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
                inputs_doc: args.inputs_doc,
            },
        )?;
        return Ok(MergedReevalOutcome::Returned(out));
    }

    if let Some((code, detail, locations, limit_info)) = first_other_undet {
        let out = crate::compose::finalize_compose_undet_with_limit(
            ctx,
            ComposeUndetArgs {
                canon: args.canon,
                cache_key: args.cache_key,
                backends: args.backends,
                scope_kind: ProofScopeKind::PartialEvaluation,
                code,
                detail,
                locations,
                next_actions: Vec::new(),
                inputs_doc: args.inputs_doc,
            },
            limit_info,
        )?;
        return Ok(MergedReevalOutcome::Returned(out));
    }

    Ok(MergedReevalOutcome::Established)
}
