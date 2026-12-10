//! `verify` パス 4：`open_repair`（`--closed-scope --expose P1,P2,... --change C`：2 セル複体起動と応答封筒確定）。

use crate::poly_lower::detect_coeff_domain;
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, build_shigure_provenance, finalize_compute_outcome,
    finalize_interrupted, handle_eval_err_or_undet, map_silence_reason, run_shigure_guarded,
    run_shigure_validated, shigure_checks_to_ir,
};
use crate::verify::VerifyRequest;
use crate::verify::open_repair_complex::{ComplexBuildOutcome, build_closed_complex};
use archsig_eval::{SlotKey, slot_key_to_ir_type};
use archsig_ir::model::IrExpose;
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    ApplicabilityCheck, BackendKind, EvidenceDoc, ExprClass, Finding, FindingCode, FindingKind,
    InvariantRole,
    IrChange, IrChangeClause, IrError, IrInvariant, IrResult, MissingSlot, NextAction,
    ProofScopeKind, ResponseEnvelope, Severity, UndeterminedCode, UnifiedIr, Verdict, WireJson,
    provenance_to_location,
};
use archsig_shigure::ir::open_repair::{OpenRepairTaskSpec, validate_open_repair_task};
use archsig_shigure::ir::provenance::MathClause;
use archsig_shigure::ir::result::Verdict as ShVerdict;
use archsig_shigure::ir::term::CoeffDomain;
use archsig_shigure::solve_open_repair_task;
use std::collections::{BTreeMap, BTreeSet};

pub fn run_verify_open_repair(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    canonical_args: &str,
    cache_key: Option<&CommandCacheKey>,
    req: &VerifyRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    if req.exposes.is_empty() {
        return Err(IrError::usage(
            "missing_flag",
            "`--closed-scope` requires one or more `--expose <ExposeDecl>`",
        ));
    }
    let change_name = req.change.as_deref().ok_or_else(|| {
        IrError::usage(
            "missing_flag",
            "`--closed-scope` requires `--change <ChangeDecl>`",
        )
    })?;
    let ch = resolve_change(ctx.ir, change_name)?;

    // `exposed_fields` には確定公開の `reads_fields` のみを入れ、`optional_reads` は絶対に含めない。
    let mut exposes = Vec::with_capacity(req.exposes.len());
    let mut exposed_fields = BTreeSet::new();
    for en in &req.exposes {
        let ex = resolve_expose(ctx.ir, en)?;
        exposed_fields.extend(ex.reads_fields.iter().cloned());
        exposes.push(ex);
    }

    let invs = collect_target_invs(ctx.ir, &req.targets)?;

    if let Some(reason) = check_open_repair_applicability(&invs, &exposed_fields) {
        return finalize_inapplicable(ctx, snap_id, canonical_args, cache_key, ch, reason);
    }

    if let Some(reason) = check_change_cross_param_allow_fix(ch) {
        return finalize_inapplicable(ctx, snap_id, canonical_args, cache_key, ch, reason);
    }

    let domain = match infer_open_repair_domain(&exposes, ch, &invs, ctx.ir) {
        Ok(d) => d,
        Err(reason) => {
            return finalize_closed_scope_undet(
                ctx,
                snap_id,
                canonical_args,
                cache_key,
                ch,
                UndeterminedCode::UnsupportedCoeffRing,
                reason,
                "unsupported_coeff_ring",
                "closed-scope 2-cell complex requires field coefficients (Q or Fp)",
            );
        }
    };

    let ci = match build_closed_complex(ctx, snap_id, ch, &invs, &domain)? {
        ComplexBuildOutcome::Ready(ci) => ci,
        ComplexBuildOutcome::EmptyFiber => {
            return finalize_empty_fiber(ctx, snap_id, canonical_args, cache_key, ch);
        }
        ComplexBuildOutcome::Inapplicable(reason) => {
            return finalize_inapplicable(ctx, snap_id, canonical_args, cache_key, ch, reason);
        }
        ComplexBuildOutcome::UnsupportedRing(reason) => {
            return finalize_closed_scope_undet(
                ctx,
                snap_id,
                canonical_args,
                cache_key,
                ch,
                UndeterminedCode::UnsupportedCoeffRing,
                reason,
                "unsupported_coeff_ring",
                "closed-scope 2-cell complex requires field coefficients (Q or Fp)",
            );
        }
        ComplexBuildOutcome::Unobserved(missing_slots) => {
            return finalize_unobserved(
                ctx,
                snap_id,
                canonical_args,
                cache_key,
                ch,
                &missing_slots,
            );
        }
        ComplexBuildOutcome::Interrupted(signal, detail) => {
            return finalize_interrupted(
                ctx,
                "verify",
                canonical_args,
                signal,
                detail,
                vec![BackendKind::OpenRepair],
                WireJson::obj([("change", WireJson::Str(ch.qname.clone()))]),
            );
        }
        ComplexBuildOutcome::Undetermined(u) => {
            return crate::shigure_bridge::handle_eval_error(
                ctx,
                crate::shigure_bridge::EvalErrorHandleArgs {
                    command: "verify",
                    canonical_args,
                    cache_key,
                    snap_id: Some(snap_id),
                    backends_used: vec![BackendKind::OpenRepair],
                    inputs_doc: WireJson::obj([("change", WireJson::Str(ch.qname.clone()))]),
                },
                archsig_eval::EvalError::Undetermined {
                    code: u.code,
                    limit_info: u.limit_info,
                    detail: u.detail,
                    missing_slots: u.missing_slots,
                    guarded_operations: u.guarded_operations,
                },
            );
        }
    };

    let spec = OpenRepairTaskSpec {
        name: format!("closed_scope:{}", ch.qname),
        coeff_domain: domain,
        provenance: build_shigure_provenance(ctx.ir, vec![MathClause::AatCh11Thm11Dot24]),
        closed_impossibility: Some(ci),
        internal_replace: None,
        unobserved_slots: Vec::new(),
    };
    let inputs_doc = WireJson::obj([("change", WireJson::Str(ch.qname.clone()))]);
    let sh_out = match run_shigure_validated(ctx.ir, ctx.control, "open_repair_validation", || {
        validate_open_repair_task(spec)
    })
    .and_then(|checked| {
        run_shigure_guarded(ctx.ir, ctx.control, || solve_open_repair_task(&checked))
    }) {
        Ok(o) => o,
        Err(e) => {
            return handle_eval_err_or_undet(
                ctx,
                "verify",
                canonical_args,
                vec![BackendKind::OpenRepair],
                inputs_doc,
                e,
            );
        }
    };

    let checks = shigure_checks_to_ir(&sh_out.applicability);
    let mut certs = BTreeMap::new();
    let mut reeval_ok = true;
    let mut reeval_doc = WireJson::obj([("checked", WireJson::Bool(true))]);
    if let Some(or_detail) = &sh_out.open_repair() {
        if let Some(ci_res) = &or_detail.closed_impossibility {
            reeval_ok = ci_res.reevaluation.matched;
            reeval_doc = ci_res.reevaluation.to_json();
        }
        certs.insert("open_repair".to_owned(), or_detail.to_json());
    }
    if !reeval_ok && matches!(sh_out.verdict, ShVerdict::Established | ShVerdict::Refuted) {
        return finalize_inapplicable(
            ctx,
            snap_id,
            canonical_args,
            cache_key,
            ch,
            "open_repair independent dual/defect reevaluation failed verification".to_owned(),
        );
    }

    match &sh_out.verdict {
        ShVerdict::Refuted => {
            let snap = &ctx.ir.object_model.snapshots[snap_id];
            let mut locs = Vec::new();
            let mut seen_locs = BTreeSet::new();
            {
                let mut push_prov = |prov: &archsig_ir::ProvenanceRef| {
                    if let Some(loc) = archsig_ir::provenance_to_location(prov) {
                        let key = (loc.path.clone(), loc.line_start, loc.line_end);
                        if seen_locs.insert(key) {
                            locs.push(loc);
                        }
                    }
                };
                for inv in &invs {
                    for (_, pty) in &inv.entity_params {
                        if let Some(tq) = crate::verify::open_repair_complex::param_type_qname(pty)
                            && let Some(ids) = snap.subjects_by_type.get(tq)
                        {
                            for sid in ids {
                                if let Some(subj) = snap.subjects.get(sid) {
                                    push_prov(&subj.provenance);
                                }
                            }
                        }
                    }
                }
            }
            if locs.is_empty()
                && let Some(loc) = archsig_ir::provenance_to_location(&snap.provenance)
            {
                locs.push(loc);
            }
            finalize_compute_outcome(
                ctx,
                cache_key,
                ComputeOutcomeArgs {
                    command: "verify",
                    canonical_args,
                    verdict: Verdict::Refuted,
                    interrupt_kind: None,
                    summary: format!(
                        "closed-scope repair under `{}` and expose [{}] is provably impossible (dual functional exists)",
                        ch.qname,
                        req.exposes.join(", ")
                    ),
                    findings: vec![Finding {
                        id: "f_open_imposs".to_owned(),
                        kind: FindingKind::Obstruction,
                        severity: Severity::Blocking,
                        code: FindingCode::Domain(
                            archsig_ir::DomainFindingCode::ClosedScopeRepairImpossible,
                        ),
                        title: "閉部分観測下の修復不能を双対汎関数で証明".to_owned(),
                        detail: archsig_ir::finding_detail::composite_certificate_detail(
                            "closed-scope repair proved impossible",
                            certs.get("open_repair").cloned(),
                        ),
                        locations: locs,
                    }],
                    candidates: Vec::new(),
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    backends_used: vec![BackendKind::OpenRepair],
                    applicability_satisfied: true,
                    bounded: false,
                    vacuously_true_empty_fiber: false,
                    reevaluation_verified: reeval_ok,
                    caveat:
                        "dual functional lambda satisfies lambda d^1 = 0 and lambda(delta) != 0"
                            .to_owned(),
                    applicability_checks: checks,
                    certificates: certs,
                    reevaluation_doc: reeval_doc,
                    inputs_doc: WireJson::obj([("change", WireJson::Str(ch.qname.clone()))]),
                },
            )
        }
        ShVerdict::Established => {
            if let Some(reason) = unmodeled_change_constraint_for_established(ch) {
                return finalize_inapplicable(ctx, snap_id, canonical_args, cache_key, ch, reason);
            }
            finalize_compute_outcome(
                ctx,
                cache_key,
                ComputeOutcomeArgs {
                    command: "verify",
                    canonical_args,
                    verdict: Verdict::Established,
                    interrupt_kind: None,
                    summary: format!(
                        "closed-scope repair admissible under `{}` and expose [{}]",
                        ch.qname,
                        req.exposes.join(", ")
                    ),
                    findings: Vec::new(),
                    candidates: Vec::new(),
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    backends_used: vec![BackendKind::OpenRepair],
                    applicability_satisfied: true,
                    bounded: false,
                    vacuously_true_empty_fiber: false,
                    reevaluation_verified: reeval_ok,
                    caveat: "defect vanishes or coboundary repair exists inside allowed scope"
                        .to_owned(),
                    applicability_checks: checks,
                    certificates: certs,
                    reevaluation_doc: reeval_doc,
                    inputs_doc: WireJson::obj([("change", WireJson::Str(ch.qname.clone()))]),
                },
            )
        }
        ShVerdict::Undetermined(reason) => {
            let limit_info = crate::shigure_bridge::silence_reason_limit_info(reason);
            let raw_slots = crate::shigure_bridge::silence_reason_unobserved_slots(reason);
            let keys = crate::shigure_bridge::raw_slots_to_keys(Some(snap_id), raw_slots);
            let mslots = crate::shigure_bridge::slot_keys_to_missing_slots(ctx.ir, snap_id, &keys);
            let g_ops = crate::shigure_bridge::silence_reason_guarded_operations(reason);
            let (code, detail, acts) = map_silence_reason(reason);
            let finding = if code == UndeterminedCode::ResourceLimitExceeded
                && let Some(info) = &limit_info
            {
                crate::shigure_bridge::make_resource_limit_finding(
                    "f_open_undet",
                    detail.clone(),
                    detail.clone(),
                    info,
                )
            } else if code == UndeterminedCode::GuardedOperationRequiresModelCheck {
                let ops = if g_ops.is_empty() {
                    crate::shigure_bridge::collect_ir_guarded_operations(ctx.ir)
                } else {
                    g_ops.to_vec()
                };
                crate::shigure_bridge::make_guarded_undetermined_finding(
                    "f_open_undet",
                    detail.clone(),
                    detail.clone(),
                    ops,
                    Some(snap_id),
                )
            } else {
                Finding {
                    id: "f_open_undet".to_owned(),
                    kind: FindingKind::UndeterminedReason,
                    severity: Severity::Blocking,
                    code: FindingCode::Undetermined(code),
                    title: detail.clone(),
                    detail: crate::shigure_bridge::silence_reason_to_finding_detail(
                        reason,
                        &mslots,
                    ),
                    locations: Vec::new(),
                }
            };
            finalize_compute_outcome(
                ctx,
                cache_key,
                ComputeOutcomeArgs {
                    command: "verify",
                    canonical_args,
                    verdict: Verdict::Undetermined,
                    interrupt_kind: None,
                    summary: detail,
                    findings: vec![finding],
                    candidates: Vec::new(),
                    missing_slots: mslots,
                    next_actions: acts,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    backends_used: vec![BackendKind::OpenRepair],
                    applicability_satisfied: false,
                    bounded: false,
                    vacuously_true_empty_fiber: false,
                    reevaluation_verified: false,
                    caveat: "open_repair applicability condition failed".to_owned(),
                    applicability_checks: checks,
                    certificates: certs,
                    reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
                    inputs_doc: WireJson::obj([("change", WireJson::Str(ch.qname.clone()))]),
                },
            )
        }
    }
}

fn check_open_repair_applicability(
    invs: &[&IrInvariant],
    exposed_fields: &BTreeSet<(String, String)>,
) -> Option<String> {
    for inv in invs {
        if matches!(
            inv.expr_class,
            ExprClass::Polynomial
                | ExprClass::General
                | ExprClass::RationalHalfspace
                | ExprClass::Finite
        ) {
            return Some(format!(
                "invariant `{}` has class `{}` (nonlinear, inequality, or general out of linear closed-scope equality complex)",
                inv.qname,
                inv.expr_class.label()
            ));
        }
        if !inv.scalar_params.is_empty() {
            return Some(format!(
                "invariant `{}` has scalar parameters unsupported in closed-scope complex",
                inv.qname
            ));
        }
        for tf in &inv.support_fields {
            if !exposed_fields.contains(tf) {
                return Some(format!(
                    "support field `{}.{}` in `{}` leaks outside declared `expose.reads` closed cover",
                    tf.0, tf.1, inv.qname
                ));
            }
        }
    }
    None
}

fn finalize_empty_fiber(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    canonical_args: &str,
    cache_key: Option<&CommandCacheKey>,
    ch: &IrChange,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let msg = format!(
        "empty active interpretation fiber for `--closed-scope` on `{snap_id}` under `{}`",
        ch.qname
    );
    finalize_compute_outcome(
        ctx,
        cache_key,
        ComputeOutcomeArgs {
            command: "verify",
            canonical_args,
            verdict: Verdict::Undetermined,
            interrupt_kind: None,
            summary: msg.clone(),
            findings: vec![Finding {
                id: "f_open_empty".to_owned(),
                kind: FindingKind::UndeterminedReason,
                severity: Severity::Blocking,
                code: FindingCode::Undetermined(UndeterminedCode::EmptyInterpretationFiber),
                title: msg.clone(),
                detail: archsig_ir::finding_detail::undetermined_detail_with_extras(
                    UndeterminedCode::EmptyInterpretationFiber,
                    msg,
                    &[("snapshot", WireJson::Str(snap_id.to_owned()))],
                ),
                locations: Vec::new(),
            }],
            candidates: Vec::new(),
            missing_slots: Vec::new(),
            next_actions: Vec::new(),
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: vec![BackendKind::OpenRepair],
            applicability_satisfied: true,
            bounded: false,
            vacuously_true_empty_fiber: true,
            reevaluation_verified: false,
            caveat: "vacuously empty active subject fiber must return undetermined".to_owned(),
            applicability_checks: Vec::new(),
            certificates: BTreeMap::new(),
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
            inputs_doc: WireJson::obj([
                ("snapshot", WireJson::Str(snap_id.to_owned())),
                ("change", WireJson::Str(ch.qname.clone())),
            ]),
        },
    )
}

fn finalize_inapplicable(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    canonical_args: &str,
    cache_key: Option<&CommandCacheKey>,
    ch: &IrChange,
    reason: String,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    finalize_closed_scope_undet(
        ctx,
        snap_id,
        canonical_args,
        cache_key,
        ch,
        UndeterminedCode::ApplicabilityConditionNotMet,
        reason,
        "linear_closed_cover_boundary",
        "nonlinear, inequality, or external boundary leak",
    )
}

#[allow(clippy::too_many_arguments)]
fn finalize_closed_scope_undet(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    canonical_args: &str,
    cache_key: Option<&CommandCacheKey>,
    ch: &IrChange,
    code: UndeterminedCode,
    reason: String,
    check_name: &str,
    check_detail: &str,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    finalize_compute_outcome(
        ctx,
        cache_key,
        ComputeOutcomeArgs {
            command: "verify",
            canonical_args,
            verdict: Verdict::Undetermined,
            interrupt_kind: None,
            summary: reason.clone(),
            findings: vec![Finding {
                id: "f_open_app".to_owned(),
                kind: FindingKind::UndeterminedReason,
                severity: Severity::Blocking,
                code: FindingCode::Undetermined(code),
                title: reason.clone(),
                detail: archsig_ir::finding_detail::undetermined_detail(code, reason),
                locations: Vec::new(),
            }],
            candidates: Vec::new(),
            missing_slots: Vec::new(),
            next_actions: Vec::new(),
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: vec![BackendKind::OpenRepair],
            applicability_satisfied: false,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: false,
            caveat: "closed-scope 2-cell complex requires linear / affine closed cover equalities"
                .to_owned(),
            applicability_checks: vec![ApplicabilityCheck {
                name: check_name.to_owned(),
                passed: false,
                detail: check_detail.to_owned(),
            }],
            certificates: BTreeMap::new(),
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
            inputs_doc: WireJson::obj([
                ("snapshot", WireJson::Str(snap_id.to_owned())),
                ("change", WireJson::Str(ch.qname.clone())),
            ]),
        },
    )
}

fn finalize_unobserved(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    canonical_args: &str,
    cache_key: Option<&CommandCacheKey>,
    ch: &IrChange,
    missing_slots: &BTreeSet<SlotKey>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let entries: Vec<MissingSlot> = missing_slots
        .iter()
        .map(|k| MissingSlot {
            snapshot: k.snapshot.clone(),
            subject: k.subject.clone(),
            field: k.display_field(),
            field_type: slot_key_to_ir_type(ctx.ir, k),
            suggested_locations: ctx
                .ir
                .object_model
                .snapshots
                .get(&k.snapshot)
                .and_then(|s| s.subjects.get(&k.subject))
                .and_then(|subj| provenance_to_location(&subj.provenance))
                .into_iter()
                .collect(),
        })
        .collect();
    let locs = entries
        .iter()
        .flat_map(|m| m.suggested_locations.clone())
        .collect();
    let slot_names = crate::shigure_bridge::missing_slot_labels(&entries);
    let summary = format!("unobserved slot(s) prevent defect computation on `{snap_id}`");
    finalize_compute_outcome(
        ctx,
        cache_key,
        ComputeOutcomeArgs {
            command: "verify",
            canonical_args,
            verdict: Verdict::Undetermined,
            interrupt_kind: None,
            summary: summary.clone(),
            findings: vec![Finding {
                id: "f_open_unobserved".to_owned(),
                kind: FindingKind::UndeterminedReason,
                severity: Severity::Blocking,
                code: FindingCode::Undetermined(UndeterminedCode::UnobservedDependency),
                title: "閉部分観測下の欠陥評価に未観測スロットが存在します".to_owned(),
                detail: archsig_ir::finding_detail::unobserved_dependency_detail(
                    summary,
                    slot_names,
                    &[],
                ),
                locations: locs,
            }],
            candidates: Vec::new(),
            missing_slots: entries,
            next_actions: vec![NextAction::RunCommand {
                command: format!("archsig plan-obs --snapshot {snap_id}"),
                reason: "observe missing slots before closed-scope repair analysis".to_owned(),
            }],
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: vec![BackendKind::OpenRepair],
            applicability_satisfied: true,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: false,
            caveat: "closed-scope complex defect requires observed values on active subjects"
                .to_owned(),
            applicability_checks: Vec::new(),
            certificates: BTreeMap::new(),
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
            inputs_doc: WireJson::obj([
                ("snapshot", WireJson::Str(snap_id.to_owned())),
                ("change", WireJson::Str(ch.qname.clone())),
            ]),
        },
    )
}

fn infer_open_repair_domain(
    exposes: &[&IrExpose],
    ch: &IrChange,
    invs: &[&IrInvariant],
    ir: &UnifiedIr,
) -> Result<CoeffDomain, String> {
    let mut exprs = Vec::new();
    let mut params = ch.params.clone();
    for ex in exposes {
        params.extend(ex.params.iter().cloned());
    }
    for inv in invs {
        params.extend(inv.entity_params.iter().cloned());
        params.extend(inv.scalar_params.iter().cloned());
        if let Some(w) = &inv.when_expr {
            exprs.push(w);
        }
        exprs.push(&inv.body);
    }
    detect_coeff_domain(&exprs, &params, ir, &ch.module).map_err(|e| e.message())
}

fn resolve_expose<'a>(ir: &'a UnifiedIr, name: &str) -> IrResult<&'a IrExpose> {
    if let Some(ex) = ir.visibility_cover.exposes.get(name) {
        return Ok(ex);
    }
    let matches: Vec<&IrExpose> = ir
        .visibility_cover
        .exposes
        .values()
        .filter(|e| e.name == name)
        .collect();
    match matches.len() {
        1 => Ok(matches[0]),
        0 => Err(IrError::usage(
            "unknown_target",
            format!("unknown expose `{name}`"),
        )),
        _ => Err(IrError::usage(
            "ambiguous_target",
            format!("ambiguous expose `{name}`"),
        )),
    }
}

fn resolve_change<'a>(ir: &'a UnifiedIr, name: &str) -> IrResult<&'a IrChange> {
    if let Some(ch) = ir.change_model.changes.get(name) {
        return Ok(ch);
    }
    let matches: Vec<&IrChange> = ir
        .change_model
        .changes
        .values()
        .filter(|c| c.name == name)
        .collect();
    match matches.len() {
        1 => Ok(matches[0]),
        0 => Err(IrError::usage(
            "unknown_target",
            format!("unknown change `{name}`"),
        )),
        _ => Err(IrError::usage(
            "ambiguous_target",
            format!("ambiguous change `{name}`"),
        )),
    }
}

fn collect_target_invs<'a>(
    ir: &'a UnifiedIr,
    targets: &[String],
) -> IrResult<Vec<&'a IrInvariant>> {
    if targets.is_empty() {
        let out: Vec<&IrInvariant> = ir
            .constraint_system
            .invariants
            .values()
            .filter(|inv| inv.role == InvariantRole::Required)
            .collect();
        if out.is_empty() {
            return Err(IrError::usage(
                "unknown_target",
                "no invariant found for `--closed-scope`",
            ));
        }
        return Ok(out);
    }
    let mut out = Vec::with_capacity(targets.len());
    let mut seen = BTreeSet::new();
    for t in targets {
        let inv = if let Some(exact) = ir.constraint_system.invariants.get(t) {
            exact
        } else {
            let matches: Vec<&IrInvariant> = ir
                .constraint_system
                .invariants
                .values()
                .filter(|inv| inv.name == *t)
                .collect();
            match matches.len() {
                1 => matches[0],
                0 => {
                    return Err(IrError::usage(
                        "unknown_target",
                        format!("unknown invariant `{t}` for `--closed-scope`"),
                    ));
                }
                _ => {
                    return Err(IrError::usage(
                        "ambiguous_target",
                        format!("ambiguous invariant `{t}` for `--closed-scope`"),
                    ));
                }
            }
        };
        if seen.insert(inv.qname.as_str()) {
            out.push(inv);
        }
    }
    Ok(out)
}

fn check_change_cross_param_allow_fix(ch: &IrChange) -> Option<String> {
    let mut allow_params_by_tf: BTreeMap<(&str, &str), BTreeSet<&str>> = BTreeMap::new();
    let mut fix_params_by_tf: BTreeMap<(&str, &str), BTreeSet<&str>> = BTreeMap::new();
    for cl in &ch.clauses {
        match cl {
            IrChangeClause::Allow {
                target,
                owner_type_qname,
                field,
                ..
            } => {
                allow_params_by_tf
                    .entry((owner_type_qname.as_str(), field.as_str()))
                    .or_default()
                    .insert(target.as_str());
            }
            IrChangeClause::FixField {
                target,
                owner_type_qname,
                field,
            } => {
                fix_params_by_tf
                    .entry((owner_type_qname.as_str(), field.as_str()))
                    .or_default()
                    .insert(target.as_str());
            }
            IrChangeClause::FixDecl(_)
            | IrChangeClause::ObserveCost { .. }
            | IrChangeClause::Goal(_)
            | IrChangeClause::Invertible(_) => {}
        }
    }
    for (tf, a_params) in allow_params_by_tf {
        if let Some(f_params) = fix_params_by_tf.get(&tf)
            && a_params != *f_params
        {
            return Some(format!(
                "change `{}` combines `allow` and `fix` on `{}.{}` across different parameters; closed-scope complex cannot model per-parameter field mutability",
                ch.qname, tf.0, tf.1
            ));
        }
    }
    None
}

fn unmodeled_change_constraint_for_established(ch: &IrChange) -> Option<String> {
    if ch.when_expr.is_some() {
        return Some(format!(
            "change `{}` includes a `when` guard that closed-scope complex cannot certify as Established",
            ch.qname
        ));
    }
    if ch.has_goal || !ch.goal_exprs.is_empty() {
        return Some(format!(
            "change `{}` includes a `goal` constraint that closed-scope complex cannot certify as Established",
            ch.qname
        ));
    }
    if ch.has_invertible || !ch.invertible_exprs.is_empty() {
        return Some(format!(
            "change `{}` includes an `invertible` constraint that closed-scope complex cannot certify as Established",
            ch.qname
        ));
    }
    if !ch.fixed_decls.is_empty()
        || ch
            .clauses
            .iter()
            .any(|c| matches!(c, IrChangeClause::FixDecl(_)))
    {
        return Some(format!(
            "change `{}` includes a `fix <decl>` constraint that closed-scope complex cannot certify as Established",
            ch.qname
        ));
    }
    None
}
