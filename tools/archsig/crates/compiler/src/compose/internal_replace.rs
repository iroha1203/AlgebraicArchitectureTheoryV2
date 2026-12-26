//! `compose --internal-replace`（モード 4: 境界固定 `--expose`＋`--before-law`/`--after-law` 内部置換検証）。

use crate::compose::{
    ComposeRequest, ComposeUndetArgs, ShigureComposeArgs, collect_module_required_invs,
    eval_err_to_compose_interrupted_or_ir, extend_inv_params, finalize_compose_undet,
    finalize_compose_undet_with_limit, handle_compose_shigure_outcome, polyexpr_to_affine_row,
    resolve_change_ir, resolve_correspondence_ir, resolve_expose,
};
use crate::poly_lower::{
    PolyLowerEnv, PolyLowerError, detect_coeff_domain, expr_to_poly, formula_to_poly_equations,
};
use crate::shigure_bridge::{
    CompileCtx, UndeterminedOutcomeArgs, eval_err_to_ir, finalize_interrupted,
    finalize_undetermined_outcome, handle_eval_err_or_undet, run_shigure_guarded,
    run_shigure_validated, slot_keys_to_missing_slots,
};
use archsig_common::control::Signal;
use archsig_eval::{EvalError, SlotKey};
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, IrCorrClause, IrError, IrInvariant, IrResult,
    IrSnapshot, ProofScopeKind, ResourceLimitInfo, ResponseEnvelope, UndeterminedCode, UnifiedIr,
    WireJson,
};
use archsig_shigure::algebra::ExprBindings;
use archsig_shigure::algebra::scalar::Rat;
use archsig_shigure::ir::open_repair::{
    InternalReplaceSpec, InternalSideSpec, OpenRepairLawSpec, OpenRepairScopeSpec,
    OpenRepairTaskSpec, StrictIsoWitnessSpec, validate_open_repair_task,
};
use archsig_shigure::ir::provenance::MathClause;
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use archsig_shigure::solve_open_repair_task;
use num_bigint::BigInt;
use num_integer::Integer;
use std::collections::{BTreeMap, BTreeSet};

pub fn run_internal_replace(
    ctx: &CompileCtx<'_>,
    canon: &str,
    cache_key: Option<&CommandCacheKey>,
    req: &ComposeRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let ComposeRequest::InternalReplace {
        exposes: req_exposes,
        correspondences: _,
        snapshots,
        change,
        before_law,
        after_law,
    } = req
    else {
        return Err(IrError::usage(
            "invalid_mode",
            "expected InternalReplace compose mode",
        ));
    };
    let backends = vec![BackendKind::OpenRepair];
    let inputs_doc = WireJson::obj([
        ("mode", WireJson::Str("internal_replace".to_owned())),
        (
            "exposes",
            WireJson::Arr(req_exposes.iter().cloned().map(WireJson::Str).collect()),
        ),
        (
            "before_law",
            before_law
                .as_ref()
                .map_or(WireJson::Null, |s| WireJson::Str(s.clone())),
        ),
        (
            "after_law",
            after_law
                .as_ref()
                .map_or(WireJson::Null, |s| WireJson::Str(s.clone())),
        ),
    ]);

    if req_exposes.is_empty() {
        return Err(IrError::usage(
            "missing_flag",
            "`compose --internal-replace` requires `--expose <ExposeDecl>`",
        ));
    }
    let before_mod = before_law.as_deref().ok_or_else(|| {
        IrError::usage(
            "missing_flag",
            "`compose --internal-replace` requires `--before-law <LawModule>`",
        )
    })?;
    let after_mod = after_law.as_deref().ok_or_else(|| {
        IrError::usage(
            "missing_flag",
            "`compose --internal-replace` requires `--after-law <LawModule>`",
        )
    })?;

    let mut exposes = Vec::with_capacity(req_exposes.len());
    let mut shared_type_fields = BTreeSet::new();
    for en in req_exposes {
        let ex = resolve_expose(ctx.ir, en)?;
        shared_type_fields.extend(ex.reads_fields.iter().cloned());
        exposes.push(ex);
    }

    let before_invs = resolve_law_side(ctx.ir, before_mod)?;
    let after_invs = resolve_law_side(ctx.ir, after_mod)?;
    if before_invs.is_empty() || after_invs.is_empty() {
        return finalize_compose_undet(
            ctx,
            ComposeUndetArgs {
                canon,
                cache_key,
                backends,
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: format!(
                    "internal-replace requires non-empty required invariants on both sides (`{before_mod}`, `{after_mod}`)"
                ),
                locations: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
            },
        );
    }

    let snap_opt = if let Some(explicit) = snapshots.first() {
        let sid = archsig_eval::verify_eval::resolve_target_snapshot(ctx.ir, Some(explicit))
            .map_err(eval_err_to_ir)?;
        ctx.ir.object_model.snapshots.get(&sid)
    } else if ctx.ir.object_model.snapshots.len() == 1 {
        ctx.ir.object_model.snapshots.values().next()
    } else {
        None
    };

    let all_exprs: Vec<_> = before_invs
        .iter()
        .chain(after_invs.iter())
        .map(|i| &i.body)
        .collect();
    let mut dom_params = Vec::new();
    extend_inv_params(&before_invs, &mut dom_params);
    extend_inv_params(&after_invs, &mut dom_params);
    let domain = match detect_coeff_domain(&all_exprs, &dom_params, ctx.ir) {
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
    };
    if matches!(domain, CoeffDomain::Z) {
        return finalize_compose_undet(
            ctx,
            ComposeUndetArgs {
                canon,
                cache_key,
                backends,
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                code: UndeterminedCode::UnsupportedCoeffRing,
                detail:
                    "internal_replace elimination requires field coefficients (Q or Fp(p)), got Z"
                        .to_owned(),
                locations: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
            },
        );
    }

    let before_fields: BTreeSet<(String, String)> = before_invs
        .iter()
        .flat_map(|i| i.support_fields.iter().cloned())
        .collect();
    let after_fields: BTreeSet<(String, String)> = after_invs
        .iter()
        .flat_map(|i| i.support_fields.iter().cloned())
        .collect();
    // 境界外漏れ変数: expose 共有境界になく、かつ before と after の両方が直接参照する非共有スロット
    let leaked_type_fields: BTreeSet<(String, String)> = before_fields
        .intersection(&after_fields)
        .filter(|tf| !shared_type_fields.contains(*tf))
        .cloned()
        .collect();

    let mut shared_vars = Vec::new();
    let mut before_internal = Vec::new();
    let mut after_internal = Vec::new();
    let mut external_vars = Vec::new();
    for tf in &leaked_type_fields {
        let ev = ir_slot_var("ext", &tf.0, &tf.1);
        if !external_vars.contains(&ev) {
            external_vars.push(ev);
        }
    }
    let mut unobserved_slots = Vec::new();
    let mut slot_var_map: BTreeMap<(String, String), String> = BTreeMap::new();

    let snaps_to_scan: Vec<&IrSnapshot> = if let Some(s) = snap_opt {
        vec![s]
    } else {
        ctx.ir.object_model.snapshots.values().collect()
    };
    for snap in snaps_to_scan {
        for (sid, subj) in &snap.subjects {
            for (fld, fs) in &subj.fields {
                let tf = (subj.type_qname.clone(), fld.clone());
                let is_missing = fs.is_missing();
                if is_missing
                    && (shared_type_fields.contains(&tf)
                        || before_fields.contains(&tf)
                        || after_fields.contains(&tf))
                {
                    unobserved_slots.push(format!("{}.{sid}.{fld}", snap.id));
                }
            }
        }
    }

    let mut nonlinear = false;
    let before_laws = match lower_side_laws(LowerSideArgs {
        ir: ctx.ir,
        snap_opt,
        invs: &before_invs,
        domain: &domain,
        shared_type_fields: &shared_type_fields,
        leaked_type_fields: &leaked_type_fields,
        side_prefix: "b",
        shared_vars: &mut shared_vars,
        internal_vars: &mut before_internal,
        slot_var_map: &mut slot_var_map,
        nonlinear: &mut nonlinear,
    }) {
        Ok(v) => v,
        Err(stop) => {
            return finalize_lower_side_stop(
                ctx,
                canon,
                cache_key,
                snap_opt.map(|s| s.id.as_str()),
                backends,
                inputs_doc,
                stop,
            );
        }
    };
    let after_laws = match lower_side_laws(LowerSideArgs {
        ir: ctx.ir,
        snap_opt,
        invs: &after_invs,
        domain: &domain,
        shared_type_fields: &shared_type_fields,
        leaked_type_fields: &leaked_type_fields,
        side_prefix: "a",
        shared_vars: &mut shared_vars,
        internal_vars: &mut after_internal,
        slot_var_map: &mut slot_var_map,
        nonlinear: &mut nonlinear,
    }) {
        Ok(v) => v,
        Err(stop) => {
            return finalize_lower_side_stop(
                ctx,
                canon,
                cache_key,
                snap_opt.map(|s| s.id.as_str()),
                backends,
                inputs_doc,
                stop,
            );
        }
    };

    if shared_vars.is_empty() && external_vars.is_empty() {
        return finalize_compose_undet(
            ctx,
            ComposeUndetArgs {
                canon,
                cache_key,
                backends,
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                code: UndeterminedCode::VisibilityInsufficient,
                detail: "exposed boundary has no shared variables with before/after laws"
                    .to_owned(),
                locations: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
            },
        );
    }

    let scopes = if let Some(ch_name) = change {
        let ch = resolve_change_ir(ctx.ir, ch_name)?;
        let mut allowed_b = Vec::new();
        let mut allowed_a = Vec::new();
        let mut allowed_s = Vec::new();
        for al in &ch.allows {
            for (k, vname) in &slot_var_map {
                if k == &al.type_field {
                    if shared_vars.contains(vname) && !allowed_s.contains(vname) {
                        allowed_s.push(vname.clone());
                    }
                    if before_internal.contains(vname) && !allowed_b.contains(vname) {
                        allowed_b.push(vname.clone());
                    }
                    if after_internal.contains(vname) && !allowed_a.contains(vname) {
                        allowed_a.push(vname.clone());
                    }
                }
            }
        }
        vec![OpenRepairScopeSpec {
            name: ch.qname.clone(),
            shared_allowed: allowed_s,
            before_allowed: allowed_b,
            after_allowed: allowed_a,
        }]
    } else {
        vec![OpenRepairScopeSpec {
            name: "internal_only".to_owned(),
            shared_allowed: Vec::new(),
            before_allowed: before_internal.clone(),
            after_allowed: after_internal.clone(),
        }]
    };

    let strict_iso = match build_strict_iso_from_corrs(
        ctx,
        req,
        snap_opt,
        &domain,
        &shared_type_fields,
        &leaked_type_fields,
        (&before_internal, &after_internal),
    )? {
        Ok(s) => s,
        Err(EvalError::Invalid(detail)) => {
            return finalize_compose_undet(
                ctx,
                ComposeUndetArgs {
                    canon,
                    cache_key,
                    backends,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail,
                    locations: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                },
            );
        }
        Err(e) => {
            return crate::shigure_bridge::handle_eval_error(
                ctx,
                crate::shigure_bridge::EvalErrorHandleArgs {
                    command: "compose",
                    canonical_args: canon,
                    cache_key,
                    snap_id: snap_opt.map(|s| s.id.as_str()),
                    backends_used: backends,
                    inputs_doc,
                },
                e,
            );
        }
    };

    let prov = crate::shigure_bridge::build_shigure_provenance_or_fallback(
        ctx.ir,
        None,
        vec![MathClause::AatCh11Cor11Dot25],
    );
    let spec = OpenRepairTaskSpec {
        name: format!("replace:{before_mod}->{after_mod}"),
        coeff_domain: domain,
        provenance: prov,
        closed_impossibility: None,
        internal_replace: Some(InternalReplaceSpec {
            shared_vars,
            shared_candidates: Vec::new(),
            external_vars,
            nonlinear_out_of_scope: nonlinear,
            before_side: InternalSideSpec {
                internal_vars: before_internal,
                internal_candidates: Vec::new(),
                laws: before_laws,
            },
            after_side: InternalSideSpec {
                internal_vars: after_internal,
                internal_candidates: Vec::new(),
                laws: after_laws,
            },
            scopes,
            subdivision: None,
            strict_iso,
        }),
        unobserved_slots,
    };

    let checked =
        match run_shigure_validated(ctx.ir, ctx.control, "internal_replace_validation", || {
            validate_open_repair_task(spec)
        }) {
            Ok(c) => c,
            Err(EvalError::Invalid(detail)) => {
                return crate::compose::finalize_compose_undet(
                    ctx,
                    ComposeUndetArgs {
                        canon,
                        cache_key,
                        backends,
                        scope_kind: ProofScopeKind::ExactAlgebraicModel,
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        detail: format!("internal_replace task validation failed: {detail}"),
                        locations: Vec::new(),
                        next_actions: Vec::new(),
                        inputs_doc,
                    },
                );
            }
            Err(e) => {
                return handle_eval_err_or_undet(ctx, "compose", canon, backends, inputs_doc, e);
            }
        };
    let sh_out = match run_shigure_guarded(ctx.ir, ctx.control, || solve_open_repair_task(&checked))
    {
        Ok(o) => o,
        Err(e) => {
            return eval_err_to_compose_interrupted_or_ir(ctx, canon, backends, inputs_doc, e);
        }
    };

    let mut certs = BTreeMap::new();
    let mut cands = Vec::new();
    let mut findings = Vec::new();
    if let Some(or_detail) = &sh_out.open_repair() {
        certs.insert("internal_replace".to_owned(), or_detail.to_json());
        if matches!(
            sh_out.verdict,
            archsig_shigure::ir::result::Verdict::Established
        ) {
            cands.push(CandidateEntry {
                index: 0,
                kind: "internal_replace_equivalence".to_owned(),
                label: format!("shared relations match between `{before_mod}` and `{after_mod}`"),
                cost: None,
                payload: or_detail.to_json(),
            });
        } else if matches!(
            sh_out.verdict,
            archsig_shigure::ir::result::Verdict::Refuted
        ) && let Some(ir_det) = &or_detail.internal_replace
        {
            if let Some(bc) = &ir_det.boundary_counterexample {
                findings.push(archsig_ir::Finding {
                    id: "f_internal_replace_boundary".to_owned(),
                    kind: archsig_ir::FindingKind::Obstruction,
                    severity: archsig_ir::Severity::Blocking,
                    code: archsig_ir::FindingCode::Domain(
                        archsig_ir::DomainFindingCode::InternalReplaceRefuted,
                    ),
                    title: format!(
                        "internal-replace `{before_mod}` -> `{after_mod}` boundary leak: {}",
                        bc.detail
                    ),
                    detail: WireJson::obj([
                        ("reason", WireJson::Str("boundary_leak".to_owned())),
                        ("detail", WireJson::Str(bc.detail.clone())),
                        (
                            "leaked_external_vars",
                            WireJson::Arr(
                                bc.leaked_external_vars
                                    .iter()
                                    .cloned()
                                    .map(WireJson::Str)
                                    .collect(),
                            ),
                        ),
                        (
                            "violating_laws",
                            WireJson::Arr(
                                bc.violating_laws
                                    .iter()
                                    .cloned()
                                    .map(WireJson::Str)
                                    .collect(),
                            ),
                        ),
                    ]),
                    locations: Vec::new(),
                });
            }
            for (idx, sc) in ir_det.scope_results.iter().enumerate() {
                if !sc.shared_relation_equal {
                    let ce_json = sc
                        .pinning_counterexample
                        .as_ref()
                        .map(|ce| ce.to_json())
                        .unwrap_or(WireJson::Null);
                    let title = if let Some(ce) = &sc.pinning_counterexample {
                        let pt_s = ce
                            .point
                            .iter()
                            .map(|(k, v)| format!("{k}={v}"))
                            .collect::<Vec<_>>()
                            .join(", ");
                        format!(
                            "internal-replace `{before_mod}` -> `{after_mod}` shared relation mismatch on scope `{}` (realizable only on `{}` at {pt_s})",
                            sc.scope, ce.side_realizable
                        )
                    } else {
                        format!(
                            "internal-replace `{before_mod}` -> `{after_mod}` shared relation mismatch on scope `{}` (before_empty={}, after_empty={})",
                            sc.scope, sc.before_empty, sc.after_empty
                        )
                    };
                    findings.push(archsig_ir::Finding {
                        id: format!("f_internal_replace_scope_{idx}"),
                        kind: archsig_ir::FindingKind::Counterexample,
                        severity: archsig_ir::Severity::Blocking,
                        code: archsig_ir::FindingCode::Domain(
                            archsig_ir::DomainFindingCode::InternalReplaceRefuted,
                        ),
                        title: title.clone(),
                        detail: WireJson::obj([
                            (
                                "reason",
                                WireJson::Str("shared_relation_mismatch".to_owned()),
                            ),
                            ("detail", WireJson::Str(title)),
                            ("scope", WireJson::Str(sc.scope.clone())),
                            ("before_empty", WireJson::Bool(sc.before_empty)),
                            ("after_empty", WireJson::Bool(sc.after_empty)),
                            ("pinning_counterexample", ce_json),
                        ]),
                        locations: Vec::new(),
                    });
                }
            }
            if findings.is_empty() {
                let reason_text = ir_det
                    .witness_detail
                    .clone()
                    .unwrap_or_else(|| {
                        format!(
                            "internal-replace `{before_mod}` -> `{after_mod}` refuted (closed_cover_valid={}, all_shared_relations_equal={}, strict_iso_verified={:?}, groupoid_equivalent={:?})",
                            ir_det.closed_cover_valid,
                            ir_det.all_shared_relations_equal,
                            ir_det.strict_iso_verified,
                            ir_det.groupoid_equivalent
                        )
                    });
                findings.push(archsig_ir::Finding {
                    id: "f_internal_replace_refuted".to_owned(),
                    kind: archsig_ir::FindingKind::Obstruction,
                    severity: archsig_ir::Severity::Blocking,
                    code: archsig_ir::FindingCode::Domain(
                        archsig_ir::DomainFindingCode::InternalReplaceRefuted,
                    ),
                    title: reason_text.clone(),
                    detail: WireJson::obj([
                        ("before_law", WireJson::Str(before_mod.to_owned())),
                        ("after_law", WireJson::Str(after_mod.to_owned())),
                        (
                            "reason",
                            WireJson::Str("internal_replace_refuted".to_owned()),
                        ),
                        ("detail", WireJson::Str(reason_text)),
                        (
                            "closed_cover_valid",
                            WireJson::Bool(ir_det.closed_cover_valid),
                        ),
                        (
                            "all_shared_relations_equal",
                            WireJson::Bool(ir_det.all_shared_relations_equal),
                        ),
                    ]),
                    locations: Vec::new(),
                });
            }
        }
    }
    if matches!(
        sh_out.verdict,
        archsig_shigure::ir::result::Verdict::Refuted
    ) && findings.is_empty()
    {
        let fallback_msg = format!(
            "internal-replace `{before_mod}` -> `{after_mod}` refuted (no structured counterexample returned)"
        );
        findings.push(archsig_ir::Finding {
            id: "f_internal_replace_refuted_fallback".to_owned(),
            kind: archsig_ir::FindingKind::Obstruction,
            severity: archsig_ir::Severity::Blocking,
            code: archsig_ir::FindingCode::Domain(
                archsig_ir::DomainFindingCode::InternalReplaceRefuted,
            ),
            title: fallback_msg.clone(),
            detail: WireJson::obj([
                ("before_law", WireJson::Str(before_mod.to_owned())),
                ("after_law", WireJson::Str(after_mod.to_owned())),
                (
                    "reason",
                    WireJson::Str("internal_replace_refuted".to_owned()),
                ),
                ("detail", WireJson::Str(fallback_msg)),
            ]),
            locations: Vec::new(),
        });
    }

    handle_compose_shigure_outcome(
        ctx,
        ShigureComposeArgs {
            canon,
            cache_key,
            backends,
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            summary: format!(
                "internal-replace `{before_mod}` -> `{after_mod}`: {}",
                sh_out.verdict.wire()
            ),
            candidates: cands,
            findings,
            next_actions: Vec::new(),
            extra_certs: certs,
            inputs_doc,
            snap_id: snap_opt.map(|s| s.id.as_str()),
            bounded: true,
            reevaluation_verified: matches!(
                sh_out.verdict,
                archsig_shigure::ir::result::Verdict::Established
            ),
        },
        &sh_out,
    )
}

fn resolve_law_side<'a>(ir: &'a UnifiedIr, target: &str) -> IrResult<Vec<&'a IrInvariant>> {
    if let Some(inv) = ir.constraint_system.invariants.get(target) {
        return Ok(vec![inv]);
    }
    let mod_invs = collect_module_required_invs(ir, target);
    if mod_invs.is_empty() {
        let short_matches: Vec<&IrInvariant> = ir
            .constraint_system
            .invariants
            .values()
            .filter(|i| i.name == target)
            .collect();
        if !short_matches.is_empty() {
            return Ok(short_matches);
        }
    }
    Ok(mod_invs)
}

fn ir_slot_var(prefix: &str, tq: &str, fname: &str) -> String {
    let safe_tq = tq.replace(['.', '-', ':', ' '], "_");
    format!("{prefix}_{safe_tq}_{fname}")
}

struct LowerSideArgs<'a> {
    ir: &'a UnifiedIr,
    snap_opt: Option<&'a IrSnapshot>,
    invs: &'a [&'a IrInvariant],
    domain: &'a CoeffDomain,
    shared_type_fields: &'a BTreeSet<(String, String)>,
    leaked_type_fields: &'a BTreeSet<(String, String)>,
    side_prefix: &'a str,
    shared_vars: &'a mut Vec<String>,
    internal_vars: &'a mut Vec<String>,
    slot_var_map: &'a mut BTreeMap<(String, String), String>,
    nonlinear: &'a mut bool,
}

enum LowerSideStop {
    Interrupted(Signal, String),
    Undetermined {
        code: UndeterminedCode,
        limit_info: Option<ResourceLimitInfo>,
        missing_slots: BTreeSet<SlotKey>,
        detail: String,
    },
}

fn finalize_lower_side_stop(
    ctx: &CompileCtx<'_>,
    canon: &str,
    cache_key: Option<&CommandCacheKey>,
    snap_id: Option<&str>,
    backends: Vec<BackendKind>,
    inputs_doc: WireJson,
    stop: LowerSideStop,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    match stop {
        LowerSideStop::Interrupted(sig, detail) => {
            finalize_interrupted(ctx, "compose", canon, sig, detail, backends, inputs_doc)
        }
        LowerSideStop::Undetermined {
            code,
            limit_info,
            missing_slots,
            detail,
        } => {
            if !missing_slots.is_empty() {
                let mslots =
                    slot_keys_to_missing_slots(ctx.ir, snap_id.unwrap_or(""), &missing_slots);
                finalize_undetermined_outcome(
                    ctx,
                    cache_key,
                    UndeterminedOutcomeArgs {
                        command: "compose",
                        canonical_args: canon,
                        code,
                        detail,
                        backends_used: backends,
                        scope_kind: ProofScopeKind::ExactAlgebraicModel,
                        vacuously_true_empty_fiber: false,
                        missing_slots: mslots,
                        next_actions: Vec::new(),
                        inputs_doc,
                        limit_info,
                    },
                )
            } else {
                finalize_compose_undet_with_limit(
                    ctx,
                    ComposeUndetArgs {
                        canon,
                        cache_key,
                        backends,
                        scope_kind: ProofScopeKind::ExactAlgebraicModel,
                        code,
                        detail,
                        locations: Vec::new(),
                        next_actions: Vec::new(),
                        inputs_doc,
                    },
                    limit_info,
                )
            }
        }
    }
}

fn lower_side_laws(args: LowerSideArgs<'_>) -> Result<Vec<OpenRepairLawSpec>, LowerSideStop> {
    let LowerSideArgs {
        ir,
        snap_opt,
        invs,
        domain,
        shared_type_fields,
        leaked_type_fields,
        side_prefix,
        shared_vars,
        internal_vars,
        slot_var_map,
        nonlinear,
    } = args;
    let mut out = Vec::new();
    for inv in invs {
        if inv.when_expr.is_some() {
            return Err(LowerSideStop::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                missing_slots: BTreeSet::new(),
                detail: format!(
                    "internal-replace does not support conditional `when` guard on invariant `{}`",
                    inv.qname
                ),
            });
        }
        let mut field_vars = BTreeMap::new();
        for (pname, pty) in &inv.entity_params {
            let Some(tq) = pty.target_qname() else {
                continue;
            };
            let Some(ent) = ir.object_model.entities.get(tq) else {
                continue;
            };
            for fdecl in &ent.fields {
                let fname = &fdecl.name;
                let tf = (tq.to_owned(), fname.clone());
                let is_shared = shared_type_fields.contains(&tf);
                let is_leaked = leaked_type_fields.contains(&tf);
                if !is_shared && !inv.support_fields.contains(&tf) {
                    continue;
                }
                let vname = if is_shared {
                    let sv = ir_slot_var("s", tq, fname);
                    if !shared_vars.contains(&sv) {
                        shared_vars.push(sv.clone());
                    }
                    sv
                } else if is_leaked {
                    ir_slot_var("ext", tq, fname)
                } else {
                    let iv = ir_slot_var(side_prefix, tq, fname);
                    if !internal_vars.contains(&iv) {
                        internal_vars.push(iv.clone());
                    }
                    iv
                };
                slot_var_map.insert(tf, vname.clone());
                field_vars.insert((pname.clone(), fname.clone()), PolyExpr::state(&vname));
            }
        }
        let env = PolyLowerEnv {
            ir,
            snapshot_id: snap_opt.map(|s| s.id.as_str()),
            domain: domain.clone(),
            var_polys: BTreeMap::new(),
            entity_params: inv.entity_params.iter().map(|(p, _)| p.clone()).collect(),
            field_vars,
            post_field_vars: BTreeMap::new(),
            arg_vars: BTreeMap::new(),
        };
        match formula_to_poly_equations(&inv.body, &env) {
            Ok(polys) => {
                for (ei, poly) in polys.into_iter().enumerate() {
                    if is_nonlinear_poly_expr(&poly) {
                        *nonlinear = true;
                    }
                    out.push(OpenRepairLawSpec {
                        name: format!("{}_{ei}", inv.qname),
                        poly,
                    });
                }
            }
            Err(PolyLowerError::Nonlinear(_)) => {
                *nonlinear = true;
            }
            Err(PolyLowerError::Cancelled { signal, detail }) => {
                return Err(LowerSideStop::Interrupted(signal, detail));
            }
            Err(PolyLowerError::ResourceLimitExceeded { info, detail }) => {
                return Err(LowerSideStop::Undetermined {
                    code: UndeterminedCode::ResourceLimitExceeded,
                    limit_info: Some(info),
                    missing_slots: BTreeSet::new(),
                    detail,
                });
            }
            Err(PolyLowerError::Unobserved(raw)) => {
                let missing_slots =
                    crate::shigure_bridge::raw_slots_to_keys(snap_opt.map(|s| s.id.as_str()), &raw);
                return Err(LowerSideStop::Undetermined {
                    code: UndeterminedCode::UnobservedDependency,
                    limit_info: None,
                    missing_slots,
                    detail: format!(
                        "internal-replace invariant `{}` depends on unobserved slot(s): {}",
                        inv.qname,
                        raw.into_iter().collect::<Vec<_>>().join(", ")
                    ),
                });
            }
            Err(PolyLowerError::UnsupportedCoeffDomain(msg)) => {
                return Err(LowerSideStop::Undetermined {
                    code: UndeterminedCode::UnsupportedCoeffRing,
                    limit_info: None,
                    missing_slots: BTreeSet::new(),
                    detail: msg,
                });
            }
            Err(PolyLowerError::NonPolynomial(msg) | PolyLowerError::EqualityExpected(msg)) => {
                return Err(LowerSideStop::Undetermined {
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    limit_info: None,
                    missing_slots: BTreeSet::new(),
                    detail: format!(
                        "internal-replace requires polynomial equality constraints in `{}`: {msg}",
                        inv.qname
                    ),
                });
            }
        }
    }
    Ok(out)
}

fn is_nonlinear_poly_expr(pe: &PolyExpr) -> bool {
    enum DegFrame<'a> {
        Visit(&'a PolyExpr),
        Memoize(usize),
        Max2,
        Add2,
        MulConst(usize),
    }
    let mut work = vec![DegFrame::Visit(pe)];
    let mut vals: Vec<usize> = Vec::new();
    let mut memo: std::collections::HashMap<usize, usize> = std::collections::HashMap::new();
    while let Some(frame) = work.pop() {
        match frame {
            DegFrame::Visit(node) => match node {
                PolyExpr::Const(_) | PolyExpr::Unobserved { .. } => vals.push(0),
                PolyExpr::StateVar(_) | PolyExpr::ArgVar(_) | PolyExpr::ParamVar(_) => vals.push(1),
                PolyExpr::Neg(a) => {
                    let ptr = node as *const PolyExpr as usize;
                    if let Some(&d) = memo.get(&ptr) {
                        vals.push(d);
                    } else {
                        work.push(DegFrame::Memoize(ptr));
                        work.push(DegFrame::Visit(a));
                    }
                }
                PolyExpr::Add(a, b) | PolyExpr::Sub(a, b) => {
                    let ptr = node as *const PolyExpr as usize;
                    if let Some(&d) = memo.get(&ptr) {
                        vals.push(d);
                    } else {
                        work.push(DegFrame::Memoize(ptr));
                        work.push(DegFrame::Max2);
                        work.push(DegFrame::Visit(b));
                        work.push(DegFrame::Visit(a));
                    }
                }
                PolyExpr::Mul(a, b) => {
                    let ptr = node as *const PolyExpr as usize;
                    if let Some(&d) = memo.get(&ptr) {
                        vals.push(d);
                    } else {
                        work.push(DegFrame::Memoize(ptr));
                        work.push(DegFrame::Add2);
                        work.push(DegFrame::Visit(b));
                        work.push(DegFrame::Visit(a));
                    }
                }
                PolyExpr::Pow(a, k) => {
                    let ptr = node as *const PolyExpr as usize;
                    if let Some(&d) = memo.get(&ptr) {
                        vals.push(d);
                    } else {
                        work.push(DegFrame::Memoize(ptr));
                        work.push(DegFrame::MulConst(*k as usize));
                        work.push(DegFrame::Visit(a));
                    }
                }
            },
            DegFrame::Memoize(ptr) => {
                if let Some(&d) = vals.last() {
                    memo.insert(ptr, d);
                }
            }
            DegFrame::Max2 => {
                let b = vals.pop().unwrap_or(0);
                let a = vals.pop().unwrap_or(0);
                vals.push(a.max(b));
            }
            DegFrame::Add2 => {
                let b = vals.pop().unwrap_or(0);
                let a = vals.pop().unwrap_or(0);
                vals.push(a.saturating_add(b));
            }
            DegFrame::MulConst(k) => {
                let a = vals.pop().unwrap_or(0);
                vals.push(a.saturating_mul(k));
            }
        }
    }
    vals.pop().unwrap_or(0) > 1
}

fn build_strict_iso_from_corrs(
    ctx: &CompileCtx<'_>,
    req: &ComposeRequest,
    snap_opt: Option<&IrSnapshot>,
    domain: &CoeffDomain,
    shared_type_fields: &BTreeSet<(String, String)>,
    leaked_type_fields: &BTreeSet<(String, String)>,
    (before_internal, after_internal): (&[String], &[String]),
) -> IrResult<Result<Option<StrictIsoWitnessSpec>, EvalError>> {
    let ComposeRequest::InternalReplace {
        correspondences, ..
    } = req
    else {
        return Err(IrError::usage(
            "invalid_mode",
            "expected InternalReplace compose mode",
        ));
    };
    let ir = ctx.ir;
    if correspondences.is_empty() {
        return Ok(Ok(None));
    }
    if correspondences.len() > 1 {
        return Err(IrError::usage(
            "conflicting_flags",
            "`compose --internal-replace` accepts at most one `--correspondence`",
        ));
    }
    let corr = resolve_correspondence_ir(ir, &correspondences[0])?;
    let Some((lp_name, _)) = corr.left_params.first() else {
        return Ok(Ok(None));
    };
    let Some(ltq) = corr.params.first().and_then(|(_, t)| t.target_qname()) else {
        return Ok(Ok(None));
    };
    let Some(rtq) = corr.params.get(1).and_then(|(_, t)| t.target_qname()) else {
        return Ok(Ok(None));
    };

    let mut fvars = BTreeMap::new();
    if let Some(ent) = ir.object_model.entities.get(ltq) {
        for fdecl in &ent.fields {
            let tf = (ltq.to_owned(), fdecl.name.clone());
            let vn = if shared_type_fields.contains(&tf) {
                ir_slot_var("s", ltq, &fdecl.name)
            } else if leaked_type_fields.contains(&tf) {
                ir_slot_var("ext", ltq, &fdecl.name)
            } else {
                ir_slot_var("b", ltq, &fdecl.name)
            };
            fvars.insert((lp_name.clone(), fdecl.name.clone()), PolyExpr::state(&vn));
        }
    }
    let penv = PolyLowerEnv {
        ir,
        snapshot_id: snap_opt.map(|s| s.id.as_str()),
        domain: domain.clone(),
        var_polys: BTreeMap::new(),
        entity_params: BTreeSet::from([lp_name.clone()]),
        field_vars: fvars,
        post_field_vars: BTreeMap::new(),
        arg_vars: BTreeMap::new(),
    };

    let mut forward = BTreeMap::new();
    let mut backward = BTreeMap::new();
    for cl in &corr.clauses {
        if let IrCorrClause::Lift { field, expr, .. } = cl {
            let av = ir_slot_var("a", rtq, field);
            if !after_internal.contains(&av) {
                continue;
            }
            let pe = match expr_to_poly(expr, &penv, 0) {
                Ok(p) => p,
                Err(e) => {
                    return Ok(Err(crate::shigure_bridge::poly_lower_err_to_eval_err(
                        penv.snapshot_id,
                        e,
                        UndeterminedCode::ApplicabilityConditionNotMet,
                        &format!(
                            "correspondence `{}` lift `{field}` lowering failed",
                            corr.qname
                        ),
                    )));
                }
            };
            forward.insert(av.clone(), pe.clone());

            // アフィン逆変換（共有/外部変数含む）: av = alpha * bv + sum c_j * s_j + beta
            let mut dep_vars = BTreeSet::new();
            crate::poly_lower::collect_poly_state_vars(&pe, &mut dep_vars);
            let b_deps: Vec<String> = dep_vars
                .iter()
                .filter(|v| before_internal.contains(v))
                .cloned()
                .collect();
            if b_deps.len() == 1 {
                let bv = &b_deps[0];
                let other_vars: Vec<String> = dep_vars
                    .into_iter()
                    .filter(|v| v != bv && !before_internal.contains(v))
                    .collect();
                let mut all_vars = vec![bv.clone()];
                all_vars.extend(other_vars.iter().cloned());
                if let Ok((vo, eb)) = ExprBindings::from_slices(&all_vars, &[], &[]) {
                    let aff_opt = match run_shigure_guarded(ir, ctx.control, || {
                        polyexpr_to_affine_row(&pe, &eb, &vo, domain)
                    }) {
                        Ok(Ok(opt)) => opt,
                        Ok(Err(PolyLowerError::Cancelled { signal, detail })) => {
                            return Ok(Err(EvalError::interrupted(signal, detail)));
                        }
                        Ok(Err(PolyLowerError::ResourceLimitExceeded { info, detail })) => {
                            return Ok(Err(EvalError::resource_limit(info, detail)));
                        }
                        Ok(Err(PolyLowerError::UnsupportedCoeffDomain(msg))) => {
                            return Ok(Err(EvalError::undetermined(
                                UndeterminedCode::UnsupportedCoeffRing,
                                msg,
                            )));
                        }
                        Ok(Err(PolyLowerError::Unobserved(slots))) => {
                            let msg = format!(
                                "unobserved slot(s) in correspondence lift: {}",
                                slots.iter().cloned().collect::<Vec<_>>().join(", ")
                            );
                            let keys = crate::shigure_bridge::raw_slots_to_keys(
                                snap_opt.map(|s| s.id.as_str()),
                                &slots,
                            );
                            return Ok(Err(EvalError::undetermined_with_missing(
                                UndeterminedCode::UnobservedDependency,
                                msg,
                                keys,
                            )));
                        }
                        Ok(Err(_)) => None,
                        Err(e) => return Ok(Err(e)),
                    };
                    if let Some((coeffs, neg_beta)) = aff_opt
                        && let Some(inv_pe) = invert_affine_with_shared(
                            domain,
                            &coeffs[0],
                            &neg_beta,
                            &av,
                            &other_vars,
                            &coeffs[1..],
                        )
                    {
                        backward.insert(bv.clone(), inv_pe);
                    }
                }
            }
        }
    }
    if forward.is_empty() {
        return Ok(Ok(None));
    }
    if forward.len() != after_internal.len() || backward.len() != before_internal.len() {
        return Ok(Err(EvalError::invalid(format!(
            "correspondence `{}` lift mapping cannot be completely inverted onto before internal variables",
            corr.qname
        ))));
    }
    Ok(Ok(Some(StrictIsoWitnessSpec { forward, backward })))
}

fn invert_affine_with_shared(
    domain: &CoeffDomain,
    alpha: &ScalarLit,
    neg_beta: &ScalarLit,
    av: &str,
    other_vars: &[String],
    other_coeffs: &[ScalarLit],
) -> Option<PolyExpr> {
    match (domain, alpha, neg_beta) {
        (CoeffDomain::Q, ScalarLit::Q { num: an, den: ad }, ScalarLit::Q { num: bn, den: bd }) => {
            let a = Rat::new(an.clone(), ad.clone())?;
            if a.num().clone() == BigInt::from(0) {
                return None;
            }
            let neg_b = Rat::new(bn.clone(), bd.clone())?;
            let beta = -neg_b;
            let inv_a = a.inv()?;
            let c0 = -(&beta * &inv_a);
            let a_lit = ScalarLit::rat(inv_a.num().clone(), inv_a.den().clone())?;
            let c0_lit = ScalarLit::rat(c0.num().clone(), c0.den().clone())?;
            let mut expr = PolyExpr::Const(a_lit) * PolyExpr::state(av) + PolyExpr::Const(c0_lit);
            for (ov, oc) in other_vars.iter().zip(other_coeffs.iter()) {
                let ScalarLit::Q { num: on, den: od } = oc else {
                    return None;
                };
                let c = Rat::new(on.clone(), od.clone())?;
                if c.num().clone() != BigInt::from(0) {
                    let ratio = &c * &inv_a;
                    let r_lit = ScalarLit::rat(ratio.num().clone(), ratio.den().clone())?;
                    expr = expr - (PolyExpr::Const(r_lit) * PolyExpr::state(ov));
                }
            }
            Some(expr)
        }
        (
            CoeffDomain::Fp(m),
            ScalarLit::Fp { value: av_n, .. },
            ScalarLit::Fp { value: nb_n, .. },
        ) => {
            let p_i = BigInt::from(m.clone());
            let a_i = BigInt::from(av_n.clone());
            if a_i == BigInt::from(0) {
                return None;
            }
            let inv_a = mod_inv(&a_i, &p_i)?;
            let c0 = (BigInt::from(nb_n.clone()) * &inv_a).mod_floor(&p_i);
            let inv_lit = ScalarLit::fp(inv_a.clone(), m.clone())?;
            let c0_lit = ScalarLit::fp(c0, m.clone())?;
            let mut expr = PolyExpr::Const(inv_lit) * PolyExpr::state(av) + PolyExpr::Const(c0_lit);
            for (ov, oc) in other_vars.iter().zip(other_coeffs.iter()) {
                let ScalarLit::Fp { value: ov_n, .. } = oc else {
                    return None;
                };
                let ratio = (BigInt::from(ov_n.clone()) * &inv_a).mod_floor(&p_i);
                if ratio != BigInt::from(0) {
                    let r_lit = ScalarLit::fp(ratio, m.clone())?;
                    expr = expr - (PolyExpr::Const(r_lit) * PolyExpr::state(ov));
                }
            }
            Some(expr)
        }
        _ => None,
    }
}

fn mod_inv(a: &BigInt, m: &BigInt) -> Option<BigInt> {
    let mut t = BigInt::from(0);
    let mut newt = BigInt::from(1);
    let mut r = m.clone();
    let mut newr = a.mod_floor(m);
    while newr != BigInt::from(0) {
        let q = &r / &newr;
        let next_t = &t - &q * &newt;
        t = newt;
        newt = next_t;
        let next_r = &r - &q * &newr;
        r = newr;
        newr = next_r;
    }
    if r != BigInt::from(1) {
        return None;
    }
    Some(t.mod_floor(m))
}
