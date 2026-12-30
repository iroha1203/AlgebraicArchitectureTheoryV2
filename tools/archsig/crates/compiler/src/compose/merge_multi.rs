//! `compose --merge` 拡張（3 本+ PR `triple_lift` / 3 パッチ+ `nonabelian_overlap` 自動対称群閉包）。

pub use crate::compose::merge_overlap::run_merge_nonabelian_overlap;

use crate::compose::merge::load_overlays_from_handles;
use crate::compose::{
    ComposeRequest, ComposeUndetArgs, ShigureComposeArgs, extend_inv_params,
    finalize_compose_undet, handle_compose_shigure_outcome, resolve_change_ir, zero_lit_domain,
};
use crate::poly_lower::{PolyLowerEnv, detect_coeff_domain, scalar_from_typed_ir_value};
use crate::shigure_bridge::{
    CompileCtx, eval_err_to_ir, handle_eval_err_or_undet, run_shigure_guarded,
    run_shigure_validated,
};
use crate::solve::lower_expr::{
    MutableScanCtx, WhenEvalResult, eval_fixed_when, expr_touches_mutable_or_search,
};
use archsig_eval::verify_eval::resolve_target_snapshot;
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, FieldState, InvariantRole, IrResult, ProofScopeKind,
    ResponseEnvelope, SnapshotOverlay, UndeterminedCode, WireJson,
};
use archsig_shigure::ir::multi_lift::{
    MultiLiftLawSpec, MultiLiftNamedVecSpec, MultiLiftTaskSpec, MultiLiftTripleSpec,
    validate_multi_lift_task,
};
use archsig_shigure::ir::provenance::MathClause;
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr};
use archsig_shigure::solve_multi_lift_task;
use std::collections::{BTreeMap, BTreeSet};

pub fn run_merge_triple_lift_with_preloaded(
    ctx: &CompileCtx<'_>,
    canon: &str,
    cache_key: Option<&CommandCacheKey>,
    req: &ComposeRequest,
    preloaded: Option<(Vec<SnapshotOverlay>, String)>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let ComposeRequest::Merge {
        handles,
        snapshots,
        change,
        law_module,
        ..
    } = req
    else {
        return Err(archsig_ir::IrError::usage(
            "invalid_mode",
            "expected Merge compose mode",
        ));
    };
    let backends = vec![BackendKind::MultiLift];
    let mut inputs_pairs = vec![
        ("mode", WireJson::Str("merge_triple_lift".to_owned())),
        (
            "handles",
            WireJson::Arr(handles.iter().cloned().map(WireJson::Str).collect()),
        ),
    ];
    if let Some(lm) = law_module {
        inputs_pairs.push(("law_module", WireJson::Str(lm.clone())));
    }
    let inputs_doc = WireJson::obj(inputs_pairs);
    let (overlays, auto_snap) = match preloaded {
        Some(v) => v,
        None => load_overlays_from_handles(ctx, handles)?,
    };
    let snap_id = if let Some(explicit) = snapshots.first() {
        resolve_target_snapshot(ctx.ir, Some(explicit)).map_err(eval_err_to_ir)?
    } else {
        auto_snap
    };
    let snap = &ctx.ir.object_model.snapshots[&snap_id];

    // 3 方向以上の --merge でも、triple_lift へ進む前に全ハンドル間の同一スロット衝突を必ず検査する（A4-1）
    if let Some(conflict_res) = check_multi_handle_slot_conflicts(MultiConflictCheckArgs {
        ctx,
        canon,
        cache_key,
        snap_id: &snap_id,
        snap,
        handles,
        overlays: &overlays,
        inputs_doc: &inputs_doc,
    })? {
        return Ok(conflict_res);
    }

    // 周囲調整空間: --change があれば its allows 対象、無ければ全 PR の変更フィールド和集合
    let mut ambient_type_fields: BTreeSet<(String, String)> = BTreeSet::new();
    let mut ambient_slots: BTreeSet<(String, String)> = BTreeSet::new();
    if let Some(ch_name) = change {
        let ch = resolve_change_ir(ctx.ir, ch_name)?;
        let allowed_refs: BTreeSet<(&str, &str)> = ch
            .allows
            .iter()
            .map(|a| (a.type_field.0.as_str(), a.type_field.1.as_str()))
            .collect();
        for a in &ch.allows {
            ambient_type_fields.insert(a.type_field.clone());
        }
        for (sid, subj) in &snap.subjects {
            for fname in subj.fields.keys() {
                if allowed_refs.contains(&(subj.type_qname.as_str(), fname.as_str())) {
                    ambient_slots.insert((sid.clone(), fname.clone()));
                }
            }
        }
    }
    for ov in &overlays {
        for (sid, fld) in ov.override_keys() {
            ambient_slots.insert((sid.clone(), fld.clone()));
            if let Some(s) = snap.subjects.get(sid) {
                ambient_type_fields.insert((s.type_qname.clone(), fld.clone()));
            }
        }
    }
    if ambient_slots.is_empty() {
        return finalize_compose_undet(
            ctx,
            ComposeUndetArgs {
                canon,
                cache_key,
                backends,
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: "no adjustable field slots found for triple_lift merge".to_owned(),
                locations: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
            },
        );
    }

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
    for inv in &req_invs {
        if !inv.scalar_params.is_empty() || inv.entity_params.len() != 1 {
            return run_merge_multi_concrete_fallback(
                ctx,
                MergeConcreteFallbackArgs {
                    canon,
                    cache_key,
                    snap_id: &snap_id,
                    snap,
                    handles,
                    overlays: &overlays,
                    law_module: law_module.as_deref(),
                    inputs_doc,
                },
                &format!(
                    "triple_lift requires 1 entity param and 0 scalar params on invariant `{}`",
                    inv.qname
                ),
            );
        }
    }
    let inv_bodies: Vec<_> = req_invs.iter().map(|i| &i.body).collect();
    let mut inv_params = Vec::new();
    extend_inv_params(&req_invs, &mut inv_params);
    let domain = if inv_bodies.is_empty() {
        CoeffDomain::Q
    } else {
        match detect_coeff_domain(&inv_bodies, &inv_params, ctx.ir) {
            Ok(d) => d,
            Err(e) => {
                return run_merge_multi_concrete_fallback(
                    ctx,
                    MergeConcreteFallbackArgs {
                        canon,
                        cache_key,
                        snap_id: &snap_id,
                        snap,
                        handles,
                        overlays: &overlays,
                        law_module: law_module.as_deref(),
                        inputs_doc,
                    },
                    &e.message(),
                );
            }
        }
    };
    if matches!(domain, CoeffDomain::Z) {
        return run_merge_multi_concrete_fallback(
            ctx,
            MergeConcreteFallbackArgs {
                canon,
                cache_key,
                snap_id: &snap_id,
                snap,
                handles,
                overlays: &overlays,
                law_module: law_module.as_deref(),
                inputs_doc,
            },
            "triple_lift requires field coefficients (Q or Fp(p)), got Z",
        );
    }

    let mut vars = Vec::new();
    let mut slot_to_var = BTreeMap::new();
    let mut base_point = BTreeMap::new();
    let mut slot_tys = BTreeMap::new();
    let mut unobserved = Vec::new();

    for (idx, (sid, fld)) in ambient_slots.iter().enumerate() {
        let vname = format!("x_{idx}");
        let Some(subj) = snap.subjects.get(sid) else {
            continue;
        };
        let Some(fstate) = subj.fields.get(fld) else {
            continue;
        };
        match fstate {
            FieldState::Known { value, ty, .. } => {
                let Some(lit) = scalar_from_typed_ir_value(value, ty, &domain) else {
                    return run_merge_multi_concrete_fallback(
                        ctx,
                        MergeConcreteFallbackArgs {
                            canon,
                            cache_key,
                            snap_id: &snap_id,
                            snap,
                            handles,
                            overlays: &overlays,
                            law_module: law_module.as_deref(),
                            inputs_doc,
                        },
                        &format!("slot `{sid}.{fld}` is not scalar in `{domain}`"),
                    );
                };
                vars.push(vname.clone());
                slot_to_var.insert((sid.clone(), fld.clone()), vname.clone());
                base_point.insert(vname, lit);
                slot_tys.insert((sid.clone(), fld.clone()), ty.clone());
            }
            _ => {
                unobserved.push(format!("{snap_id}.{sid}.{fld}"));
            }
        }
    }

    if vars.is_empty() {
        if !unobserved.is_empty() {
            let key_set = crate::shigure_bridge::raw_slots_to_keys(Some(&snap_id), &unobserved);
            let missing_slots =
                crate::shigure_bridge::slot_keys_to_missing_slots(ctx.ir, &snap_id, &key_set);
            let detail = format!(
                "unobserved slot(s) in triple_lift: {}",
                unobserved.join(", ")
            );
            return crate::shigure_bridge::finalize_compute_outcome(
                ctx,
                cache_key,
                crate::shigure_bridge::ComputeOutcomeArgs {
                    command: "compose",
                    canonical_args: canon,
                    verdict: archsig_ir::Verdict::Undetermined,
                    interrupt_kind: None,
                    summary: detail.clone(),
                    findings: vec![crate::shigure_bridge::make_undetermined_finding(
                        "f_triple_lift_unobserved",
                        UndeterminedCode::UnobservedDependency,
                        detail.clone(),
                        detail.clone(),
                        &missing_slots,
                    )],
                    candidates: Vec::new(),
                    missing_slots,
                    next_actions: Vec::new(),
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    backends_used: backends,
                    applicability_satisfied: false,
                    bounded: true,
                    vacuously_true_empty_fiber: false,
                    reevaluation_verified: false,
                    caveat: detail,
                    applicability_checks: Vec::new(),
                    certificates: BTreeMap::new(),
                    reevaluation_doc: archsig_ir::WireJson::obj([(
                        "checked",
                        archsig_ir::WireJson::Bool(false),
                    )]),
                    inputs_doc,
                },
            );
        }
        return finalize_compose_undet(
            ctx,
            ComposeUndetArgs {
                canon,
                cache_key,
                backends,
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: "no observed numeric slots available for triple_lift merge".to_owned(),
                locations: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
            },
        );
    }

    let mut laws = Vec::new();
    for inv in &req_invs {
        let (ep_name, ep_ty) = &inv.entity_params[0];
        let Some(tq) = ep_ty.target_qname() else {
            return finalize_compose_undet(
                ctx,
                ComposeUndetArgs {
                    canon,
                    cache_key,
                    backends,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail: format!(
                        "invariant `{}` has non-entity parameter `{ep_name}`",
                        inv.qname
                    ),
                    locations: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                },
            );
        };
        for (sid, subj) in &snap.subjects {
            if subj.type_qname != tq {
                continue;
            }
            if let Some(wexpr) = &inv.when_expr {
                let tup = BTreeMap::from([(ep_name.clone(), sid.clone())]);
                if expr_touches_mutable_or_search(
                    wexpr,
                    &MutableScanCtx {
                        ir: ctx.ir,
                        module_name: &inv.module,
                        using_schemas: &snap.using_schemas,
                        entity_params: &inv.entity_params,
                        search_vars: &[],
                        mutable_type_fields: &ambient_type_fields,
                    },
                ) {
                    return finalize_compose_undet(
                        ctx,
                        ComposeUndetArgs {
                            canon,
                            cache_key,
                            backends,
                            scope_kind: ProofScopeKind::ExactAlgebraicModel,
                            code: UndeterminedCode::ApplicabilityConditionNotMet,
                            detail: format!(
                                "triple_lift invariant `{}` when-guard touches mutable slot(s)",
                                inv.qname
                            ),
                            locations: Vec::new(),
                            next_actions: Vec::new(),
                            inputs_doc,
                        },
                    );
                }
                match eval_fixed_when(
                    ctx.ir,
                    &snap_id,
                    &inv.module,
                    snap,
                    wexpr,
                    &tup,
                    ctx.control,
                ) {
                    WhenEvalResult::True => {}
                    WhenEvalResult::False => continue,
                    WhenEvalResult::Missing { slots, .. } => {
                        for k in slots {
                            unobserved.push(format!(
                                "{snap_id}.{}.{}",
                                k.subject,
                                k.display_field()
                            ));
                        }
                        continue;
                    }
                    WhenEvalResult::Interrupted(signal, detail) => {
                        return crate::shigure_bridge::finalize_interrupted(
                            ctx, "compose", canon, signal, detail, backends, inputs_doc,
                        );
                    }
                    WhenEvalResult::Undetermined {
                        code,
                        limit_info,
                        detail,
                    } => {
                        return crate::compose::finalize_compose_undet_with_limit(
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
                        );
                    }
                    WhenEvalResult::Invalid(msg) => {
                        return finalize_compose_undet(
                            ctx,
                            ComposeUndetArgs {
                                canon,
                                cache_key,
                                backends,
                                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                                code: UndeterminedCode::ApplicabilityConditionNotMet,
                                detail: msg,
                                locations: Vec::new(),
                                next_actions: Vec::new(),
                                inputs_doc,
                            },
                        );
                    }
                }
            }
            let mut field_vars = BTreeMap::new();
            for (fname, fstate) in &subj.fields {
                if let Some(vn) = slot_to_var.get(&(sid.clone(), fname.clone())) {
                    field_vars.insert((ep_name.clone(), fname.clone()), PolyExpr::state(vn));
                } else {
                    let is_missing = fstate.is_missing();
                    if is_missing {
                        if inv.support_fields.contains(&(tq.to_owned(), fname.clone())) {
                            let full = format!("{snap_id}.{sid}.{fname}");
                            if !unobserved.contains(&full) {
                                unobserved.push(full.clone());
                            }
                            field_vars.insert(
                                (ep_name.clone(), fname.clone()),
                                PolyExpr::Unobserved {
                                    slot: full,
                                    origin: None,
                                },
                            );
                        }
                    } else if let FieldState::Known { value, ty, .. } = fstate
                        && let Some(lit) = scalar_from_typed_ir_value(value, ty, &domain)
                    {
                        field_vars
                            .insert((ep_name.clone(), fname.clone()), PolyExpr::constant(lit));
                    }
                }
            }
            let env = PolyLowerEnv {
                ir: ctx.ir,
                snapshot_id: Some(&snap_id),
                domain: domain.clone(),
                var_polys: BTreeMap::new(),
                entity_params: BTreeSet::from([ep_name.clone()]),
                field_vars,
                post_field_vars: BTreeMap::new(),
                arg_vars: BTreeMap::new(),
            };
            let eqs = match crate::poly_lower::formula_to_poly_equations(&inv.body, &env) {
                Ok(v) => v,
                Err(e) => {
                    if !matches!(
                        e,
                        crate::poly_lower::PolyLowerError::NonPolynomial(_)
                            | crate::poly_lower::PolyLowerError::EqualityExpected(_)
                            | crate::poly_lower::PolyLowerError::Nonlinear(_)
                    ) {
                        return crate::shigure_bridge::handle_eval_error(
                            ctx,
                            crate::shigure_bridge::EvalErrorHandleArgs {
                                command: "compose",
                                canonical_args: canon,
                                cache_key: None,
                                snap_id: Some(&snap_id),
                                backends_used: backends,
                                inputs_doc,
                            },
                            crate::shigure_bridge::poly_lower_err_to_eval_err(
                                Some(&snap_id),
                                e,
                                UndeterminedCode::ApplicabilityConditionNotMet,
                                &format!("invariant `{}`", inv.qname),
                            ),
                        );
                    }
                    return run_merge_multi_concrete_fallback(
                        ctx,
                        MergeConcreteFallbackArgs {
                            canon,
                            cache_key,
                            snap_id: &snap_id,
                            snap,
                            handles,
                            overlays: &overlays,
                            law_module: law_module.as_deref(),
                            inputs_doc,
                        },
                        &format!(
                            "invariant `{}` lowering failed for triple_lift: {}",
                            inv.qname,
                            e.message()
                        ),
                    );
                }
            };
            for (ei, poly) in eqs.into_iter().enumerate() {
                laws.push(MultiLiftLawSpec {
                    name: format!("{}_{}_{ei}", inv.qname, sid),
                    poly,
                });
            }
        }
    }

    let mut directions = Vec::with_capacity(overlays.len());
    let mut missing_override_keys: BTreeSet<archsig_eval::SlotKey> = BTreeSet::new();
    for (hi, ov) in overlays.iter().enumerate() {
        let mut values = BTreeMap::new();
        for (slot_key, vname) in &slot_to_var {
            let b = base_point[vname].clone();
            let diff = match ov.get_override_key(slot_key) {
                Some(archsig_ir::OverlayEntry::Missing) => {
                    missing_override_keys.insert(archsig_eval::SlotKey::from_display_field(
                        &snap_id,
                        &slot_key.0,
                        &slot_key.1,
                    ));
                    zero_lit_domain(&domain)
                }
                Some(archsig_ir::OverlayEntry::Known(val)) => {
                    if let Some(ty) = slot_tys.get(slot_key)
                        && let Some(lit) = scalar_from_typed_ir_value(val, ty, &domain)
                    {
                        lit.sub_in(&b, &domain)
                            .unwrap_or_else(|_| zero_lit_domain(&domain))
                    } else {
                        return run_merge_multi_concrete_fallback(
                            ctx,
                            MergeConcreteFallbackArgs {
                                canon,
                                cache_key,
                                snap_id: &snap_id,
                                snap,
                                handles,
                                overlays: &overlays,
                                law_module: law_module.as_deref(),
                                inputs_doc,
                            },
                            &format!(
                                "overlay override `{}.{}` is not scalar in `{domain}`",
                                slot_key.0, slot_key.1
                            ),
                        );
                    }
                }
                None => zero_lit_domain(&domain),
            };
            values.insert(vname.clone(), diff);
        }
        directions.push(MultiLiftNamedVecSpec {
            id: format!("pr_{hi}"),
            values,
        });
    }
    if !missing_override_keys.is_empty() {
        let missing_slots = crate::shigure_bridge::slot_keys_to_missing_slots(
            ctx.ir,
            &snap_id,
            &missing_override_keys,
        );
        return crate::shigure_bridge::finalize_undetermined_outcome(
            ctx,
            cache_key,
            crate::shigure_bridge::UndeterminedOutcomeArgs {
                command: "compose",
                canonical_args: canon,
                code: UndeterminedCode::UnobservedDependency,
                detail: "triple_lift merge overlay assigns missing to ambient slot(s)".to_owned(),
                backends_used: backends,
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: false,
                missing_slots,
                next_actions: Vec::new(),
                inputs_doc,
                limit_info: None,
            },
        );
    }

    let prov = crate::shigure_bridge::build_shigure_provenance_or_fallback(
        ctx.ir,
        None,
        vec![MathClause::AatCh12Thm12Dot16],
    );
    let spec = MultiLiftTaskSpec {
        name: "compose_triple_lift".to_owned(),
        coeff_domain: domain,
        provenance: prov,
        triple_lift: Some(MultiLiftTripleSpec {
            vars,
            laws,
            base_point,
            directions,
        }),
        nonabelian_overlap: None,
        future_req: None,
        unobserved_slots: unobserved,
    };
    let checked = match run_shigure_validated(ctx.ir, ctx.control, "multi_lift_validation", || {
        validate_multi_lift_task(spec)
    }) {
        Ok(c) => c,
        Err(archsig_eval::EvalError::Invalid(detail)) => {
            return finalize_compose_undet(
                ctx,
                ComposeUndetArgs {
                    canon,
                    cache_key,
                    backends,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail: format!("multi_lift task validation failed: {detail}"),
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
    let sh_out = match run_shigure_guarded(ctx.ir, ctx.control, || solve_multi_lift_task(&checked))
    {
        Ok(o) => o,
        Err(e) => {
            return crate::compose::eval_err_to_compose_interrupted_or_ir(
                ctx, canon, backends, inputs_doc, e,
            );
        }
    };

    finalize_merge_triple_lift_outcome(
        ctx,
        MergeTripleLiftFinalArgs {
            canon,
            cache_key,
            snap_id,
            snap,
            handles,
            overlays: &overlays,
            law_module: law_module.clone(),
            backends,
            inputs_doc,
            sh_out,
        },
    )
}

struct MergeTripleLiftFinalArgs<'a> {
    canon: &'a str,
    cache_key: Option<&'a CommandCacheKey>,
    snap_id: String,
    snap: &'a archsig_ir::IrSnapshot,
    handles: &'a [String],
    overlays: &'a [SnapshotOverlay],
    law_module: Option<String>,
    backends: Vec<BackendKind>,
    inputs_doc: WireJson,
    sh_out: archsig_shigure::ir::result::SolverOutcome,
}

fn finalize_merge_triple_lift_outcome(
    ctx: &CompileCtx<'_>,
    args: MergeTripleLiftFinalArgs<'_>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let MergeTripleLiftFinalArgs {
        canon,
        cache_key,
        snap_id,
        snap,
        handles,
        overlays,
        law_module,
        backends,
        inputs_doc,
        sh_out,
    } = args;
    // 全枝のオーバーレイを合成した具体スロット更新を構築する（updates/assignments の実体化 + 独立再評価用）
    let mut merged_overrides: BTreeMap<(String, String), archsig_ir::IrValue> = BTreeMap::new();
    for ov in overlays {
        for key @ (sid, fld) in ov.override_keys() {
            if let Some(archsig_ir::OverlayEntry::Known(v)) = ov.get_override_key(key) {
                let resolved = v.resolve_self_snap(&snap_id).into_owned();
                let base_val = snap
                    .subjects
                    .get(sid)
                    .and_then(|s| s.fields.get(fld))
                    .and_then(|fs| match fs {
                        FieldState::Known { value, .. } => {
                            Some(value.resolve_self_snap(&snap_id).into_owned())
                        }
                        FieldState::Missing { .. } => None,
                    });
                let changed = base_val
                    .as_ref()
                    .is_none_or(|bv| !archsig_eval::values_equal(&resolved, bv));
                if changed || !merged_overrides.contains_key(key) {
                    merged_overrides.insert(key.clone(), resolved);
                }
            }
        }
    }

    // triple_lift が Established を返しても、4 枝以上の高次コンフリクト（Borromean 等）を
    // 見逃さないよう合流後の具体状態に対して全対象不変条件を独立再評価する。
    if matches!(
        sh_out.verdict,
        archsig_shigure::ir::result::Verdict::Established
    ) {
        match crate::compose::merge::reevaluate_merged_overlay(
            ctx,
            crate::compose::merge::MergedReevalArgs {
                cache_key,
                canon,
                backends: backends.clone(),
                snap_id: &snap_id,
                merged_overrides: &merged_overrides,
                law_module: law_module.as_deref(),
                missing_finding_id: "f_triple_lift_reeval_missing",
                inputs_doc: inputs_doc.clone(),
            },
        )? {
            crate::compose::merge::MergedReevalOutcome::Established => {}
            crate::compose::merge::MergedReevalOutcome::Returned(out) => return Ok(out),
            crate::compose::merge::MergedReevalOutcome::Refuted(inv_refuted) => {
                let findings: Vec<archsig_ir::Finding> = inv_refuted
                    .iter()
                    .enumerate()
                    .map(|(i, msg)| archsig_ir::Finding {
                        id: format!("compose.triple_lift.reeval_refuted.{i}"),
                        kind: archsig_ir::FindingKind::Obstruction,
                        severity: archsig_ir::Severity::Blocking,
                        code: archsig_ir::FindingCode::Domain(
                            archsig_ir::DomainFindingCode::MergedInvariantViolated,
                        ),
                        title: msg.clone(),
                        detail: WireJson::obj([
                            ("detail", WireJson::Str(msg.clone())),
                            ("snapshot", WireJson::Str(snap_id.clone())),
                            (
                                "handles",
                                WireJson::Arr(handles.iter().cloned().map(WireJson::Str).collect()),
                            ),
                        ]),
                        locations: Vec::new(),
                    })
                    .collect();
                let mut certs = BTreeMap::new();
                certs.insert("multi_lift".to_owned(), sh_out.to_json());
                return crate::shigure_bridge::finalize_compute_outcome(
                    ctx,
                    cache_key,
                    crate::shigure_bridge::ComputeOutcomeArgs {
                        command: "compose",
                        canonical_args: canon,
                        verdict: archsig_ir::Verdict::Refuted,
                        interrupt_kind: None,
                        summary: format!(
                            "triple_lift merge across {} PR handle(s) refuted by merged invariant re-evaluation ({} violation(s))",
                            handles.len(),
                            inv_refuted.len()
                        ),
                        findings,
                        candidates: Vec::new(),
                        missing_slots: Vec::new(),
                        next_actions: vec![archsig_ir::NextAction::AskHuman {
                            gate: archsig_ir::HumanGate::ReviewConstraintsOrScope,
                            options: vec!["re_solve_jointly".to_owned(), "drop_branch".to_owned()],
                            reason: "joint merged state violates required invariant(s)".to_owned(),
                        }],
                        scope_kind: ProofScopeKind::ExactAlgebraicModel,
                        backends_used: backends,
                        applicability_satisfied: true,
                        bounded: true,
                        vacuously_true_empty_fiber: false,
                        reevaluation_verified: true,
                        caveat: "independent merged invariant re-evaluation refuted joint state"
                            .to_owned(),
                        applicability_checks: crate::shigure_bridge::shigure_checks_to_ir(
                            &sh_out.applicability,
                        ),
                        certificates: certs,
                        reevaluation_doc: WireJson::obj([
                            ("checked", WireJson::Bool(true)),
                            ("violations", WireJson::Nat(inv_refuted.len() as u64)),
                        ]),
                        inputs_doc,
                    },
                );
            }
        }
    }

    let assign_wire: Vec<WireJson> = merged_overrides
        .iter()
        .map(|((sub, fld), val)| {
            WireJson::obj([
                ("subject", WireJson::Str(sub.clone())),
                ("field", WireJson::Str(fld.clone())),
                ("value", archsig_ir::overlay::encode_ir_value(val)),
            ])
        })
        .collect();
    let merged_overlay_wire = WireJson::obj([
        ("snapshot", WireJson::Str(snap_id.clone())),
        ("assignments", WireJson::Arr(assign_wire.clone())),
    ]);
    let cand_payload = WireJson::obj([
        ("snapshot", WireJson::Str(snap_id.clone())),
        ("assignments", WireJson::Arr(assign_wire)),
        ("triple_lift", sh_out.to_json()),
    ]);
    let summary = format!(
        "triple_lift merge across {} PR handle(s): {}",
        handles.len(),
        sh_out.verdict.wire()
    );
    let cands = if matches!(
        sh_out.verdict,
        archsig_shigure::ir::result::Verdict::Established
    ) {
        vec![CandidateEntry {
            index: 0,
            kind: "triple_lift_solution".to_owned(),
            label: summary.clone(),
            cost: None,
            payload: cand_payload,
        }]
    } else {
        Vec::new()
    };
    let mut findings = Vec::new();
    if matches!(
        sh_out.verdict,
        archsig_shigure::ir::result::Verdict::Refuted
    ) {
        findings.push(archsig_ir::Finding {
            id: "compose.triple_lift.refuted".to_owned(),
            kind: archsig_ir::FindingKind::Obstruction,
            severity: archsig_ir::Severity::Blocking,
            code: archsig_ir::FindingCode::Domain(archsig_ir::DomainFindingCode::MergeSlotConflict),
            title: format!(
                "triple_lift merge across {} PR handle(s) has no consistent joint lift",
                handles.len()
            ),
            detail: WireJson::obj([
                (
                    "detail",
                    WireJson::Str(format!(
                        "triple_lift obstruction on snapshot `{snap_id}` across {} handle(s)",
                        handles.len()
                    )),
                ),
                ("snapshot", WireJson::Str(snap_id.clone())),
                (
                    "handles",
                    WireJson::Arr(handles.iter().cloned().map(WireJson::Str).collect()),
                ),
            ]),
            locations: Vec::new(),
        });
    }
    let mut extra_certs = BTreeMap::new();
    if matches!(
        sh_out.verdict,
        archsig_shigure::ir::result::Verdict::Established
    ) {
        extra_certs.insert("merged_overlay".to_owned(), merged_overlay_wire);
    }
    handle_compose_shigure_outcome(
        ctx,
        ShigureComposeArgs {
            canon,
            cache_key,
            backends,
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            summary,
            candidates: cands,
            findings,
            next_actions: Vec::new(),
            extra_certs,
            inputs_doc,
            snap_id: Some(&snap_id),
            bounded: true,
            reevaluation_verified: matches!(
                sh_out.verdict,
                archsig_shigure::ir::result::Verdict::Established
            ),
        },
        &sh_out,
    )
}

struct MultiConflictCheckArgs<'a> {
    ctx: &'a CompileCtx<'a>,
    canon: &'a str,
    cache_key: Option<&'a CommandCacheKey>,
    snap_id: &'a str,
    snap: &'a archsig_ir::IrSnapshot,
    handles: &'a [String],
    overlays: &'a [SnapshotOverlay],
    inputs_doc: &'a WireJson,
}

fn check_multi_handle_slot_conflicts(
    args: MultiConflictCheckArgs<'_>,
) -> IrResult<Option<(ResponseEnvelope, EvidenceDoc)>> {
    use archsig_eval::{format_ir_value, values_equal};
    use archsig_ir::{
        DomainFindingCode, Finding, FindingCode, FindingKind, HumanGate, NextAction, Severity,
        Verdict,
    };

    let mut all_slots: BTreeSet<(String, String)> = BTreeSet::new();
    for ov in args.overlays {
        all_slots.extend(ov.override_keys().cloned());
    }

    let mut findings = Vec::new();
    let mut conflict_summaries = Vec::new();
    let mut missing_keys: BTreeSet<archsig_eval::SlotKey> = BTreeSet::new();
    for key @ (sid, fld) in &all_slots {
        let base_val = match args.snap.subjects.get(sid).and_then(|s| s.fields.get(fld)) {
            Some(FieldState::Known { value, .. }) => {
                Some(value.resolve_self_snap(args.snap_id).into_owned())
            }
            Some(FieldState::Missing { .. }) => {
                missing_keys.insert(archsig_eval::SlotKey::new(args.snap_id, sid, fld));
                None
            }
            None => None,
        };
        let mut slot_has_missing_overlay = false;
        let mut modifiers: Vec<(usize, archsig_ir::IrValue)> = Vec::new();
        for (idx, ov) in args.overlays.iter().enumerate() {
            match ov.get_override_key(key) {
                Some(archsig_ir::OverlayEntry::Missing) => {
                    slot_has_missing_overlay = true;
                    missing_keys.insert(archsig_eval::SlotKey::new(args.snap_id, sid, fld));
                }
                Some(archsig_ir::OverlayEntry::Known(v)) => {
                    let resolved = v.resolve_self_snap(args.snap_id).into_owned();
                    if let Some(b) = &base_val
                        && !values_equal(b, &resolved)
                    {
                        modifiers.push((idx, resolved));
                    }
                }
                None => {}
            }
        }
        if base_val.is_none() || slot_has_missing_overlay {
            continue;
        }
        for a_i in 0..modifiers.len() {
            for b_i in (a_i + 1)..modifiers.len() {
                let (hi, va) = &modifiers[a_i];
                let (hj, vb) = &modifiers[b_i];
                if !values_equal(va, vb) {
                    let ha = args.handles.get(*hi).map_or("handle_a", String::as_str);
                    let hb = args.handles.get(*hj).map_or("handle_b", String::as_str);
                    let va_s = format_ir_value(va);
                    let vb_s = format_ir_value(vb);
                    let msg = format!(
                        "slot `{sid}.{fld}` modified differently by `{ha}` ({va_s}) and `{hb}` ({vb_s})"
                    );
                    let idx_f = findings.len();
                    findings.push(Finding {
                        id: format!("f_merge_multi_conflict_{idx_f}"),
                        kind: FindingKind::Conflict,
                        severity: Severity::Blocking,
                        code: FindingCode::Domain(DomainFindingCode::MergeSlotConflict),
                        title: msg.clone(),
                        detail: WireJson::obj([
                            ("detail", WireJson::Str(msg.clone())),
                            ("subject", WireJson::Str(sid.clone())),
                            ("field", WireJson::Str(fld.clone())),
                            ("handle_a", WireJson::Str(ha.to_owned())),
                            ("handle_b", WireJson::Str(hb.to_owned())),
                            ("value_a", WireJson::Str(va_s)),
                            ("value_b", WireJson::Str(vb_s)),
                        ]),
                        locations: Vec::new(),
                    });
                    conflict_summaries.push(msg);
                }
            }
        }
    }

    if findings.is_empty() {
        if !missing_keys.is_empty() {
            let missing_slots = crate::shigure_bridge::slot_keys_to_missing_slots(
                args.ctx.ir,
                args.snap_id,
                &missing_keys,
            );
            let detail = format!(
                "multi-handle merge requires baseline observation on {} slot(s) before deciding conflict",
                missing_slots.len()
            );
            let res = crate::shigure_bridge::finalize_compute_outcome(
                args.ctx,
                args.cache_key,
                crate::shigure_bridge::ComputeOutcomeArgs {
                    command: "compose",
                    canonical_args: args.canon,
                    verdict: Verdict::Undetermined,
                    interrupt_kind: None,
                    summary: detail.clone(),
                    findings: vec![crate::shigure_bridge::make_undetermined_finding(
                        "f_merge_multi_unobserved",
                        UndeterminedCode::UnobservedDependency,
                        detail.clone(),
                        detail.clone(),
                        &missing_slots,
                    )],
                    candidates: Vec::new(),
                    missing_slots,
                    next_actions: Vec::new(),
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    backends_used: vec![BackendKind::Localize, BackendKind::MultiLift],
                    applicability_satisfied: false,
                    bounded: false,
                    vacuously_true_empty_fiber: false,
                    reevaluation_verified: false,
                    caveat: detail,
                    applicability_checks: Vec::new(),
                    certificates: BTreeMap::new(),
                    reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
                    inputs_doc: args.inputs_doc.clone(),
                },
            )?;
            return Ok(Some(res));
        }
        return Ok(None);
    }

    let mut certs = BTreeMap::new();
    certs.insert(
        "merge_conflicts".to_owned(),
        WireJson::Arr(conflict_summaries.into_iter().map(WireJson::Str).collect()),
    );
    let summary = format!(
        "multi-handle merge refuted: {} slot conflict(s) across {} PR handle(s)",
        findings.len(),
        args.handles.len()
    );
    let res = crate::shigure_bridge::finalize_compute_outcome(
        args.ctx,
        args.cache_key,
        crate::shigure_bridge::ComputeOutcomeArgs {
            command: "compose",
            canonical_args: args.canon,
            verdict: Verdict::Refuted,
            interrupt_kind: None,
            summary,
            findings,
            candidates: Vec::new(),
            missing_slots: Vec::new(),
            next_actions: vec![NextAction::AskHuman {
                gate: HumanGate::ChooseAmongSolutions,
                options: args.handles.to_vec(),
                reason: "resolve conflicting slot modifications across merged PR handles"
                    .to_owned(),
            }],
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: vec![BackendKind::Localize, BackendKind::MultiLift],
            applicability_satisfied: true,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: true,
            caveat: "exact multi-handle slot overlap conflict detection".to_owned(),
            applicability_checks: Vec::new(),
            certificates: certs,
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
            inputs_doc: args.inputs_doc.clone(),
        },
    )?;
    Ok(Some(res))
}

struct MergeConcreteFallbackArgs<'a> {
    canon: &'a str,
    cache_key: Option<&'a CommandCacheKey>,
    snap_id: &'a str,
    snap: &'a archsig_ir::IrSnapshot,
    handles: &'a [String],
    overlays: &'a [SnapshotOverlay],
    law_module: Option<&'a str>,
    inputs_doc: WireJson,
}

fn run_merge_multi_concrete_fallback(
    ctx: &CompileCtx<'_>,
    args: MergeConcreteFallbackArgs<'_>,
    triple_lift_bypass_reason: &str,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let MergeConcreteFallbackArgs {
        canon,
        cache_key,
        snap_id,
        snap,
        handles,
        overlays,
        law_module,
        inputs_doc,
    } = args;
    let backends = vec![BackendKind::BasicEval];
    let mut merged_overrides: BTreeMap<(String, String), archsig_ir::IrValue> = BTreeMap::new();
    let mut missing_keys: Vec<archsig_eval::SlotKey> = Vec::new();
    for ov in overlays {
        for key @ (sid, fld) in ov.override_keys() {
            match ov.get_override_key(key) {
                Some(archsig_ir::OverlayEntry::Known(v)) => {
                    let resolved = v.resolve_self_snap(snap_id).into_owned();
                    let base_val = snap
                        .subjects
                        .get(sid)
                        .and_then(|s| s.fields.get(fld))
                        .and_then(|fs| match fs {
                            FieldState::Known { value, .. } => {
                                Some(value.resolve_self_snap(snap_id).into_owned())
                            }
                            FieldState::Missing { .. } => None,
                        });
                    let changed = base_val
                        .as_ref()
                        .is_none_or(|bv| !archsig_eval::values_equal(&resolved, bv));
                    if changed || !merged_overrides.contains_key(key) {
                        merged_overrides.insert(key.clone(), resolved);
                    }
                }
                Some(archsig_ir::OverlayEntry::Missing) => {
                    missing_keys.push(archsig_eval::SlotKey::from_display_field(snap_id, sid, fld));
                }
                None => {}
            }
        }
    }
    if !missing_keys.is_empty() {
        return finalize_compose_undet(
            ctx,
            ComposeUndetArgs {
                canon,
                cache_key,
                backends,
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                code: UndeterminedCode::UnobservedDependency,
                detail: format!(
                    "concrete 3+ branch merge encountered {} missing override slot(s)",
                    missing_keys.len()
                ),
                locations: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
            },
        );
    }

    match crate::compose::merge::reevaluate_merged_overlay(
        ctx,
        crate::compose::merge::MergedReevalArgs {
            cache_key,
            canon,
            backends: backends.clone(),
            snap_id,
            merged_overrides: &merged_overrides,
            law_module,
            missing_finding_id: "f_multi_merge_reeval_missing",
            inputs_doc: inputs_doc.clone(),
        },
    )? {
        crate::compose::merge::MergedReevalOutcome::Returned(out) => Ok(out),
        crate::compose::merge::MergedReevalOutcome::Refuted(inv_refuted) => {
            let findings: Vec<archsig_ir::Finding> = inv_refuted
                .iter()
                .enumerate()
                .map(|(i, msg)| archsig_ir::Finding {
                    id: format!("compose.multi_merge.reeval_refuted.{i}"),
                    kind: archsig_ir::FindingKind::Obstruction,
                    severity: archsig_ir::Severity::Blocking,
                    code: archsig_ir::FindingCode::Domain(
                        archsig_ir::DomainFindingCode::MergedInvariantViolated,
                    ),
                    title: msg.clone(),
                    detail: WireJson::obj([
                        ("detail", WireJson::Str(msg.clone())),
                        ("snapshot", WireJson::Str(snap_id.to_owned())),
                        (
                            "handles",
                            WireJson::Arr(handles.iter().cloned().map(WireJson::Str).collect()),
                        ),
                    ]),
                    locations: Vec::new(),
                })
                .collect();
            let mut certs = BTreeMap::new();
            certs.insert(
                "multi_merge_concrete".to_owned(),
                WireJson::obj([
                    ("snapshot", WireJson::Str(snap_id.to_owned())),
                    (
                        "triple_lift_bypass_reason",
                        WireJson::Str(triple_lift_bypass_reason.to_owned()),
                    ),
                    ("violations", WireJson::Nat(inv_refuted.len() as u64)),
                ]),
            );
            crate::shigure_bridge::finalize_compute_outcome(
                ctx,
                cache_key,
                crate::shigure_bridge::ComputeOutcomeArgs {
                    command: "compose",
                    canonical_args: canon,
                    verdict: archsig_ir::Verdict::Refuted,
                    interrupt_kind: None,
                    summary: format!(
                        "concrete merge across {} PR handle(s) refuted by merged invariant re-evaluation ({} violation(s))",
                        handles.len(),
                        inv_refuted.len()
                    ),
                    findings,
                    candidates: Vec::new(),
                    missing_slots: Vec::new(),
                    next_actions: vec![archsig_ir::NextAction::AskHuman {
                        gate: archsig_ir::HumanGate::ReviewConstraintsOrScope,
                        options: vec!["re_solve_jointly".to_owned(), "drop_branch".to_owned()],
                        reason: "joint merged state violates required invariant(s)".to_owned(),
                    }],
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    backends_used: backends,
                    applicability_satisfied: true,
                    bounded: false,
                    vacuously_true_empty_fiber: false,
                    reevaluation_verified: true,
                    caveat: "concrete union merge verified by independent invariant re-evaluation"
                        .to_owned(),
                    applicability_checks: Vec::new(),
                    certificates: certs,
                    reevaluation_doc: WireJson::obj([
                        ("checked", WireJson::Bool(true)),
                        ("violations", WireJson::Nat(inv_refuted.len() as u64)),
                    ]),
                    inputs_doc,
                },
            )
        }
        crate::compose::merge::MergedReevalOutcome::Established => {
            let assign_wire: Vec<WireJson> = merged_overrides
                .iter()
                .map(|((sub, fld), val)| {
                    WireJson::obj([
                        ("subject", WireJson::Str(sub.clone())),
                        ("field", WireJson::Str(fld.clone())),
                        ("value", archsig_ir::overlay::encode_ir_value(val)),
                    ])
                })
                .collect();
            let merged_overlay_wire = WireJson::obj([
                ("snapshot", WireJson::Str(snap_id.to_owned())),
                ("assignments", WireJson::Arr(assign_wire.clone())),
            ]);
            let summary = format!(
                "concrete merge across {} PR handle(s): established ({} assignment(s))",
                handles.len(),
                assign_wire.len()
            );
            let cand_payload = WireJson::obj([
                ("snapshot", WireJson::Str(snap_id.to_owned())),
                ("assignments", WireJson::Arr(assign_wire)),
                (
                    "triple_lift_bypass_reason",
                    WireJson::Str(triple_lift_bypass_reason.to_owned()),
                ),
            ]);
            let mut certs = BTreeMap::new();
            certs.insert("merged_overlay".to_owned(), merged_overlay_wire);
            certs.insert(
                "multi_merge_concrete".to_owned(),
                WireJson::obj([
                    ("snapshot", WireJson::Str(snap_id.to_owned())),
                    (
                        "triple_lift_bypass_reason",
                        WireJson::Str(triple_lift_bypass_reason.to_owned()),
                    ),
                ]),
            );
            crate::shigure_bridge::finalize_compute_outcome(
                ctx,
                cache_key,
                crate::shigure_bridge::ComputeOutcomeArgs {
                    command: "compose",
                    canonical_args: canon,
                    verdict: archsig_ir::Verdict::Established,
                    interrupt_kind: None,
                    summary: summary.clone(),
                    findings: Vec::new(),
                    candidates: vec![CandidateEntry {
                        index: 0,
                        kind: "merged_solution".to_owned(),
                        label: summary,
                        cost: None,
                        payload: cand_payload,
                    }],
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    backends_used: backends,
                    applicability_satisfied: true,
                    bounded: false,
                    vacuously_true_empty_fiber: false,
                    reevaluation_verified: true,
                    caveat: "concrete union merge verified by independent invariant re-evaluation"
                        .to_owned(),
                    applicability_checks: Vec::new(),
                    certificates: certs,
                    reevaluation_doc: WireJson::obj([
                        ("checked", WireJson::Bool(true)),
                        ("violations", WireJson::Nat(0)),
                    ]),
                    inputs_doc,
                },
            )
        }
    }
}
