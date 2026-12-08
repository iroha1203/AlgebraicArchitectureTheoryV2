//! `compose --visibility`（モード 3: 複数 `--expose` / `optional_reads` / 偽一致反例 / 最小公開補完）。

use crate::compose::visibility_affine::{
    AffineVisArgs, AffineVisBuild, build_affine_visibility_task,
};
use crate::compose::{
    ComposeRequest, ComposeUndetArgs, ShigureComposeArgs, eval_err_to_compose_interrupted_or_ir,
    extend_inv_params, finalize_compose_undet, handle_compose_shigure_outcome, resolve_change_ir,
    resolve_expose,
};
use crate::poly_lower::{detect_coeff_domain, entity_or_arrow_qname};
use crate::shigure_bridge::{
    CompileCtx, build_shigure_provenance, eval_err_to_ir, finalize_interrupted, run_shigure_guarded,
};
use archsig_common::control::{Checkpoint, Signal};
use archsig_eval::EvalError;
use archsig_eval::expr::{EvalCtx, eval_expr};
use archsig_eval::value_ops::{EvalTrace, EvalVal, format_ir_value};
use archsig_eval::verify_eval::{enumerate_domain_values, resolve_target_snapshot};
use archsig_ir::model::IrExpose;
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, FieldState, InvariantRole, IrChangeClause, IrError,
    IrExposeClause, IrInvariant, IrResult, IrSnapshot, IrValue, ProofScopeKind, ResponseEnvelope,
    TypedExpr, UndeterminedCode, UnifiedIr, WireJson, format_typed_expr,
};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::provenance::MathClause;
use archsig_shigure::ir::term::CoeffDomain;
use archsig_shigure::ir::visibility::{
    VisibilityTableCandidateKind, VisibilityTableCandidateSpec, VisibilityTablePatchSpec,
    VisibilityTableRowSpec, VisibilityTableSharedSpec, VisibilityTableSpec, VisibilityTaskSpec,
    validate_visibility_task,
};
use archsig_shigure::solve_visibility_task;
use std::collections::{BTreeMap, BTreeSet};

pub fn run_visibility(
    ctx: &CompileCtx<'_>,
    canon: &str,
    cache_key: Option<&CommandCacheKey>,
    req: &ComposeRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let backends = vec![BackendKind::Visibility];
    let inputs_doc = WireJson::obj([
        ("mode", WireJson::Str("visibility".to_owned())),
        (
            "exposes",
            WireJson::Arr(req.exposes.iter().cloned().map(WireJson::Str).collect()),
        ),
        (
            "change",
            req.change
                .as_ref()
                .map_or(WireJson::Null, |c| WireJson::Str(c.clone())),
        ),
    ]);
    if req.exposes.is_empty() {
        return Err(IrError::usage(
            "missing_flag",
            "`compose --visibility` requires at least one `--expose <ExposeDecl>`",
        ));
    }
    let ch_name = req.change.as_deref().ok_or_else(|| {
        IrError::usage(
            "missing_flag",
            "`compose --visibility` requires `--change <ChangeDecl>`",
        )
    })?;
    let ch = resolve_change_ir(ctx.ir, ch_name)?;
    let snap_id = resolve_target_snapshot(ctx.ir, req.snapshots.first().map(String::as_str))
        .map_err(eval_err_to_ir)?;
    let snap = &ctx.ir.object_model.snapshots[&snap_id];

    let mut exposes = Vec::with_capacity(req.exposes.len());
    for en in &req.exposes {
        exposes.push(resolve_expose(ctx.ir, en)?);
    }

    let req_invs: Vec<&IrInvariant> = ctx
        .ir
        .constraint_system
        .invariants
        .values()
        .filter(|i| i.role == InvariantRole::Required)
        .collect();
    let inv_bodies: Vec<&TypedExpr> = req_invs.iter().map(|i| &i.body).collect();
    let mut read_exprs = inv_bodies;
    for ex in &exposes {
        for cl in &ex.clauses {
            match cl {
                IrExposeClause::Reads(exprs) => read_exprs.extend(exprs.iter()),
                IrExposeClause::OptionalReads { expr, .. } => read_exprs.push(expr),
                IrExposeClause::ObserveCost { .. } => {}
            }
        }
    }

    let mut slot_coords: Vec<(String, String, String)> = Vec::new();
    let mut unobserved_slots: Vec<String> = Vec::new();
    let mut is_numeric_only = true;
    for (sid, subj) in &snap.subjects {
        for (fname, fstate) in &subj.fields {
            let tf = (subj.type_qname.clone(), fname.clone());
            let in_scope = exposes.iter().any(|e| {
                e.reads_fields.contains(&tf)
                    || e.optional_reads.iter().any(|o| o.fields.contains(&tf))
            }) || ch.target_fields.contains(&tf)
                || req_invs.iter().any(|inv| inv.support_fields.contains(&tf));
            if fstate.is_missing() {
                if in_scope {
                    unobserved_slots.push(format!("{}.{sid}.{fname}", snap.id));
                }
            } else if let FieldState::Known { ty, value, .. } = fstate {
                if matches!(
                    value,
                    IrValue::Bool(_) | IrValue::Ctor { .. } | IrValue::Unit
                ) {
                    is_numeric_only = false;
                }
                let _ = ty;
                slot_coords.push((sid.clone(), fname.clone(), format!("{sid}_{fname}")));
            }
        }
    }
    for (_, pty) in &ch.params {
        if entity_or_arrow_qname(pty).is_none()
            && matches!(
                pty,
                ResolvedType::Bool | ResolvedType::Data(_) | ResolvedType::Unit
            )
        {
            is_numeric_only = false;
        }
    }
    if slot_coords.is_empty() {
        slot_coords.push(("_dummy".to_owned(), "_v".to_owned(), "_dummy".to_owned()));
    }
    let global_coords: Vec<String> = slot_coords.iter().map(|(_, _, c)| c.clone()).collect();

    let mut dom_params = ch.params.clone();
    extend_inv_params(&req_invs, &mut dom_params);
    for ex in &exposes {
        for p in &ex.params {
            if !dom_params.iter().any(|(n, _)| n == &p.0) {
                dom_params.push(p.clone());
            }
        }
    }
    let domain = match detect_coeff_domain(&read_exprs, &dom_params, ctx.ir, &ch.module) {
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
    let mut prov = build_shigure_provenance(ctx.ir, vec![MathClause::AatCh20Set20Dot18]);
    if prov.origins.is_empty() {
        prov = archsig_shigure::ir::provenance::Provenance::default();
    }

    let task_spec = if !unobserved_slots.is_empty() {
        VisibilityTaskSpec {
            name: format!("vis:{}", ch.qname),
            coeff_domain: domain,
            provenance: prov,
            nonlinear_out_of_scope: false,
            unobserved_slots,
            finite_table: Some(VisibilityTableSpec {
                coords: global_coords.clone(),
                patches: vec![VisibilityTablePatchSpec {
                    id: exposes[0].qname.clone(),
                    coords: global_coords,
                    rows: vec![VisibilityTableRowSpec {
                        id: "r0".to_owned(),
                        values: vec!["0".to_owned(); slot_coords.len()],
                        eval: vec!["true".to_owned()],
                        ok: true,
                        pub_vals: vec!["0".to_owned()],
                    }],
                }],
                supports: Vec::new(),
                shared_readouts: Vec::new(),
                candidates: Vec::new(),
            }),
            affine: None,
        }
    } else if !is_numeric_only {
        // 混合有限・無限パラメータは有限列挙不可の非対応補完クラス (exit 2) として報告
        for (pname, pty) in &ch.params {
            if entity_or_arrow_qname(pty).is_none()
                && matches!(pty, ResolvedType::Z | ResolvedType::Q | ResolvedType::Text)
            {
                return finalize_compose_undet(
                    ctx,
                    ComposeUndetArgs {
                        canon,
                        cache_key,
                        backends,
                        scope_kind: ProofScopeKind::ExactAlgebraicModel,
                        code: UndeterminedCode::UnsupportedCompletionClass,
                        detail: format!(
                            "change parameter `{pname}` has infinite domain in mixed finite-boolean visibility task"
                        ),
                        locations: Vec::new(),
                        next_actions: Vec::new(),
                        inputs_doc,
                    },
                );
            }
        }
        match build_finite_visibility_task(FiniteVisArgs {
            ctx,
            snap,
            ch,
            exposes: &exposes,
            slot_coords: &slot_coords,
            global_coords: &global_coords,
            domain: &domain,
            prov,
        })? {
            FiniteVisBuild::Ready(spec) => *spec,
            FiniteVisBuild::Interrupted(sig, detail) => {
                return finalize_interrupted(
                    ctx, "compose", canon, sig, detail, backends, inputs_doc,
                );
            }
            FiniteVisBuild::LimitExceeded(detail) => {
                return finalize_compose_undet(
                    ctx,
                    ComposeUndetArgs {
                        canon,
                        cache_key,
                        backends,
                        scope_kind: ProofScopeKind::ExactAlgebraicModel,
                        code: UndeterminedCode::ResourceLimitExceeded,
                        detail,
                        locations: Vec::new(),
                        next_actions: Vec::new(),
                        inputs_doc,
                    },
                );
            }
            FiniteVisBuild::Undetermined(code, detail) => {
                return finalize_compose_undet(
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
                );
            }
            FiniteVisBuild::Unobserved(missing_keys, detail) => {
                let missing_slots = crate::shigure_bridge::slot_keys_to_missing_slots(
                    ctx.ir,
                    &snap.id,
                    &missing_keys,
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
                            "f_vis_unobserved",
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
                        reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
                        inputs_doc,
                    },
                );
            }
        }
    } else {
        match build_affine_visibility_task(AffineVisArgs {
            ir: ctx.ir,
            snap,
            ch,
            exposes: &exposes,
            req_invs: &req_invs,
            slot_coords: &slot_coords,
            global_coords: &global_coords,
            domain: &domain,
            prov,
            control: ctx.control,
        })? {
            AffineVisBuild::Ready(spec) => *spec,
            AffineVisBuild::Interrupted(sig, detail) => {
                return finalize_interrupted(
                    ctx, "compose", canon, sig, detail, backends, inputs_doc,
                );
            }
            AffineVisBuild::Undetermined(code, detail) => {
                return finalize_compose_undet(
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
                );
            }
        }
    };

    let checked = validate_visibility_task(task_spec)
        .map_err(|e| IrError::invalid("visibility_validation", e.to_string()))?;
    let sh_out = match run_shigure_guarded(ctx.ir, ctx.control, || solve_visibility_task(&checked))
    {
        Ok(o) => o,
        Err(e) => {
            return eval_err_to_compose_interrupted_or_ir(ctx, canon, backends, inputs_doc, e);
        }
    };

    let mut cands = Vec::new();
    let mut certs = BTreeMap::new();
    let mut findings = Vec::new();
    if let Some(vd) = &sh_out.visibility() {
        certs.insert("visibility_detail".to_owned(), vd.to_json());
        if let Some(cx) = &vd.false_match_counterexample {
            let sev = if matches!(
                sh_out.verdict,
                archsig_shigure::ir::result::Verdict::Refuted
            ) {
                archsig_ir::Severity::Blocking
            } else {
                archsig_ir::Severity::Warning
            };
            findings.push(archsig_ir::Finding {
                id: "f_vis_false_match".to_owned(),
                kind: archsig_ir::FindingKind::Counterexample,
                severity: sev,
                code: archsig_ir::DomainFindingCode::FalseMatchCounterexample
                    .as_str()
                    .to_owned(),
                title: format!(
                    "false match counterexample on `{}` ({} vs {})",
                    cx.mismatched_coord, cx.left_patch, cx.right_patch
                ),
                detail: cx.to_json(),
                locations: Vec::new(),
            });
        }
        for (idx, mset) in vd.min_cost_completions.iter().enumerate() {
            cands.push(CandidateEntry {
                index: idx,
                kind: "visibility_completion".to_owned(),
                label: format!(
                    "minimal additional reads: {} (cost {})",
                    mset.candidates.join(", "),
                    mset.total_cost
                ),
                cost: Some(mset.total_cost.clone()),
                payload: mset.to_json(),
            });
        }
        if cands.is_empty() && vd.initial_shared_faithful && vd.initial_locally_visible {
            cands.push(CandidateEntry {
                index: 0,
                kind: "visibility_completion".to_owned(),
                label: "initial expose reads already suffice".to_owned(),
                cost: Some("0".to_owned()),
                payload: WireJson::obj([("candidates", WireJson::Arr(Vec::new()))]),
            });
        }
    }
    let summary = format!(
        "visibility analysis for `{}`: {:?}",
        ch.qname, sh_out.verdict
    );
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
            extra_certs: certs,
            inputs_doc,
            snap_id: Some(&snap.id),
            bounded: true,
            reevaluation_verified: matches!(
                sh_out.verdict,
                archsig_shigure::ir::result::Verdict::Established
            ),
        },
        &sh_out,
    )
}

enum FiniteVisBuild {
    Ready(Box<VisibilityTaskSpec>),
    Interrupted(Signal, String),
    LimitExceeded(String),
    Undetermined(UndeterminedCode, String),
    Unobserved(BTreeSet<archsig_eval::value_ops::SlotKey>, String),
}

struct FiniteVisArgs<'a> {
    ctx: &'a CompileCtx<'a>,
    snap: &'a IrSnapshot,
    ch: &'a archsig_ir::IrChange,
    exposes: &'a [&'a IrExpose],
    slot_coords: &'a [(String, String, String)],
    global_coords: &'a [String],
    domain: &'a CoeffDomain,
    prov: archsig_shigure::ir::provenance::Provenance,
}

fn build_finite_visibility_task(args: FiniteVisArgs<'_>) -> IrResult<FiniteVisBuild> {
    let FiniteVisArgs {
        ctx,
        snap,
        ch,
        exposes,
        slot_coords,
        global_coords,
        domain,
        prov,
    } = args;
    let ir = ctx.ir;
    let mut param_domains: Vec<(String, Vec<IrValue>)> = Vec::new();
    let max_pts = ir.limits.max_enum_points.max(1);
    for (pname, pty) in &ch.params {
        if entity_or_arrow_qname(pty).is_some() {
            continue;
        }
        let vals = match enumerate_domain_values(ir, &snap.id, pty, Some(ctx.control)) {
            Ok(v) => v,
            Err(EvalError::Interrupted { signal, detail }) => {
                return Ok(FiniteVisBuild::Interrupted(signal, detail));
            }
            Err(EvalError::Undetermined {
                code,
                detail,
                missing_slots,
                ..
            }) => {
                if code == UndeterminedCode::UnobservedDependency && !missing_slots.is_empty() {
                    return Ok(FiniteVisBuild::Unobserved(missing_slots, detail));
                }
                return Ok(FiniteVisBuild::Undetermined(code, detail));
            }
            Err(e) => return Err(eval_err_to_ir(e)),
        };
        if vals.len() > max_pts {
            return Ok(FiniteVisBuild::LimitExceeded(format!(
                "visibility parameter `{pname}` domain size {} exceeds max_enum_points={max_pts}",
                vals.len()
            )));
        }
        param_domains.push((pname.clone(), vals));
    }

    let mut param_tuples: Vec<BTreeMap<String, IrValue>> = vec![BTreeMap::new()];
    for (pn, vals) in &param_domains {
        let mut next = Vec::new();
        for cur in &param_tuples {
            for v in vals {
                if let Err(sig) = ctx.control.checkpoint(Checkpoint::FiniteIteration) {
                    return Ok(FiniteVisBuild::Interrupted(
                        sig,
                        "finite visibility cancelled".to_owned(),
                    ));
                }
                let mut m = cur.clone();
                m.insert(pn.clone(), v.clone());
                next.push(m);
                if next.len() > max_pts {
                    return Ok(FiniteVisBuild::LimitExceeded(format!(
                        "visibility product tuples exceed max_enum_points={max_pts}"
                    )));
                }
            }
        }
        param_tuples = next;
    }

    let param_type_map: BTreeMap<&str, &str> = ch
        .params
        .iter()
        .filter_map(|(p, ty)| entity_or_arrow_qname(ty).map(|tq| (p.as_str(), tq)))
        .collect();

    let mut per_patch_rows: Vec<Vec<VisibilityTableRowSpec>> =
        vec![Vec::with_capacity(param_tuples.len()); exposes.len()];
    let mut overlays = Vec::with_capacity(param_tuples.len());

    for (ri, ptup) in param_tuples.iter().enumerate() {
        let mut ov = archsig_eval::SnapshotOverlay::for_snapshot(snap.id.clone());
        let ectx_base = EvalCtx {
            ir,
            snapshot_id: &snap.id,
            overlay: None,
            post_overlay: None,
            module_name: &ch.module,
            using_schemas: &snap.using_schemas,
            control: Some(ctx.control),
            excluded_subjects: None,
        };
        for cl in &ch.clauses {
            if let IrChangeClause::Allow {
                target,
                field,
                value,
                ..
            } = cl
            {
                let Some(&expected_tq) = param_type_map.get(target.as_str()) else {
                    continue;
                };
                for (sid, subj) in &snap.subjects {
                    if subj.type_qname != expected_tq {
                        continue;
                    }
                    let mut env = BTreeMap::new();
                    env.insert(
                        target.clone(),
                        EvalVal::Known(IrValue::SubjectRef {
                            snapshot: snap.id.clone(),
                            subject: sid.clone(),
                        }),
                    );
                    for (pn, pv) in ptup {
                        env.insert(pn.clone(), EvalVal::Known(pv.clone()));
                    }
                    let mut trace = EvalTrace::default();
                    let val = eval_expr(&ectx_base, value, &env, &mut trace, 0);
                    match val {
                        Ok(EvalVal::Unknown { missing_slots }) => {
                            return Ok(FiniteVisBuild::Unobserved(
                                missing_slots,
                                format!("allow rhs for `{sid}.{field}` observed missing slot"),
                            ));
                        }
                        Ok(v) => match v.into_ir_value() {
                            Some(new_v) => {
                                ov.insert_known((sid.clone(), field.clone()), new_v);
                            }
                            None => {
                                return Ok(FiniteVisBuild::Undetermined(
                                    UndeterminedCode::UnobservedDependency,
                                    format!("allow rhs for `{sid}.{field}` observed missing slot"),
                                ));
                            }
                        },
                        Err(EvalError::Interrupted { signal, detail }) => {
                            return Ok(FiniteVisBuild::Interrupted(signal, detail));
                        }
                        Err(EvalError::Undetermined {
                            code,
                            detail,
                            missing_slots,
                            ..
                        }) => {
                            if code == UndeterminedCode::UnobservedDependency
                                && !missing_slots.is_empty()
                            {
                                return Ok(FiniteVisBuild::Unobserved(missing_slots, detail));
                            }
                            return Ok(FiniteVisBuild::Undetermined(code, detail));
                        }
                        Err(e) => return Err(eval_err_to_ir(e)),
                    }
                }
            }
        }

        let coord_vals: Vec<String> = slot_coords
            .iter()
            .map(|(sid, fld, _)| {
                ov.lookup_field(ir, &snap.id, sid, fld)
                    .known_value()
                    .map_or_else(|| "missing".to_owned(), format_ir_value)
            })
            .collect();

        let mut eval_vec = Vec::new();
        let mut all_ok = true;
        let eval_res = match archsig_eval::evaluate_invariants(
            ir,
            &archsig_eval::VerifyEvalOptions {
                snapshot: Some(snap.id.clone()),
                overlay: Some(ov.clone()),
                ..Default::default()
            },
            Some(ctx.control),
        ) {
            Ok(r) => r,
            Err(EvalError::Interrupted { signal, detail }) => {
                return Ok(FiniteVisBuild::Interrupted(signal, detail));
            }
            Err(EvalError::Undetermined {
                code,
                detail,
                missing_slots,
                ..
            }) => {
                if code == UndeterminedCode::UnobservedDependency && !missing_slots.is_empty() {
                    return Ok(FiniteVisBuild::Unobserved(missing_slots, detail));
                }
                return Ok(FiniteVisBuild::Undetermined(code, detail));
            }
            Err(e) => return Err(eval_err_to_ir(e)),
        };
        for inv in &eval_res {
            match &inv.status {
                archsig_eval::InvariantStatus::Established { .. } => {
                    eval_vec.push("true".to_owned());
                }
                archsig_eval::InvariantStatus::Refuted { .. } => {
                    eval_vec.push("false".to_owned());
                    all_ok = false;
                }
                archsig_eval::InvariantStatus::Undetermined {
                    code,
                    missing_slots,
                    detail,
                    ..
                } => {
                    if *code == UndeterminedCode::UnobservedDependency && !missing_slots.is_empty()
                    {
                        return Ok(FiniteVisBuild::Unobserved(
                            missing_slots.clone(),
                            detail.clone(),
                        ));
                    }
                    return Ok(FiniteVisBuild::Undetermined(*code, detail.clone()));
                }
            }
        }
        if eval_vec.is_empty() {
            eval_vec.push(if all_ok { "true" } else { "false" }.to_owned());
        }

        for (ei, ex) in exposes.iter().enumerate() {
            let pub_vals = match eval_expose_reads(ir, snap, &ov, ex, ctx.control) {
                Ok(v) => v,
                Err(FiniteEvalErr::Interrupted(sig, d)) => {
                    return Ok(FiniteVisBuild::Interrupted(sig, d));
                }
                Err(FiniteEvalErr::Unobserved(slots, d)) => {
                    return Ok(FiniteVisBuild::Unobserved(slots, d));
                }
                Err(FiniteEvalErr::Undet(c, d)) => return Ok(FiniteVisBuild::Undetermined(c, d)),
                Err(FiniteEvalErr::Fatal(e)) => return Err(e),
            };
            per_patch_rows[ei].push(VisibilityTableRowSpec {
                id: format!("row_{ri}"),
                values: coord_vals.clone(),
                eval: eval_vec.clone(),
                ok: all_ok,
                pub_vals,
            });
        }
        overlays.push(ov);
    }

    let patches: Vec<VisibilityTablePatchSpec> = exposes
        .iter()
        .enumerate()
        .map(|(ei, ex)| VisibilityTablePatchSpec {
            id: ex.qname.clone(),
            coords: global_coords.to_vec(),
            rows: per_patch_rows[ei].clone(),
        })
        .collect();

    let mut candidates = Vec::new();
    for ex in exposes {
        let mut opt_idx = 0usize;
        for cl in &ex.clauses {
            if let IrExposeClause::OptionalReads { expr, cost } = cl {
                let mut cand_map: BTreeMap<String, Vec<String>> = BTreeMap::new();
                for (ri, r) in per_patch_rows[0].iter().enumerate() {
                    let extra = match eval_expose_exprs(
                        ir,
                        snap,
                        &overlays[ri],
                        ex,
                        &[expr],
                        ctx.control,
                    ) {
                        Ok(v) => v,
                        Err(FiniteEvalErr::Interrupted(sig, d)) => {
                            return Ok(FiniteVisBuild::Interrupted(sig, d));
                        }
                        Err(FiniteEvalErr::Unobserved(slots, d)) => {
                            return Ok(FiniteVisBuild::Unobserved(slots, d));
                        }
                        Err(FiniteEvalErr::Undet(c, d)) => {
                            return Ok(FiniteVisBuild::Undetermined(c, d));
                        }
                        Err(FiniteEvalErr::Fatal(e)) => return Err(e),
                    };
                    cand_map.insert(r.id.clone(), extra);
                }
                let cost_rat = cost.as_ref().and_then(crate::compose::rat_or_int_to_rat);
                candidates.push(VisibilityTableCandidateSpec {
                    id: format!("{}::opt_{opt_idx}", ex.qname),
                    cost: cost_rat,
                    origin: prov.clone(),
                    kind: VisibilityTableCandidateKind::Local {
                        patch: ex.qname.clone(),
                        map: cand_map,
                    },
                });
                opt_idx += 1;
            }
        }
    }

    let mut shared_readouts = Vec::new();
    if exposes.len() >= 2 {
        let patch_exprs: Vec<Vec<(String, &TypedExpr)>> = exposes
            .iter()
            .map(|ex| {
                let mut items = Vec::new();
                for cl in &ex.clauses {
                    if let IrExposeClause::Reads(exprs) = cl {
                        for e in exprs {
                            items.push((format_typed_expr(e), e));
                        }
                    }
                }
                items
            })
            .collect();
        for i in 0..exposes.len() {
            let keys_i: BTreeSet<&str> = patch_exprs[i].iter().map(|(k, _)| k.as_str()).collect();
            for j in (i + 1)..exposes.len() {
                let common_exprs: Vec<&TypedExpr> = patch_exprs[j]
                    .iter()
                    .filter(|(k, _)| keys_i.contains(k.as_str()))
                    .map(|(_, e)| *e)
                    .collect();
                if !common_exprs.is_empty() {
                    let mut lm = BTreeMap::new();
                    let mut rm = BTreeMap::new();
                    for (ri, r) in per_patch_rows[0].iter().enumerate() {
                        let vals = match eval_expose_exprs(
                            ir,
                            snap,
                            &overlays[ri],
                            exposes[i],
                            &common_exprs,
                            ctx.control,
                        ) {
                            Ok(v) => v,
                            Err(FiniteEvalErr::Interrupted(sig, d)) => {
                                return Ok(FiniteVisBuild::Interrupted(sig, d));
                            }
                            Err(FiniteEvalErr::Unobserved(slots, d)) => {
                                return Ok(FiniteVisBuild::Unobserved(slots, d));
                            }
                            Err(FiniteEvalErr::Undet(c, d)) => {
                                return Ok(FiniteVisBuild::Undetermined(c, d));
                            }
                            Err(FiniteEvalErr::Fatal(e)) => return Err(e),
                        };
                        lm.insert(r.id.clone(), vals.clone());
                        rm.insert(r.id.clone(), vals);
                    }
                    shared_readouts.push(VisibilityTableSharedSpec {
                        id: format!("shared_{i}_{j}"),
                        p1: exposes[i].qname.clone(),
                        p2: exposes[j].qname.clone(),
                        left_map: lm,
                        right_map: rm,
                    });
                }
            }
        }
    }

    Ok(FiniteVisBuild::Ready(Box::new(VisibilityTaskSpec {
        name: format!("vis:{}", ch.qname),
        coeff_domain: domain.clone(),
        provenance: prov,
        nonlinear_out_of_scope: false,
        unobserved_slots: Vec::new(),
        finite_table: Some(VisibilityTableSpec {
            coords: global_coords.to_vec(),
            patches,
            supports: Vec::new(),
            shared_readouts,
            candidates,
        }),
        affine: None,
    })))
}

enum FiniteEvalErr {
    Interrupted(Signal, String),
    Unobserved(BTreeSet<archsig_eval::value_ops::SlotKey>, String),
    Undet(UndeterminedCode, String),
    Fatal(IrError),
}

fn eval_expose_reads(
    ir: &UnifiedIr,
    snap: &IrSnapshot,
    ov: &archsig_eval::SnapshotOverlay,
    ex: &IrExpose,
    control: &archsig_common::control::Control,
) -> Result<Vec<String>, FiniteEvalErr> {
    let mut exprs = Vec::new();
    for cl in &ex.clauses {
        if let IrExposeClause::Reads(es) = cl {
            exprs.extend(es.iter());
        }
    }
    eval_expose_exprs(ir, snap, ov, ex, &exprs, control)
}

fn eval_expose_exprs(
    ir: &UnifiedIr,
    snap: &IrSnapshot,
    ov: &archsig_eval::SnapshotOverlay,
    ex: &IrExpose,
    exprs: &[&TypedExpr],
    control: &archsig_common::control::Control,
) -> Result<Vec<String>, FiniteEvalErr> {
    let ectx = EvalCtx {
        ir,
        snapshot_id: &snap.id,
        overlay: Some(ov),
        post_overlay: None,
        module_name: &ex.module,
        using_schemas: &snap.using_schemas,
        control: Some(control),
        excluded_subjects: None,
    };
    let (pname, pty) = ex.params.first().ok_or_else(|| {
        FiniteEvalErr::Undet(
            UndeterminedCode::ApplicabilityConditionNotMet,
            format!("expose `{}` has no entity parameter", ex.qname),
        )
    })?;
    let expected_tq = entity_or_arrow_qname(pty).ok_or_else(|| {
        FiniteEvalErr::Undet(
            UndeterminedCode::ApplicabilityConditionNotMet,
            format!("expose `{}` param `{pname}` is not an entity", ex.qname),
        )
    })?;
    let mut vals = Vec::new();
    for (sid, subj) in &snap.subjects {
        if subj.type_qname != expected_tq {
            continue;
        }
        let mut env = BTreeMap::new();
        env.insert(
            pname.clone(),
            EvalVal::Known(IrValue::SubjectRef {
                snapshot: snap.id.clone(),
                subject: sid.clone(),
            }),
        );
        let mut tr = EvalTrace::default();
        for expr in exprs {
            match eval_expr(&ectx, expr, &env, &mut tr, 0) {
                Ok(EvalVal::Unknown { missing_slots }) => {
                    return Err(FiniteEvalErr::Unobserved(
                        missing_slots,
                        format!("expose `{}` read observed missing slot", ex.qname),
                    ));
                }
                Ok(v) => match v.into_ir_value() {
                    Some(ir_v) => {
                        vals.push(format_ir_value(&ir_v));
                    }
                    None => {
                        return Err(FiniteEvalErr::Undet(
                            UndeterminedCode::UnobservedDependency,
                            format!("expose `{}` read observed missing slot", ex.qname),
                        ));
                    }
                },
                Err(EvalError::Interrupted { signal, detail }) => {
                    return Err(FiniteEvalErr::Interrupted(signal, detail));
                }
                Err(EvalError::Undetermined {
                    code,
                    detail,
                    missing_slots,
                    ..
                }) => {
                    if code == UndeterminedCode::UnobservedDependency && !missing_slots.is_empty() {
                        return Err(FiniteEvalErr::Unobserved(missing_slots, detail));
                    }
                    return Err(FiniteEvalErr::Undet(code, detail));
                }
                Err(e) => return Err(FiniteEvalErr::Fatal(eval_err_to_ir(e))),
            }
        }
    }
    if vals.is_empty() {
        vals.push("0".to_owned());
    }
    Ok(vals)
}
