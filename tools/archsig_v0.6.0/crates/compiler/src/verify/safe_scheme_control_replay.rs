//! 第24章 問題 24.8：有限制御区分多項式操作の応答封筒構築・`archsig_eval` 独立順方向再評価・境界応答。

use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, build_limit_actions_from_code, finalize_compute_outcome,
    finalize_interrupted, map_silence_reason, parse_scalar_lit_str, shigure_checks_to_ir,
};
use crate::verify::safe_scheme::finalize_applicability_undet;
use archsig_eval::{
    EvalCtx, EvalError, EvalTrace, EvalVal, GuardedEval, eval_expr, eval_guarded_formula_classified,
};
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    ApplicabilityCheck, BackendKind, EvidenceDoc, Finding, FindingKind, IrDeclKind, IrInvariant,
    IrOperation, IrResult, IrSnapshot, IrValue, MissingSlot, NextAction, ProofScopeKind,
    ResponseEnvelope, Severity, SnapshotOverlay, SourceLocation, UndeterminedCode, UnifiedIr,
    Verdict, WireJson, provenance_to_location,
};
use archsig_shigure::ir::result::Verdict as ShVerdict;
use archsig_shigure::ir::result::safe_scheme::SafeSchemeStateResult;
use archsig_shigure::ir::term::{CoeffDomain, ScalarLit};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug)]
pub(super) struct TransitionMeta<'a> {
    pub(super) op: &'a IrOperation,
    pub(super) entity_param: String,
    pub(super) finite_args: BTreeMap<String, IrValue>,
    pub(super) fixed_scalar_args: BTreeMap<String, IrValue>,
}

pub(super) fn scalar_lit_to_ir_value(lit: &ScalarLit) -> IrValue {
    match lit {
        ScalarLit::Z(n) => IrValue::Int(n.clone()),
        ScalarLit::Q { num, den } => IrValue::Rat(archsig_ir::IrRat {
            num: num.clone(),
            den: den.clone(),
        }),
        ScalarLit::Fp { value, modulus } => IrValue::Fp {
            value: num_bigint::BigInt::from(value.clone()),
            modulus: modulus.clone(),
        },
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn build_control_outcome(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    canonical_args: &str,
    cache_key: Option<&CommandCacheKey>,
    entity_qname: &str,
    law_module: &str,
    domain: &CoeffDomain,
    sh_out: &archsig_shigure::ir::result::SolverOutcome,
    trans_meta: &BTreeMap<String, TransitionMeta<'_>>,
    loc_law_sources: &BTreeMap<(String, String), &IrInvariant>,
    missing_entries: Vec<MissingSlot>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let snap = &ctx.ir.object_model.snapshots[snap_id];
    let checks = shigure_checks_to_ir(&sh_out.applicability);
    let mut certs = BTreeMap::new();
    let mut m0 = 0usize;
    let mut findings = Vec::new();
    let mut reeval_ok = true;
    let mut reeval_doc = WireJson::obj([("checked", WireJson::Bool(true))]);

    if let Some(ss) = &sh_out.safe_scheme() {
        m0 = ss.stabilizing_word_length;
        reeval_ok = ss.reevaluation.matched;
        reeval_doc = ss.reevaluation.to_json();
        certs.insert("safe_scheme".to_owned(), ss.to_json());

        for st in &ss.initial_state_results {
            if let Some(word) = &st.counterexample_word {
                match verify_counterexample_with_eval(
                    ctx,
                    snap_id,
                    domain,
                    st,
                    trans_meta,
                    loc_law_sources,
                ) {
                    Ok(true) => {}
                    Ok(false) => reeval_ok = false,
                    Err(EvalError::Interrupted { signal, detail }) => {
                        return finalize_interrupted(
                            ctx,
                            "verify",
                            canonical_args,
                            signal,
                            detail,
                            vec![BackendKind::SafeScheme],
                            WireJson::obj([
                                ("snapshot", WireJson::Str(snap_id.to_owned())),
                                ("entity", WireJson::Str(entity_qname.to_owned())),
                            ]),
                        );
                    }
                    Err(_) => reeval_ok = false,
                }
                let locs = collect_counterexample_locations(ctx.ir, snap, &st.id, word, trans_meta);
                let mut detail_fields = vec![
                    ("subject", WireJson::Str(st.id.clone())),
                    (
                        "word",
                        WireJson::Arr(word.iter().cloned().map(WireJson::Str).collect()),
                    ),
                    (
                        "violating_law",
                        st.violating_law
                            .as_ref()
                            .map_or(WireJson::Null, |l| WireJson::Str(l.clone())),
                    ),
                ];
                if let Some(loc) = &st.initial_control_location {
                    detail_fields.push(("initial_control_location", WireJson::Str(loc.clone())));
                }
                if let Some(loc) = &st.reached_control_location {
                    detail_fields.push(("reached_control_location", WireJson::Str(loc.clone())));
                }
                if let Some(args_seq) = &st.counterexample_args {
                    let arr = args_seq
                        .iter()
                        .map(|m| {
                            WireJson::obj(
                                m.iter()
                                    .map(|(k, v)| (k.as_str(), WireJson::Str(v.clone())))
                                    .collect::<Vec<_>>(),
                            )
                        })
                        .collect();
                    detail_fields.push(("counterexample_args", WireJson::Arr(arr)));
                }
                findings.push(Finding {
                    id: format!("f_word_{}", st.id),
                    kind: FindingKind::Counterexample,
                    severity: Severity::Blocking,
                    code: "safe_scheme_counterexample_word".to_owned(),
                    title: format!(
                        "初期状態 `{}` で最短反例語 [{}] を検出",
                        st.id,
                        word.join(" -> ")
                    ),
                    detail: WireJson::obj(detail_fields),
                    locations: locs,
                });
            }
        }
        for dst in &ss.dual_state_results {
            if dst.safe_for_all_words && dst.counterexample_word.is_none() {
                continue;
            }
            let orig_sid = dst.id.split("__dual_").next().unwrap_or(&dst.id);
            let word = dst.counterexample_word.clone().unwrap_or_default();
            let locs = collect_counterexample_locations(ctx.ir, snap, orig_sid, &word, trans_meta);
            findings.push(Finding {
                id: format!("f_dual_word_{}", dst.id),
                kind: FindingKind::Counterexample,
                severity: Severity::Blocking,
                code: "safe_scheme_dual_counterexample_word".to_owned(),
                title: format!(
                    "双対数接プローブ `{}` で一次非減性／反例語 [{}] を検出",
                    dst.id,
                    word.join(" -> ")
                ),
                detail: WireJson::obj([
                    ("probe_id", WireJson::Str(dst.id.clone())),
                    ("subject", WireJson::Str(orig_sid.to_owned())),
                    (
                        "word",
                        WireJson::Arr(word.into_iter().map(WireJson::Str).collect()),
                    ),
                    (
                        "violating_law",
                        dst.violating_law
                            .as_ref()
                            .map_or(WireJson::Null, |l| WireJson::Str(l.clone())),
                    ),
                ]),
                locations: locs,
            });
        }
        if !reeval_ok {
            return finalize_applicability_undet(
                ctx,
                snap_id,
                canonical_args,
                cache_key,
                entity_qname,
                law_module,
                "independent forward replay of finite-control counterexample failed verification"
                    .to_owned(),
            );
        }
    }

    let loc_cnt = sh_out
        .safe_scheme()
        .and_then(|s| s.control_location_count)
        .unwrap_or(1);
    match &sh_out.verdict {
        ShVerdict::Established => finalize_compute_outcome(
            ctx,
            cache_key,
            ComputeOutcomeArgs {
                command: "verify",
                canonical_args,
                verdict: Verdict::Established,
                interrupt_kind: None,
                summary: format!(
                    "finite-control safe scheme established on `{entity_qname}` across {loc_cnt} control location(s) (stabilizing_word_length m0={m0})"
                ),
                findings,
                candidates: Vec::new(),
                missing_slots: missing_entries,
                next_actions: Vec::new(),
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                backends_used: vec![BackendKind::SafeScheme],
                applicability_satisfied: true,
                bounded: false,
                vacuously_true_empty_fiber: false,
                reevaluation_verified: reeval_ok,
                caveat: format!(
                    "finite-control pullback ideal chain stabilized at word length m0={m0} across {loc_cnt} location(s)"
                ),
                applicability_checks: checks,
                certificates: certs,
                reevaluation_doc: reeval_doc,
                inputs_doc: WireJson::obj([
                    ("snapshot", WireJson::Str(snap_id.to_owned())),
                    ("entity", WireJson::Str(entity_qname.to_owned())),
                ]),
            },
        ),
        ShVerdict::Refuted => finalize_compute_outcome(
            ctx,
            cache_key,
            ComputeOutcomeArgs {
                command: "verify",
                canonical_args,
                verdict: Verdict::Refuted,
                interrupt_kind: None,
                summary: format!(
                    "finite-control safe scheme refuted on `{entity_qname}` (shortest counterexample word found across {loc_cnt} location(s), m0={m0})"
                ),
                findings,
                candidates: Vec::new(),
                missing_slots: missing_entries,
                next_actions: Vec::new(),
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                backends_used: vec![BackendKind::SafeScheme],
                applicability_satisfied: true,
                bounded: false,
                vacuously_true_empty_fiber: false,
                reevaluation_verified: reeval_ok,
                caveat: if reeval_ok {
                    "shortest finite-control counterexample word verified via independent forward evaluation".to_owned()
                } else {
                    "polynomial pullback is nonzero over coordinate ring without a concrete R-point forward witness".to_owned()
                },
                applicability_checks: checks,
                certificates: certs,
                reevaluation_doc: reeval_doc,
                inputs_doc: WireJson::obj([
                    ("snapshot", WireJson::Str(snap_id.to_owned())),
                    ("entity", WireJson::Str(entity_qname.to_owned())),
                ]),
            },
        ),
        ShVerdict::Undetermined(reason) => {
            let (code, detail, acts) = map_silence_reason(reason);
            findings.push(Finding {
                id: "f_safe_undet".to_owned(),
                kind: FindingKind::UndeterminedReason,
                severity: Severity::Blocking,
                code: code.as_str().to_owned(),
                title: detail.clone(),
                detail: crate::shigure_bridge::silence_reason_to_finding_detail(
                    reason,
                    &missing_entries,
                ),
                locations: Vec::new(),
            });
            finalize_compute_outcome(
                ctx,
                cache_key,
                ComputeOutcomeArgs {
                    command: "verify",
                    canonical_args,
                    verdict: Verdict::Undetermined,
                    interrupt_kind: None,
                    summary: detail,
                    findings,
                    candidates: Vec::new(),
                    missing_slots: missing_entries,
                    next_actions: acts,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    backends_used: vec![BackendKind::SafeScheme],
                    applicability_satisfied: false,
                    bounded: false,
                    vacuously_true_empty_fiber: false,
                    reevaluation_verified: false,
                    caveat: "finite-control safe_scheme applicability or resource check failed"
                        .to_owned(),
                    applicability_checks: checks,
                    certificates: certs,
                    reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
                    inputs_doc: WireJson::obj([("snapshot", WireJson::Str(snap_id.to_owned()))]),
                },
            )
        }
    }
}

/// `archsig_eval` を用いて、元の `IrOperation` 群から反例語を独立に順方向評価し、
/// 到達状態で違反 `IrInvariant` が `Bool(false)` に評価されることを検証する。
fn verify_counterexample_with_eval(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    domain: &CoeffDomain,
    st: &SafeSchemeStateResult,
    trans_meta: &BTreeMap<String, TransitionMeta<'_>>,
    loc_law_sources: &BTreeMap<(String, String), &IrInvariant>,
) -> archsig_eval::EvalResult<bool> {
    if st.reached_state.is_none() {
        return Ok(false);
    }
    let Some(word) = &st.counterexample_word else {
        return Ok(true);
    };
    let snap = &ctx.ir.object_model.snapshots[snap_id];
    let mut working_overlay = SnapshotOverlay {
        snapshot_id: Some(snap_id.to_owned()),
        ..SnapshotOverlay::default()
    };
    let subj_ref = EvalVal::Known(IrValue::SubjectRef {
        snapshot: snap_id.to_owned(),
        subject: st.id.clone(),
    });

    for (step_idx, tr_name) in word.iter().enumerate() {
        let Some(meta) = trans_meta.get(tr_name) else {
            return Ok(false);
        };
        let eval_ctx = EvalCtx {
            ir: ctx.ir,
            snapshot_id: snap_id,
            overlay: Some(&working_overlay),
            post_overlay: None,
            module_name: &meta.op.module,
            using_schemas: &snap.using_schemas,
            control: Some(ctx.control),
            excluded_subjects: None,
        };
        let mut env = BTreeMap::new();
        env.insert(meta.entity_param.clone(), subj_ref.clone());
        for (an, av) in &meta.finite_args {
            env.insert(an.clone(), EvalVal::Known(av.clone()));
        }
        for (an, av) in &meta.fixed_scalar_args {
            env.insert(an.clone(), EvalVal::Known(av.clone()));
        }
        if let Some(step_args_list) = &st.counterexample_args
            && let Some(step_args) = step_args_list.get(step_idx)
        {
            for (an, raw) in step_args {
                let Some(lit) = parse_scalar_lit_str(raw, domain) else {
                    return Ok(false);
                };
                env.insert(an.clone(), EvalVal::Known(scalar_lit_to_ir_value(&lit)));
            }
        }
        let mut trace = EvalTrace::default();
        if let Some(w) = &meta.op.when_expr {
            match eval_expr(&eval_ctx, w, &env, &mut trace, 0)? {
                EvalVal::Known(IrValue::Bool(true)) => {}
                _ => return Ok(false),
            }
        }
        let mut next_vals = Vec::with_capacity(meta.op.post_assigns.len());
        for pa in &meta.op.post_assigns {
            let EvalVal::Known(val) = eval_expr(&eval_ctx, &pa.value, &env, &mut trace, 0)? else {
                return Ok(false);
            };
            next_vals.push((pa.field.clone(), val));
        }
        for (fname, val) in next_vals {
            working_overlay.insert_known((st.id.clone(), fname), val);
        }
    }

    let Some(reached_loc) = &st.reached_control_location else {
        return Ok(false);
    };
    let Some(law_key) = &st.violating_law else {
        return Ok(false);
    };
    let Some(inv) = loc_law_sources.get(&(reached_loc.clone(), law_key.clone())) else {
        return Ok(false);
    };
    let inv_ctx = EvalCtx {
        ir: ctx.ir,
        snapshot_id: snap_id,
        overlay: Some(&working_overlay),
        post_overlay: None,
        module_name: &inv.module,
        using_schemas: &snap.using_schemas,
        control: Some(ctx.control),
        excluded_subjects: None,
    };
    let mut env = BTreeMap::new();
    env.insert(inv.entity_params[0].0.clone(), subj_ref);
    let mut trace = EvalTrace::default();
    match eval_guarded_formula_classified(
        &inv_ctx,
        inv.when_expr.as_ref(),
        &inv.body,
        &env,
        &mut trace,
    )? {
        GuardedEval::Evaluated(EvalVal::Known(IrValue::Bool(false))) => Ok(true),
        _ => Ok(false),
    }
}

fn collect_counterexample_locations(
    ir: &UnifiedIr,
    snap: &IrSnapshot,
    subj_id: &str,
    word: &[String],
    trans_meta: &BTreeMap<String, TransitionMeta<'_>>,
) -> Vec<SourceLocation> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    let mut push_prov = |prov: &archsig_ir::ProvenanceRef| {
        if let Some(loc) = provenance_to_location(prov) {
            let key = (loc.path.clone(), loc.line_start, loc.line_end);
            if seen.insert(key) {
                out.push(loc);
            }
        }
    };
    if let Some(s) = snap.subjects.get(subj_id) {
        push_prov(&s.provenance);
    }
    for tr_name in word {
        if let Some(meta) = trans_meta.get(tr_name) {
            for anc in ir
                .dependency_graph
                .anchors_for_decl(IrDeclKind::Operation, &meta.op.qname)
            {
                for orig in ir
                    .object_model
                    .origins
                    .values()
                    .filter(|o| o.anchor_path.as_deref() == Some(anc.as_str()))
                {
                    push_prov(orig);
                }
            }
        }
    }
    out
}

#[allow(clippy::too_many_arguments)]
pub(super) fn finalize_prop24_7_guarded(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    canonical_args: &str,
    cache_key: Option<&CommandCacheKey>,
    entity_qname: &str,
    law_module: &str,
    guarded: Vec<String>,
    msg: String,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let mut locs = Vec::new();
    for g in &guarded {
        for anc in ctx
            .ir
            .dependency_graph
            .anchors_for_decl(IrDeclKind::Operation, g)
        {
            locs.extend(
                ctx.ir
                    .object_model
                    .origins
                    .values()
                    .filter(|o| o.anchor_path.as_deref() == Some(anc.as_str()))
                    .filter_map(provenance_to_location),
            );
        }
    }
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
                id: "f_guarded_op".to_owned(),
                kind: FindingKind::UndeterminedReason,
                severity: Severity::Blocking,
                code: UndeterminedCode::GuardedOperationRequiresModelCheck
                    .as_str()
                    .to_owned(),
                title: msg.clone(),
                detail: archsig_ir::finding_detail::guarded_ops_detail(
                    msg,
                    guarded,
                    Some(snap_id),
                ),
                locations: locs,
            }],
            candidates: Vec::new(),
            missing_slots: Vec::new(),
            next_actions: vec![NextAction::RunTla {
                command: format!(
                    "archsig tla export --snapshot {snap_id} --law-module {law_module} --out .archsig/tla/run1 --create-parents"
                ),
                reason: "guarded operation requires TLA+ bounded model checking".to_owned(),
            }],
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: vec![BackendKind::SafeScheme],
            applicability_satisfied: false,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: false,
            caveat: "conditional `when` guards depend on numeric/non-finite state; bounded model checking required".to_owned(),
            applicability_checks: vec![ApplicabilityCheck {
                name: "unguarded_global_polynomial_operations".to_owned(),
                passed: false,
                detail: "numeric or non-finite guarded operation detected (Prop 24.7)".to_owned(),
            }],
            certificates: BTreeMap::new(),
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
            inputs_doc: WireJson::obj([
                ("snapshot", WireJson::Str(snap_id.to_owned())),
                ("entity", WireJson::Str(entity_qname.to_owned())),
            ]),
        },
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn finalize_limit_exceeded(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    canonical_args: &str,
    cache_key: Option<&CommandCacheKey>,
    entity_qname: &str,
    limit_name: &str,
    limit: usize,
    observed: usize,
    detail: String,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let reason = archsig_shigure::ir::result::SilenceReason::ResourceLimitExceeded {
        limit_name: limit_name.to_owned(),
        limit: limit as u64,
        observed: observed as u64,
        detail: detail.clone(),
    };
    let next_actions =
        build_limit_actions_from_code(ctx.ir, UndeterminedCode::ResourceLimitExceeded, &detail);
    finalize_compute_outcome(
        ctx,
        cache_key,
        ComputeOutcomeArgs {
            command: "verify",
            canonical_args,
            verdict: Verdict::Undetermined,
            interrupt_kind: None,
            summary: detail.clone(),
            findings: vec![Finding {
                id: "f_safe_limit".to_owned(),
                kind: FindingKind::UndeterminedReason,
                severity: Severity::Blocking,
                code: UndeterminedCode::ResourceLimitExceeded.as_str().to_owned(),
                title: detail,
                detail: crate::shigure_bridge::silence_reason_to_finding_detail(&reason, &[]),
                locations: Vec::new(),
            }],
            candidates: Vec::new(),
            missing_slots: Vec::new(),
            next_actions,
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: vec![BackendKind::SafeScheme],
            applicability_satisfied: false,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: false,
            caveat: "finite control state product exceeded configured enumeration limit".to_owned(),
            applicability_checks: vec![ApplicabilityCheck {
                name: "finite_control_bounds".to_owned(),
                passed: false,
                detail: format!("{limit_name} exceeded"),
            }],
            certificates: BTreeMap::new(),
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
            inputs_doc: WireJson::obj([
                ("snapshot", WireJson::Str(snap_id.to_owned())),
                ("entity", WireJson::Str(entity_qname.to_owned())),
            ]),
        },
    )
}
