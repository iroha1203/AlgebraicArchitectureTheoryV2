//! `verify` パス 3：`safe_scheme`（`--all-words`：安定語長 $m_0$・最大安全スキーム・双対プローブ・反例語再評価検算）。

use crate::poly_lower::{
    PolyLowerEnv, detect_coeff_domain, expr_to_poly, formula_to_poly_equations, int_to_scalar,
    scalar_from_typed_ir_value,
};
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, build_shigure_provenance, finalize_compute_outcome,
    handle_eval_err_or_undet, map_silence_reason, parse_scalar_lit_str, run_shigure_guarded,
    run_shigure_validated, shigure_checks_to_ir,
};
use crate::verify::{VerifyMode, VerifyRequest};
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, EvidenceDoc, FieldState, Finding, FindingCode, FindingKind, InvariantRole,
    IrError, IrInvariant, IrOperation, IrResult, MissingSlot, NextAction, ProofScopeKind,
    ResponseEnvelope, Severity, UndeterminedCode, UnifiedIr, Verdict, WireJson,
    provenance_to_location,
};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::provenance::MathClause;
use archsig_shigure::ir::result::Verdict as ShVerdict;
use archsig_shigure::ir::safe_scheme::{
    SafeSchemeDualStateSpec, SafeSchemeInitialStateSpec, SafeSchemeLawSpec, SafeSchemeOpSpec,
    SafeSchemeTaskSpec, validate_safe_scheme_task,
};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr};
use archsig_shigure::solve_safe_scheme_task;
use std::collections::{BTreeMap, BTreeSet};

pub(super) struct GuardedTlaGuidance<'a> {
    pub(super) snap_id: &'a str,
    pub(super) canonical_args: &'a str,
    pub(super) entity_qname: &'a str,
    pub(super) law_module: &'a str,
    pub(super) guarded: Vec<String>,
    pub(super) msg: Option<String>,
    pub(super) caveat: &'a str,
    pub(super) applicability_detail: &'a str,
}

/// ガード付き操作により `--all-words` を判断不能とし、`tla export` を案内する共通出口。
pub(super) fn finalize_guarded_tla_guidance(
    ctx: &CompileCtx<'_>,
    cache_key: Option<&CommandCacheKey>,
    args: GuardedTlaGuidance<'_>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let mut locs = Vec::new();
    for g in &args.guarded {
        for anc in ctx
            .ir
            .dependency_graph
            .anchors_for_decl(archsig_ir::IrDeclKind::Operation, g)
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
    let msg = args.msg.unwrap_or_else(|| {
        format!(
            "guarded operation(s) [{}] lack uniform algebraic word-length bounds; run bounded TLA+ model checking",
            args.guarded.join(", ")
        )
    });
    finalize_compute_outcome(
        ctx,
        cache_key,
        ComputeOutcomeArgs {
            command: "verify",
            canonical_args: args.canonical_args,
            verdict: Verdict::Undetermined,
            interrupt_kind: None,
            summary: msg.clone(),
            findings: vec![Finding {
                id: "f_guarded_op".to_owned(),
                kind: FindingKind::UndeterminedReason,
                severity: Severity::Blocking,
                code: FindingCode::Undetermined(
                    UndeterminedCode::GuardedOperationRequiresModelCheck,
                ),
                title: msg.clone(),
                detail: archsig_ir::finding_detail::guarded_ops_detail(
                    msg,
                    args.guarded,
                    Some(args.snap_id),
                ),
                locations: locs,
            }],
            candidates: Vec::new(),
            missing_slots: Vec::new(),
            next_actions: vec![NextAction::RunTla {
                command: format!(
                    "archsig tla export --snapshot {} --law-module {} --out .archsig/tla/run1 --create-parents",
                    args.snap_id, args.law_module
                ),
                reason: "guarded operation requires TLA+ bounded model checking".to_owned(),
            }],
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: vec![BackendKind::SafeScheme],
            applicability_satisfied: false,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: false,
            caveat: args.caveat.to_owned(),
            applicability_checks: vec![archsig_ir::ApplicabilityCheck {
                name: "unguarded_global_polynomial_operations".to_owned(),
                passed: false,
                detail: args.applicability_detail.to_owned(),
            }],
            certificates: BTreeMap::new(),
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
            inputs_doc: WireJson::obj([
                ("snapshot", WireJson::Str(args.snap_id.to_owned())),
                ("entity", WireJson::Str(args.entity_qname.to_owned())),
            ]),
        },
    )
}

pub fn run_verify_safe_scheme(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    canonical_args: &str,
    cache_key: Option<&CommandCacheKey>,
    req: &VerifyRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let VerifyMode::SafeScheme {
        entity,
        param_vals,
        dual_probe,
    } = &req.mode
    else {
        return Err(IrError::usage(
            "invalid_mode",
            "expected safe-scheme verify mode",
        ));
    };
    let entity_qname = resolve_target_entity(ctx.ir, entity.as_deref())?;
    let ops: Vec<&IrOperation> = if req.ops.is_empty() {
        ctx.ir
            .operation_system
            .operations
            .values()
            .filter(|op| {
                operation_targets_entity(op, &entity_qname)
                    && req.law_module.as_deref().is_none_or(|lm| op.module == lm)
            })
            .collect()
    } else {
        let mut selected: Vec<&IrOperation> = Vec::with_capacity(req.ops.len());
        let mut seen_qnames: BTreeSet<&str> = BTreeSet::new();
        for raw_op in &req.ops {
            let (qname, op) = if let Some(lm) = req.law_module.as_deref() {
                let found = ctx
                    .ir
                    .operation_system
                    .operations
                    .get_key_value(raw_op)
                    .filter(|(_, o)| o.module == lm)
                    .or_else(|| {
                        let qualified = format!("{lm}.{raw_op}");
                        ctx.ir
                            .operation_system
                            .operations
                            .get_key_value(&qualified)
                            .filter(|(_, o)| o.module == lm)
                    });
                let (resolved_q, orig) = found.ok_or_else(|| {
                    IrError::usage("unknown_operation", format!("unknown operation `{raw_op}`"))
                })?;
                (resolved_q.as_str(), orig)
            } else {
                let (resolved_q, orig) = archsig_ir::resolve_named_decl(
                    &ctx.ir.operation_system.operations,
                    raw_op,
                    "operation",
                )?;
                (resolved_q.as_str(), orig)
            };
            if !operation_targets_entity(op, &entity_qname) {
                return Err(IrError::usage(
                    "invalid_operation",
                    format!(
                        "`--op {raw_op}` resolved to `{qname}`, which does not target entity `{entity_qname}`"
                    ),
                ));
            }
            if seen_qnames.insert(qname) {
                selected.push(op);
            }
        }
        selected.sort_by(|a, b| a.qname.cmp(&b.qname));
        selected
    };
    if ops.is_empty() {
        let mod_note = req
            .law_module
            .as_deref()
            .map_or(String::new(), |lm| format!(" in law module `{lm}`"));
        return Err(IrError::usage(
            "unknown_target",
            format!("no operations found targeting entity `{entity_qname}`{mod_note}"),
        ));
    }

    if let Some(outcome) = crate::verify::safe_scheme_control::try_run_finite_control_safe_scheme(
        ctx,
        snap_id,
        canonical_args,
        cache_key,
        req,
        &entity_qname,
        &ops,
    )? {
        return Ok(outcome);
    }

    let guarded: Vec<String> = ops
        .iter()
        .filter(|op| op.is_guarded)
        .map(|op| op.qname.clone())
        .collect();
    if !guarded.is_empty() {
        return finalize_guarded_tla_guidance(
            ctx,
            cache_key,
            GuardedTlaGuidance {
                snap_id,
                canonical_args,
                entity_qname: &entity_qname,
                law_module: &ops[0].module,
                guarded,
                msg: None,
                caveat: "conditional `when` guards preclude uniform algebraic word-length bound; bounded model checking required",
                applicability_detail: "guarded operation detected",
            },
        );
    }

    let target_invs = match collect_target_entity_invariants(
        ctx.ir,
        &entity_qname,
        &req.targets,
        req.law_module.as_deref(),
    ) {
        Ok(v) => v,
        Err(err) => {
            if let Some(multi_names) = find_multi_entity_invariants_for_entity(
                ctx.ir,
                &entity_qname,
                &req.targets,
                req.law_module.as_deref(),
            ) {
                return finalize_applicability_undet(
                    ctx,
                    snap_id,
                    canonical_args,
                    cache_key,
                    &entity_qname,
                    &ops[0].module,
                    format!(
                        "`--all-words` algebraic safe-scheme requires single-entity invariants; multi-entity invariant(s) [{}] require bounded TLA+ model checking",
                        multi_names.join(", ")
                    ),
                );
            }
            return Err(err);
        }
    };
    if let Some(guarded_inv) = target_invs.iter().find(|i| i.when_expr.is_some()) {
        return finalize_applicability_undet(
            ctx,
            snap_id,
            canonical_args,
            cache_key,
            &entity_qname,
            &ops[0].module,
            format!(
                "invariant `{}` has a `when` guard outside unguarded global algebraic equality class",
                guarded_inv.qname
            ),
        );
    }
    let ent = &ctx.ir.object_model.entities[&entity_qname];
    let domain = match infer_safe_scheme_domain(&ops, &target_invs, ctx.ir) {
        Ok(d) => d,
        Err(detail) => {
            return finalize_applicability_undet_with_code(
                ctx,
                SafeSchemeUndetArgs {
                    snap_id,
                    canonical_args,
                    cache_key,
                    entity_qname: &entity_qname,
                    law_module: &ops[0].module,
                    code: UndeterminedCode::UnsupportedCoeffRing,
                    reason: detail,
                },
            );
        }
    };

    let vars: Vec<String> = ent
        .fields
        .iter()
        .filter(|f| is_domain_scalar_ty(&f.ty, &domain))
        .map(|f| f.name.clone())
        .collect();
    if vars.is_empty() {
        return finalize_applicability_undet(
            ctx,
            snap_id,
            canonical_args,
            cache_key,
            &entity_qname,
            &target_invs[0].module,
            format!("entity `{entity_qname}` has no state fields matching domain {domain}"),
        );
    }

    let mut sh_laws = Vec::new();
    for inv in &target_invs {
        let pname = &inv.entity_params[0].0;
        let p_env = PolyLowerEnv {
            ir: ctx.ir,
            snapshot_id: Some(snap_id),
            domain: domain.clone(),
            var_polys: BTreeMap::new(),
            entity_params: BTreeSet::from([pname.clone()]),
            field_vars: vars
                .iter()
                .map(|v| ((pname.clone(), v.clone()), PolyExpr::state(v)))
                .collect(),
            post_field_vars: BTreeMap::new(),
            arg_vars: BTreeMap::new(),
        };
        let eqs = match formula_to_poly_equations(&inv.body, &p_env) {
            Ok(eqs) => eqs,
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
                            command: "verify",
                            canonical_args,
                            cache_key,
                            snap_id: Some(snap_id),
                            backends_used: vec![BackendKind::SafeScheme],
                            inputs_doc: WireJson::obj([
                                ("snapshot", WireJson::Str(snap_id.to_owned())),
                                ("invariant", WireJson::Str(inv.qname.clone())),
                            ]),
                        },
                        crate::shigure_bridge::poly_lower_err_to_eval_err(
                            Some(snap_id),
                            e,
                            UndeterminedCode::ApplicabilityConditionNotMet,
                            &format!("invariant `{}`", inv.qname),
                        ),
                    );
                }
                return finalize_applicability_undet(
                    ctx,
                    snap_id,
                    canonical_args,
                    cache_key,
                    &entity_qname,
                    &inv.module,
                    format!("invariant `{}`: {}", inv.qname, e.message()),
                );
            }
        };
        for (idx, poly) in eqs.into_iter().enumerate() {
            sh_laws.push(SafeSchemeLawSpec {
                name: if idx == 0 {
                    inv.qname.clone()
                } else {
                    format!("{}#{idx}", inv.qname)
                },
                poly,
            });
        }
    }

    let mut op_name_counts: BTreeMap<&str, usize> = BTreeMap::new();
    for op in &ops {
        *op_name_counts.entry(op.name.as_str()).or_insert(0) += 1;
    }
    let mut sh_ops = Vec::with_capacity(ops.len());
    for op in &ops {
        let op_spec_name = if op_name_counts.get(op.name.as_str()).copied().unwrap_or(0) > 1 {
            op.qname.clone()
        } else {
            op.name.clone()
        };
        let ent_param = op
            .params
            .iter()
            .find(|(_, t)| t.target_qname() == Some(entity_qname.as_str()))
            .map(|(n, _)| n.clone())
            .ok_or_else(|| IrError::invalid("missing_entity_param", "missing entity param"))?;
        let mut arg_vars = BTreeMap::new();
        for (pn, _) in &op.params {
            if pn == &ent_param {
                continue;
            }
            let full_key = format!("{}.{pn}", op.name);
            let q_key = format!("{}.{pn}", op.qname);
            if let Some(raw_val) = param_vals
                .get(&full_key)
                .or_else(|| param_vals.get(&q_key))
                .or_else(|| param_vals.get(pn))
            {
                let lit = parse_scalar_lit_str(raw_val, &domain).ok_or_else(|| {
                    IrError::usage(
                        "invalid_param_val",
                        format!("invalid `--param-val {pn}={raw_val}` for coeff domain {domain}"),
                    )
                })?;
                arg_vars.insert(pn.clone(), PolyExpr::constant(lit));
            }
        }
        let p_env = PolyLowerEnv {
            ir: ctx.ir,
            snapshot_id: Some(snap_id),
            domain: domain.clone(),
            var_polys: BTreeMap::new(),
            entity_params: BTreeSet::from([ent_param.clone()]),
            field_vars: vars
                .iter()
                .map(|v| ((ent_param.clone(), v.clone()), PolyExpr::state(v)))
                .collect(),
            post_field_vars: BTreeMap::new(),
            arg_vars,
        };
        let mut updates: BTreeMap<String, PolyExpr> = vars
            .iter()
            .map(|v| (v.clone(), PolyExpr::state(v)))
            .collect();
        for pa in &op.post_assigns {
            if vars.contains(&pa.field) {
                let poly = match expr_to_poly(&pa.value, &p_env, 0) {
                    Ok(p) => p,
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
                                    command: "verify",
                                    canonical_args,
                                    cache_key,
                                    snap_id: Some(snap_id),
                                    backends_used: vec![BackendKind::SafeScheme],
                                    inputs_doc: WireJson::obj([
                                        ("snapshot", WireJson::Str(snap_id.to_owned())),
                                        ("operation", WireJson::Str(op.qname.clone())),
                                    ]),
                                },
                                crate::shigure_bridge::poly_lower_err_to_eval_err(
                                    Some(snap_id),
                                    e,
                                    UndeterminedCode::ApplicabilityConditionNotMet,
                                    &format!("operation `{}`", op.qname),
                                ),
                            );
                        }
                        return finalize_applicability_undet(
                            ctx,
                            snap_id,
                            canonical_args,
                            cache_key,
                            &entity_qname,
                            &op.module,
                            format!("operation `{}`: {}", op.qname, e.message()),
                        );
                    }
                };
                updates.insert(pa.field.clone(), poly);
            }
        }
        sh_ops.push(SafeSchemeOpSpec {
            name: op_spec_name,
            guard: None,
            updates,
        });
    }

    let snap = &ctx.ir.object_model.snapshots[snap_id];
    let mut initial_states = Vec::new();
    let mut dual_states = Vec::new();
    let mut unobserved_slots = Vec::new();
    let mut missing_entries = Vec::new();

    for (sid, subj) in &snap.subjects {
        if subj.type_qname != entity_qname {
            continue;
        }
        let mut values = BTreeMap::new();
        let mut missing_this = false;
        for v in &vars {
            match subj.fields.get(v) {
                Some(FieldState::Known { value, ty, .. }) => {
                    if let Some(lit) = scalar_from_typed_ir_value(value, ty, &domain) {
                        values.insert(v.clone(), lit);
                    }
                }
                _ => {
                    missing_this = true;
                    unobserved_slots.push(format!("{sid}.{v}"));
                    missing_entries.push(MissingSlot {
                        snapshot: snap_id.to_owned(),
                        subject: sid.clone(),
                        field: v.clone(),
                        field_type: format!("{domain}"),
                        suggested_locations: provenance_to_location(&subj.provenance)
                            .into_iter()
                            .collect(),
                    });
                }
            }
        }
        if !missing_this && values.len() == vars.len() {
            if *dual_probe {
                let one = int_to_scalar(&1.into(), &domain)
                    .map_err(|e| IrError::invalid("invalid_coeff_domain", e.message()))?;
                let zero = int_to_scalar(&0.into(), &domain)
                    .map_err(|e| IrError::invalid("invalid_coeff_domain", e.message()))?;
                for dir_var in &vars {
                    let mut dvals = BTreeMap::new();
                    for (k, base_v) in &values {
                        let eps = if k == dir_var {
                            one.clone()
                        } else {
                            zero.clone()
                        };
                        dvals.insert(k.clone(), (base_v.clone(), eps));
                    }
                    dual_states.push(SafeSchemeDualStateSpec {
                        id: format!("{sid}__dual_{dir_var}"),
                        control_location: None,
                        values: dvals,
                    });
                }
            }
            initial_states.push(SafeSchemeInitialStateSpec {
                id: sid.clone(),
                control_location: None,
                values,
            });
        }
    }

    let spec = SafeSchemeTaskSpec {
        name: format!("{entity_qname}::safe_scheme"),
        coeff_domain: domain,
        provenance: build_shigure_provenance(ctx.ir, vec![MathClause::AatCh24Set24Dot1]),
        vars,
        laws: sh_laws,
        operations: sh_ops,
        control_locations: Vec::new(),
        control_transitions: Vec::new(),
        initial_states,
        dual_states,
        unobserved_slots,
    };

    let mut inputs_pairs = vec![
        ("snapshot", WireJson::Str(snap_id.to_owned())),
        ("entity", WireJson::Str(entity_qname.clone())),
    ];
    if !req.ops.is_empty() {
        inputs_pairs.push((
            "ops",
            WireJson::Arr(ops.iter().map(|o| WireJson::Str(o.qname.clone())).collect()),
        ));
    }
    let inputs_doc = WireJson::obj(inputs_pairs);
    let sh_out = match run_shigure_validated(ctx.ir, ctx.control, "safe_scheme_validation", || {
        validate_safe_scheme_task(spec)
    })
    .and_then(|checked| {
        run_shigure_guarded(ctx.ir, ctx.control, || solve_safe_scheme_task(&checked))
    }) {
        Ok(o) => o,
        Err(e) => {
            return handle_eval_err_or_undet(
                ctx,
                "verify",
                canonical_args,
                vec![BackendKind::SafeScheme],
                inputs_doc,
                e,
            );
        }
    };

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
        let (mem_cert, mem_ok) = build_uniform_membership_certificate(ss);
        certs.insert("uniform_word_length_membership".to_owned(), mem_cert);
        if !mem_ok {
            reeval_ok = false;
        }
        for st in &ss.initial_state_results {
            if let Some(word) = &st.counterexample_word {
                let locs = snap
                    .subjects
                    .get(&st.id)
                    .and_then(|s| provenance_to_location(&s.provenance))
                    .into_iter()
                    .collect();
                findings.push(Finding {
                    id: format!("f_word_{}", st.id),
                    kind: FindingKind::Counterexample,
                    severity: Severity::Blocking,
                    code: FindingCode::Domain(
                        archsig_ir::DomainFindingCode::SafeSchemeCounterexampleWord,
                    ),
                    title: format!(
                        "初期状態 `{}` で最短反例語 [{}] を検出",
                        st.id,
                        word.join(" -> ")
                    ),
                    detail: WireJson::obj([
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
                    ]),
                    locations: locs,
                });
            }
        }
        for dst in &ss.dual_state_results {
            if dst.safe_for_all_words && dst.counterexample_word.is_none() {
                continue;
            }
            let orig_sid = dst.id.split("__dual_").next().unwrap_or(&dst.id);
            let locs = snap
                .subjects
                .get(orig_sid)
                .and_then(|s| provenance_to_location(&s.provenance))
                .into_iter()
                .collect();
            let word = dst.counterexample_word.clone().unwrap_or_default();
            findings.push(Finding {
                id: format!("f_dual_word_{}", dst.id),
                kind: FindingKind::Counterexample,
                severity: Severity::Blocking,
                code: FindingCode::Domain(
                    archsig_ir::DomainFindingCode::SafeSchemeDualCounterexampleWord,
                ),
                title: format!(
                    "双対数接プローブ `{}` で一次非被約性／反例語 [{}] を検出",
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
    }

    if !reeval_ok && matches!(sh_out.verdict, ShVerdict::Established | ShVerdict::Refuted) {
        return finalize_applicability_undet(
            ctx,
            snap_id,
            canonical_args,
            cache_key,
            &entity_qname,
            &target_invs[0].module,
            "independent reevaluation failed verification for safe scheme result".to_owned(),
        );
    }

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
                    "safe scheme established on `{entity_qname}` (stabilizing_word_length m0={m0})"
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
                caveat: format!("pullback ideal chain stabilized at word length m0={m0}"),
                applicability_checks: checks,
                certificates: certs,
                reevaluation_doc: reeval_doc,
                inputs_doc: WireJson::obj([
                    ("snapshot", WireJson::Str(snap_id.to_owned())),
                    ("entity", WireJson::Str(entity_qname)),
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
                    "safe scheme refuted on `{entity_qname}` (shortest counterexample word found, m0={m0})"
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
                caveat: "shortest counterexample word verified against initial snapshot state"
                    .to_owned(),
                applicability_checks: checks,
                certificates: certs,
                reevaluation_doc: reeval_doc,
                inputs_doc: WireJson::obj([
                    ("snapshot", WireJson::Str(snap_id.to_owned())),
                    ("entity", WireJson::Str(entity_qname)),
                ]),
            },
        ),
        ShVerdict::Undetermined(reason) => {
            let (code, detail, acts) = map_silence_reason(reason);
            findings.push(Finding {
                id: "f_safe_undet".to_owned(),
                kind: FindingKind::UndeterminedReason,
                severity: Severity::Blocking,
                code: FindingCode::Undetermined(code),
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
                    caveat: "safe_scheme applicability check failed".to_owned(),
                    applicability_checks: checks,
                    certificates: certs,
                    reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
                    inputs_doc: WireJson::obj([("snapshot", WireJson::Str(snap_id.to_owned()))]),
                },
            )
        }
    }
}

pub(super) fn finalize_applicability_undet(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    canonical_args: &str,
    cache_key: Option<&CommandCacheKey>,
    entity_qname: &str,
    law_module: &str,
    reason: String,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    finalize_applicability_undet_with_code(
        ctx,
        SafeSchemeUndetArgs {
            snap_id,
            canonical_args,
            cache_key,
            entity_qname,
            law_module,
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            reason,
        },
    )
}

pub(super) struct SafeSchemeUndetArgs<'a> {
    pub(super) snap_id: &'a str,
    pub(super) canonical_args: &'a str,
    pub(super) cache_key: Option<&'a CommandCacheKey>,
    pub(super) entity_qname: &'a str,
    pub(super) law_module: &'a str,
    pub(super) code: UndeterminedCode,
    pub(super) reason: String,
}

pub(super) fn finalize_applicability_undet_with_code(
    ctx: &CompileCtx<'_>,
    args: SafeSchemeUndetArgs<'_>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let SafeSchemeUndetArgs {
        snap_id,
        canonical_args,
        cache_key,
        entity_qname,
        law_module,
        code,
        reason,
    } = args;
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
                id: "f_safe_app".to_owned(),
                kind: FindingKind::UndeterminedReason,
                severity: Severity::Blocking,
                code: FindingCode::Undetermined(code),
                title: reason.clone(),
                detail: archsig_ir::finding_detail::undetermined_detail(code, reason),
                locations: Vec::new(),
            }],
            candidates: Vec::new(),
            missing_slots: Vec::new(),
            next_actions: vec![NextAction::RunTla {
                command: format!(
                    "archsig tla export --snapshot {snap_id} --law-module {law_module} --out .archsig/tla/run1 --create-parents"
                ),
                reason: "non-polynomial or guarded invariant requires TLA+ bounded model checking"
                    .to_owned(),
            }],
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: vec![BackendKind::SafeScheme],
            applicability_satisfied: false,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: false,
            caveat: "safe_scheme requires unguarded polynomial equality invariants".to_owned(),
            applicability_checks: vec![archsig_ir::ApplicabilityCheck {
                name: "unguarded_global_polynomial_equations".to_owned(),
                passed: false,
                detail: "formula or coeff ring out of safe_scheme equality scope".to_owned(),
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

pub(super) fn resolve_target_entity(ir: &UnifiedIr, explicit: Option<&str>) -> IrResult<String> {
    if let Some(raw) = explicit {
        return archsig_ir::resolve_named_decl_fmt(
            &ir.object_model.entities,
            raw,
            "entity",
            "entity",
            Some("use `Schema.Entity`"),
        )
        .map(|(qname, _)| qname.clone());
    }
    if ir.object_model.entities.len() == 1 {
        return Ok(ir
            .object_model
            .entities
            .keys()
            .next()
            .cloned()
            .unwrap_or_default());
    }
    Err(IrError::usage(
        "ambiguous_entity",
        "multiple entities in schema; pass `--entity <Entity>` with `--all-words`",
    ))
}

pub(super) fn operation_targets_entity(op: &IrOperation, entity_qname: &str) -> bool {
    op.mutated_fields.iter().any(|(tq, _)| tq == entity_qname)
        || op
            .params
            .iter()
            .any(|(_, t)| t.target_qname() == Some(entity_qname))
}

pub(super) fn collect_target_entity_invariants<'a>(
    ir: &'a UnifiedIr,
    entity_qname: &str,
    explicit_targets: &[String],
    law_module: Option<&str>,
) -> IrResult<Vec<&'a IrInvariant>> {
    let mut out = Vec::new();
    for inv in ir.constraint_system.invariants.values() {
        if let Some(lm) = law_module
            && inv.module != lm
        {
            continue;
        }
        if !explicit_targets.is_empty()
            && !explicit_targets
                .iter()
                .any(|t| t == &inv.qname || t == &inv.name)
        {
            continue;
        }
        if explicit_targets.is_empty() && inv.role != InvariantRole::Required {
            continue;
        }
        if inv.entity_params.len() == 1
            && inv.scalar_params.is_empty()
            && inv.entity_params[0].1.target_qname() == Some(entity_qname)
        {
            out.push(inv);
        }
    }
    if out.is_empty() {
        let mod_note = law_module.map_or(String::new(), |lm| format!(" in law module `{lm}`"));
        return Err(IrError::usage(
            "unknown_target",
            format!(
                "no single-entity invariant found on `{entity_qname}`{mod_note} for `--all-words`"
            ),
        ));
    }
    Ok(out)
}

pub(super) fn find_multi_entity_invariants_for_entity(
    ir: &UnifiedIr,
    entity_qname: &str,
    explicit_targets: &[String],
    law_module: Option<&str>,
) -> Option<Vec<String>> {
    let mut names = Vec::new();
    for inv in ir.constraint_system.invariants.values() {
        if let Some(lm) = law_module
            && inv.module != lm
        {
            continue;
        }
        if !explicit_targets.is_empty()
            && !explicit_targets
                .iter()
                .any(|t| t == &inv.qname || t == &inv.name)
        {
            continue;
        }
        if explicit_targets.is_empty() && inv.role != InvariantRole::Required {
            continue;
        }
        if inv.entity_params.len() > 1
            && inv
                .entity_params
                .iter()
                .any(|(_, t)| t.target_qname() == Some(entity_qname))
        {
            names.push(inv.qname.clone());
        }
    }
    (!names.is_empty()).then_some(names)
}

fn infer_safe_scheme_domain(
    ops: &[&IrOperation],
    invs: &[&IrInvariant],
    ir: &UnifiedIr,
) -> Result<CoeffDomain, String> {
    let mut exprs = Vec::new();
    let mut params = Vec::new();
    for op in ops {
        params.extend(op.params.iter().cloned());
        for pa in &op.post_assigns {
            exprs.push(&pa.value);
        }
    }
    for inv in invs {
        params.extend(inv.entity_params.iter().cloned());
        params.extend(inv.scalar_params.iter().cloned());
        exprs.push(&inv.body);
    }
    detect_coeff_domain(&exprs, &params, ir).map_err(|e| e.message())
}

pub(crate) fn collect_target_entity_invariants_pub<'a>(
    ir: &'a UnifiedIr,
    entity_qname: &str,
    explicit_targets: &[String],
    law_module: Option<&str>,
) -> IrResult<Vec<&'a IrInvariant>> {
    collect_target_entity_invariants(ir, entity_qname, explicit_targets, law_module)
}

/// 定理 24.3 / 24.4: 普遍語長安定化に伴う所属恒等式証明（$f_j^*(g) = \sum p_{j,g,u} u$）と
/// 独立多項式展開再検算結果を明示証跡として構築する。
pub(crate) fn build_uniform_membership_certificate(
    ss: &archsig_shigure::ir::result::safe_scheme::SafeSchemeOutcomeDetail,
) -> (WireJson, bool) {
    let all_verified = ss.closure_identities.iter().all(|id| id.verified);
    let identities_wire: Vec<WireJson> = ss
        .closure_identities
        .iter()
        .map(|id| id.to_json())
        .collect();
    let cert = WireJson::obj([
        ("theorem", WireJson::Str("SHIGURE_Thm_24.3_24.4".to_owned())),
        (
            "stabilizing_word_length",
            WireJson::Nat(ss.stabilizing_word_length as u64),
        ),
        (
            "closure_identity_count",
            WireJson::Nat(ss.closure_identities.len() as u64),
        ),
        ("all_identities_verified", WireJson::Bool(all_verified)),
        (
            "non_reduced_preserved",
            WireJson::Bool(ss.non_reduced_preserved),
        ),
        (
            "independent_reevaluation_verified",
            WireJson::Bool(all_verified && ss.reevaluation.matched),
        ),
        ("identities", WireJson::Arr(identities_wire)),
    ]);
    (cert, all_verified)
}

pub(super) fn is_domain_scalar_ty(ty: &ResolvedType, domain: &CoeffDomain) -> bool {
    match (ty, domain) {
        (ResolvedType::Z, CoeffDomain::Z) | (ResolvedType::Q, CoeffDomain::Q) => true,
        (ResolvedType::Fp(p1), CoeffDomain::Fp(p2)) => p1 == p2,
        _ => false,
    }
}
