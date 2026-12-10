//! `compose --compare-reading --coeff-target` 用：非平坦係数変更時の定義域交差増分・値写像降下検査
//! （AAT 第14章 §14.6 定理14.13・例14.14・命題14.15・命題14.16・付録C §C.8 命題C.10）。

use crate::compose::{ComposeUndetArgs, parse_coeff_target};
use crate::poly_lower::{
    PolyLowerEnv, PolyLowerError, entity_or_arrow_qname, expr_to_poly, poly_to_affine_row,
};
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, finalize_compute_outcome, finalize_interrupted,
    run_shigure_guarded, try_load_cached_compute,
};
use archsig_eval::EvalError;
use archsig_ir::model::{IrOperation, IrSnapshot};
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, Finding, FindingCode, FindingKind, IrResult,
    ProofScopeKind, ResourceLimitInfo, ResponseEnvelope, Severity, SourceLocation, TypedExpr,
    TypedExprKind, UndeterminedCode, Verdict, WireJson, provenance_to_location,
};
use archsig_lang::ast::expr::{BinaryOp, QuantKind};
use archsig_lang::check::schema::ResolvedType;
use archsig_lang::typed::TypedQuantDomain;
use archsig_shigure::algebra::modular_domain_tor::{
    ModularDomainReport, ModularDomainSpec, analyze_modular_domain_transport,
};
use archsig_shigure::algebra::poly::AlgebraError;
use archsig_shigure::algebra::snf::SnfFactorizationZ;
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use num_bigint::BigInt;
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) enum CompareAuxStatus {
    Clean,
    Refuted,
    Undetermined(Box<crate::compose::ComposeUndetPayload>),
    Interrupted(archsig_common::control::Signal, String),
}

struct ExtractedGuardedOp {
    qname: String,
    u_gens: Vec<Vec<BigInt>>,
    value_map_u: Option<Vec<Vec<BigInt>>>,
    ambient_fields: Vec<String>,
}

pub(crate) struct CompareReadingAuxTarget<'a> {
    pub(crate) coarse_mod: &'a str,
    pub(crate) fine_mod: &'a str,
    pub(crate) target_domain: &'a CoeffDomain,
    pub(crate) snap_opt: Option<&'a IrSnapshot>,
}

pub(crate) struct StandaloneCompareDiagArgs<'a> {
    pub(crate) canon: &'a str,
    pub(crate) cache_key: Option<&'a CommandCacheKey>,
    pub(crate) coarse_mod: &'a str,
    pub(crate) fine_mod: &'a str,
    pub(crate) coeff_target: Option<&'a str>,
    pub(crate) snap_opt: Option<&'a IrSnapshot>,
    pub(crate) inputs_doc: &'a WireJson,
}

/// 補助診断として `modular_domain_transport` と `spectral_comparison` を実行し、`certs`/`findings` へ追記する。
pub(crate) fn append_compare_reading_domain_and_spectral(
    ctx: &CompileCtx<'_>,
    target: &CompareReadingAuxTarget<'_>,
    backends: &mut Vec<BackendKind>,
    certs: &mut BTreeMap<String, WireJson>,
    findings: &mut Vec<Finding>,
) -> IrResult<CompareAuxStatus> {
    let CompareReadingAuxTarget {
        coarse_mod,
        fine_mod,
        target_domain,
        snap_opt,
    } = *target;
    let mut refuted = false;
    match run_modular_domain_pair_checks(ctx, coarse_mod, fine_mod, target_domain, snap_opt)? {
        ModularRunOutcome::None => {}
        ModularRunOutcome::Interrupted(sig, detail) => {
            return Ok(CompareAuxStatus::Interrupted(sig, detail));
        }
        ModularRunOutcome::Undetermined(payload) => {
            return Ok(CompareAuxStatus::Undetermined(payload));
        }
        ModularRunOutcome::Done {
            reports_wire,
            obstructed_findings,
        } => {
            if !backends.contains(&BackendKind::Diagnostics) {
                backends.push(BackendKind::Diagnostics);
            }
            certs.insert("modular_domain_transport".to_owned(), reports_wire);
            if !obstructed_findings.is_empty() {
                refuted = true;
                findings.extend(obstructed_findings);
            }
        }
    }

    match crate::compose::spectral_diag::run_spectral_patch_checks(
        ctx, coarse_mod, fine_mod, snap_opt,
    )? {
        crate::compose::spectral_diag::SpectralRunOutcome::None => {}
        crate::compose::spectral_diag::SpectralRunOutcome::Interrupted(sig, detail) => {
            return Ok(CompareAuxStatus::Interrupted(sig, detail));
        }
        crate::compose::spectral_diag::SpectralRunOutcome::Undetermined(
            code,
            limit_info,
            detail,
        ) => {
            return Ok(CompareAuxStatus::Undetermined(
                crate::compose::ComposeUndetPayload::from_eval(
                    code,
                    limit_info,
                    BTreeSet::new(),
                    Vec::new(),
                    detail,
                ),
            ));
        }
        crate::compose::spectral_diag::SpectralRunOutcome::Done {
            report_wire,
            mismatch_finding,
        } => {
            if !backends.contains(&BackendKind::Diagnostics) {
                backends.push(BackendKind::Diagnostics);
            }
            certs.insert("spectral_comparison".to_owned(), report_wire);
            if let Some(f) = mismatch_finding {
                refuted = true;
                findings.push(f);
            }
        }
    }

    Ok(if refuted {
        CompareAuxStatus::Refuted
    } else {
        CompareAuxStatus::Clean
    })
}

/// 不変条件を持たないモジュール組に対し、`modular_domain_transport` や `spectral_comparison` が
/// 適用可能なら単独の `compose --compare-reading` 結果として完結させる。
pub(crate) fn try_run_standalone_compare_reading_diagnostics(
    ctx: &CompileCtx<'_>,
    args: &StandaloneCompareDiagArgs<'_>,
) -> IrResult<Option<(ResponseEnvelope, EvidenceDoc)>> {
    let StandaloneCompareDiagArgs {
        canon,
        cache_key,
        coarse_mod,
        fine_mod,
        coeff_target,
        snap_opt,
        inputs_doc,
    } = *args;
    let target_domain = parse_coeff_target(coeff_target, CoeffDomain::Q)?;
    if let Some(ck) = cache_key
        && let Some(hit) = try_load_cached_compute(ctx, ck)?
    {
        return Ok(Some(hit));
    }
    let mut backends = Vec::new();
    let mut certs = BTreeMap::new();
    let mut findings = Vec::new();
    match append_compare_reading_domain_and_spectral(
        ctx,
        &CompareReadingAuxTarget {
            coarse_mod,
            fine_mod,
            target_domain: &target_domain,
            snap_opt,
        },
        &mut backends,
        &mut certs,
        &mut findings,
    )? {
        CompareAuxStatus::Interrupted(sig, detail) => {
            return finalize_interrupted(
                ctx,
                "compose",
                canon,
                sig,
                detail,
                backends,
                inputs_doc.clone(),
            )
            .map(Some);
        }
        CompareAuxStatus::Undetermined(payload) => {
            let snap_ref = payload
                .missing_slots
                .iter()
                .next()
                .map(|k| k.snapshot.as_str())
                .filter(|s| !s.is_empty())
                .or_else(|| snap_opt.map(|s| s.id.as_str()))
                .unwrap_or("");
            let mslots = crate::shigure_bridge::slot_keys_to_missing_slots(
                ctx.ir,
                snap_ref,
                &payload.missing_slots,
            );
            return crate::compose::finalize_compose_undet_structured(
                ctx,
                ComposeUndetArgs {
                    canon,
                    cache_key,
                    backends,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    code: payload.code,
                    detail: payload.detail,
                    locations: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc: inputs_doc.clone(),
                },
                payload.limit_info,
                mslots,
                payload.guarded_operations,
            )
            .map(Some);
        }
        CompareAuxStatus::Clean | CompareAuxStatus::Refuted => {}
    }

    if certs.is_empty() {
        return Ok(None);
    }
    let verdict = if findings.iter().any(|f| f.severity == Severity::Blocking) {
        Verdict::Refuted
    } else {
        Verdict::Established
    };
    let cands = if verdict == Verdict::Established {
        vec![CandidateEntry {
            index: 0,
            kind: "compare_reading_summary".to_owned(),
            label: format!("compare-reading `{coarse_mod}` vs `{fine_mod}` over {target_domain}"),
            cost: None,
            payload: WireJson::Obj(certs.clone().into()),
        }]
    } else {
        Vec::new()
    };
    finalize_compute_outcome(
        ctx,
        cache_key,
        ComputeOutcomeArgs {
            command: "compose",
            canonical_args: canon,
            verdict,
            interrupt_kind: None,
            summary: format!(
                "compare-reading `{coarse_mod}` vs `{fine_mod}`: {}",
                verdict.as_str()
            ),
            findings,
            candidates: cands,
            missing_slots: Vec::new(),
            next_actions: Vec::new(),
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: backends,
            applicability_satisfied: true,
            bounded: true,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: verdict == Verdict::Established,
            caveat: "modular domain transport and spectral invariant comparison evaluated"
                .to_owned(),
            applicability_checks: Vec::new(),
            certificates: certs,
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
            inputs_doc: inputs_doc.clone(),
        },
    )
    .map(Some)
}

enum ModularRunOutcome {
    None,
    Interrupted(archsig_common::control::Signal, String),
    Undetermined(Box<crate::compose::ComposeUndetPayload>),
    Done {
        reports_wire: WireJson,
        obstructed_findings: Vec<Finding>,
    },
}

fn run_modular_domain_pair_checks(
    ctx: &CompileCtx<'_>,
    coarse_mod: &str,
    fine_mod: &str,
    target_domain: &CoeffDomain,
    snap_opt: Option<&IrSnapshot>,
) -> IrResult<ModularRunOutcome> {
    let ops: Vec<&IrOperation> = ctx
        .ir
        .operation_system
        .operations
        .values()
        .filter(|op| (op.module == coarse_mod || op.module == fine_mod) && op.when_expr.is_some())
        .collect();
    if ops.is_empty() {
        return Ok(ModularRunOutcome::None);
    }

    // 型ごとに線形同次ガードを持つ操作をまとめる（決定論的順序）
    let mut by_entity: BTreeMap<String, Vec<&IrOperation>> = BTreeMap::new();
    for op in ops {
        if let Some(ent_q) = single_entity_param_type(op) {
            by_entity.entry(ent_q).or_default().push(op);
        }
    }

    let limits = ctx.ir.limits.clone();
    let mut report_wires = Vec::new();
    let mut findings = Vec::new();

    for (ent_qname, group) in by_entity {
        let mut ambient_fields = BTreeSet::new();
        for op in &group {
            if let Some(w) = &op.when_expr {
                collect_entity_field_names(w, &mut ambient_fields);
            }
        }
        if ambient_fields.is_empty() {
            continue;
        }
        let field_vec: Vec<String> = ambient_fields.into_iter().collect();
        let mut extracted = Vec::new();
        for op in group {
            match extract_guarded_op(ctx, op, &ent_qname, &field_vec) {
                Ok(Some(e)) => extracted.push(e),
                Ok(None) => {}
                Err(EvalError::Interrupted { signal, detail }) => {
                    return Ok(ModularRunOutcome::Interrupted(signal, detail));
                }
                Err(EvalError::Undetermined {
                    code,
                    limit_info,
                    detail,
                    missing_slots,
                    guarded_operations,
                }) => {
                    return Ok(ModularRunOutcome::Undetermined(
                        crate::compose::ComposeUndetPayload::from_eval(
                            code,
                            limit_info,
                            missing_slots,
                            guarded_operations,
                            detail,
                        ),
                    ));
                }
                Err(other) => {
                    return Ok(ModularRunOutcome::Undetermined(
                        crate::compose::ComposeUndetPayload::simple(
                            UndeterminedCode::ApplicabilityConditionNotMet,
                            other.to_string(),
                        ),
                    ));
                }
            }
        }
        if extracted.is_empty() {
            continue;
        }
        let locations = entity_locations(ctx, snap_opt, &ent_qname);
        if extracted.len() == 1 {
            let op = &extracted[0];
            if op.value_map_u.is_none() {
                continue;
            }
            let spec = ModularDomainSpec {
                ambient_dim: op.ambient_fields.len(),
                ambient_relations: Vec::new(),
                u_gens: op.u_gens.clone(),
                v_gens: Vec::new(),
                value_map_u: op.value_map_u.clone(),
                target_domain: target_domain.clone(),
            };
            match run_single_domain_spec(ctx, &spec, &limits) {
                Ok(rep) => {
                    push_report_and_findings(
                        &rep,
                        &DomainFindingTarget {
                            op_u: &op.qname,
                            op_v: None,
                            emit_intersection: true,
                            ambient_fields: &op.ambient_fields,
                            locations: &locations,
                        },
                        &mut report_wires,
                        &mut findings,
                    );
                }
                Err(stop) => return Ok(stop),
            }
        } else {
            for i in 0..extracted.len() {
                for j in (i + 1)..extracted.len() {
                    let op_u = &extracted[i];
                    let op_v = &extracted[j];
                    let specs = build_pair_specs(op_u, op_v, target_domain);
                    for (label_u, label_v, emit_intersection, spec) in specs {
                        match run_single_domain_spec(ctx, &spec, &limits) {
                            Ok(rep) => {
                                push_report_and_findings(
                                    &rep,
                                    &DomainFindingTarget {
                                        op_u: label_u,
                                        op_v: Some(label_v),
                                        emit_intersection,
                                        ambient_fields: &op_u.ambient_fields,
                                        locations: &locations,
                                    },
                                    &mut report_wires,
                                    &mut findings,
                                );
                            }
                            Err(stop) => return Ok(stop),
                        }
                    }
                }
            }
        }
    }

    if report_wires.is_empty() {
        return Ok(ModularRunOutcome::None);
    }
    Ok(ModularRunOutcome::Done {
        reports_wire: WireJson::Arr(report_wires),
        obstructed_findings: findings,
    })
}

fn build_pair_specs<'a>(
    op_u: &'a ExtractedGuardedOp,
    op_v: &'a ExtractedGuardedOp,
    target_domain: &CoeffDomain,
) -> Vec<(&'a str, &'a str, bool, ModularDomainSpec)> {
    let mut out = vec![(
        op_u.qname.as_str(),
        op_v.qname.as_str(),
        true,
        ModularDomainSpec {
            ambient_dim: op_u.ambient_fields.len(),
            ambient_relations: Vec::new(),
            u_gens: op_u.u_gens.clone(),
            v_gens: op_v.u_gens.clone(),
            value_map_u: op_u.value_map_u.clone(),
            target_domain: target_domain.clone(),
        },
    )];
    if op_v.value_map_u.is_some() {
        out.push((
            op_v.qname.as_str(),
            op_u.qname.as_str(),
            false,
            ModularDomainSpec {
                ambient_dim: op_u.ambient_fields.len(),
                ambient_relations: Vec::new(),
                u_gens: op_v.u_gens.clone(),
                v_gens: op_u.u_gens.clone(),
                value_map_u: op_v.value_map_u.clone(),
                target_domain: target_domain.clone(),
            },
        ));
    }
    out
}

fn run_single_domain_spec(
    ctx: &CompileCtx<'_>,
    spec: &ModularDomainSpec,
    limits: &archsig_shigure::limits::ShigureLimits,
) -> Result<ModularDomainReport, ModularRunOutcome> {
    match run_shigure_guarded(ctx.ir, ctx.control, || {
        analyze_modular_domain_transport(spec, limits)
    }) {
        Ok(Ok(rep)) => {
            if !rep.verified {
                return Err(ModularRunOutcome::Undetermined(
                    crate::compose::ComposeUndetPayload::simple(
                        UndeterminedCode::ApplicabilityConditionNotMet,
                        "modular domain transport independent verification failed".to_owned(),
                    ),
                ));
            }
            Ok(rep)
        }
        Ok(Err(AlgebraError::Cancelled { signal, detail })) => {
            Err(ModularRunOutcome::Interrupted(signal, detail))
        }
        Ok(Err(AlgebraError::ResourceLimitExceeded {
            limit_name,
            limit,
            observed,
            detail,
        })) => Err(ModularRunOutcome::Undetermined(
            crate::compose::ComposeUndetPayload::from_eval(
                UndeterminedCode::ResourceLimitExceeded,
                Some(ResourceLimitInfo::new(limit_name, limit, observed)),
                BTreeSet::new(),
                Vec::new(),
                detail,
            ),
        )),
        Ok(Err(AlgebraError::UnobservedDependency { slots })) => Err(
            ModularRunOutcome::Undetermined(crate::compose::ComposeUndetPayload::from_eval(
                UndeterminedCode::UnobservedDependency,
                None,
                crate::shigure_bridge::raw_slots_to_keys(None, &slots),
                Vec::new(),
                format!("unobserved dependency: {}", slots.join(", ")),
            )),
        ),
        Ok(Err(other)) => Err(ModularRunOutcome::Undetermined(
            crate::compose::ComposeUndetPayload::simple(
                UndeterminedCode::ApplicabilityConditionNotMet,
                other.to_string(),
            ),
        )),
        Err(EvalError::Interrupted { signal, detail }) => {
            Err(ModularRunOutcome::Interrupted(signal, detail))
        }
        Err(EvalError::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
            guarded_operations,
        }) => Err(ModularRunOutcome::Undetermined(
            crate::compose::ComposeUndetPayload::from_eval(
                code,
                limit_info,
                missing_slots,
                guarded_operations,
                detail,
            ),
        )),
        Err(other) => Err(ModularRunOutcome::Undetermined(
            crate::compose::ComposeUndetPayload::simple(
                UndeterminedCode::ApplicabilityConditionNotMet,
                other.to_string(),
            ),
        )),
    }
}

struct DomainFindingTarget<'a> {
    op_u: &'a str,
    op_v: Option<&'a str>,
    emit_intersection: bool,
    ambient_fields: &'a [String],
    locations: &'a [SourceLocation],
}

fn push_report_and_findings(
    rep: &ModularDomainReport,
    target: &DomainFindingTarget<'_>,
    report_wires: &mut Vec<WireJson>,
    findings: &mut Vec<Finding>,
) {
    let DomainFindingTarget {
        op_u,
        op_v,
        emit_intersection,
        ambient_fields,
        locations,
    } = *target;
    report_wires.push(rep.to_json());
    if !rep.is_obstructed() {
        return;
    }
    if rep.intersection_growth_dim > 0 && !emit_intersection {
        // 対称ペア {op_u, op_v} の交差膨張 finding は重複報告せず、値写像降下失敗のみ追検証する
        if !rep.value_map_checked || rep.value_map_descends {
            return;
        }
    }
    let witness_strs: Vec<String> = rep
        .leaked_witness_vectors
        .iter()
        .map(|v| {
            let named: Vec<String> = ambient_fields
                .iter()
                .zip(v.iter())
                .map(|(f, val)| format!("{f}={val}"))
                .collect();
            format!("({})", named.join(", "))
        })
        .collect();
    let emit_growth = rep.intersection_growth_dim > 0 && emit_intersection;
    let kind = if emit_growth {
        "intersection_growth"
    } else {
        "value_descent_failure"
    };
    let pair_desc = op_v.map_or_else(|| op_u.to_owned(), |v| format!("{op_u} & {v}"));
    let title = if emit_growth {
        format!(
            "剰余演算化（{}）によりガード条件が同時成立する入力が新たに生じます（{pair_desc}、すり抜け入力例: {}）",
            rep.target_domain,
            witness_strs.join("; ")
        )
    } else {
        format!(
            "剰余演算化（{}）により操作 {op_u} の更新値が一意に定まらなくなります",
            rep.target_domain
        )
    };
    let detail = WireJson::obj([
        ("kind", WireJson::Str(kind.to_owned())),
        (
            "target_domain",
            WireJson::Str(rep.target_domain.to_string()),
        ),
        (
            "intersection_growth_dim",
            WireJson::Nat(rep.intersection_growth_dim as u64),
        ),
        ("tor1_coker_dim", WireJson::Nat(rep.tor1_coker_dim as u64)),
        (
            "leaked_witness_vectors",
            WireJson::Arr(witness_strs.into_iter().map(WireJson::Str).collect()),
        ),
        ("value_map_descends", WireJson::Bool(rep.value_map_descends)),
        ("verified", WireJson::Bool(rep.verified)),
    ]);
    findings.push(Finding {
        id: format!("f_mod_dom_{}", findings.len()),
        kind: FindingKind::Obstruction,
        severity: Severity::Blocking,
        code: FindingCode::Domain(archsig_ir::DomainFindingCode::ModularDomainExpansionLeak),
        title,
        detail,
        locations: locations.to_vec(),
    });
}

fn single_entity_param_type(op: &IrOperation) -> Option<String> {
    let mut ent = None;
    for (_, ty) in &op.params {
        if let Some(q) = entity_or_arrow_qname(ty) {
            if ent.is_some() {
                return None;
            }
            ent = Some(q.to_owned());
        } else if *ty != ResolvedType::Z {
            return None;
        }
    }
    ent
}

fn collect_entity_field_names(expr: &TypedExpr, out: &mut BTreeSet<String>) {
    match &expr.kind {
        TypedExprKind::FieldAccess { field, .. } => {
            out.insert(field.clone());
        }
        TypedExprKind::Quant { body, .. } | TypedExprKind::Unary { expr: body, .. } => {
            collect_entity_field_names(body, out);
        }
        TypedExprKind::Binary { lhs, rhs, .. } => {
            collect_entity_field_names(lhs, out);
            collect_entity_field_names(rhs, out);
        }
        _ => {}
    }
}

fn extract_guarded_op(
    ctx: &CompileCtx<'_>,
    op: &IrOperation,
    ent_qname: &str,
    ambient_fields: &[String],
) -> Result<Option<ExtractedGuardedOp>, EvalError> {
    let Some(mut body) = op.when_expr.as_ref() else {
        return Ok(None);
    };
    let mut ent_param = None;
    let mut aux_params = Vec::new();
    for (name, ty) in &op.params {
        if entity_or_arrow_qname(ty).is_some() {
            ent_param = Some(name.clone());
        } else if *ty == ResolvedType::Z {
            aux_params.push(name.clone());
        }
    }
    let Some(ent_param) = ent_param else {
        return Ok(None);
    };

    // CheckedEntity 上で ambient_fields がすべて Z 型か確認
    if let Some(ent_schema) = ctx.ir.object_model.entities.get(ent_qname) {
        for f in ambient_fields {
            if !ent_schema
                .fields
                .iter()
                .any(|cf| &cf.name == f && cf.ty == ResolvedType::Z)
            {
                return Ok(None);
            }
        }
    }

    while let TypedExprKind::Quant {
        kind: QuantKind::Exists,
        var,
        var_ty: ResolvedType::Z,
        domain: TypedQuantDomain::Type(ResolvedType::Z),
        body: inner,
    } = &body.kind
    {
        if !aux_params.contains(var) {
            aux_params.push(var.clone());
        }
        body = inner;
    }

    let mut eq_pairs = Vec::new();
    if !flatten_eq_conj(body, &mut eq_pairs) || eq_pairs.is_empty() {
        return Ok(None);
    }

    let mut env = PolyLowerEnv {
        ir: ctx.ir,
        snapshot_id: None,
        module_name: &op.module,
        domain: CoeffDomain::Z,
        var_polys: BTreeMap::new(),
        entity_params: BTreeSet::from([ent_param.clone()]),
        field_vars: BTreeMap::new(),
        post_field_vars: BTreeMap::new(),
        arg_vars: BTreeMap::new(),
    };
    let mut all_vars = Vec::with_capacity(ambient_fields.len() + aux_params.len());
    for f in ambient_fields {
        env.field_vars
            .insert((ent_param.clone(), f.clone()), PolyExpr::state(f));
        all_vars.push(f.clone());
    }
    for a in &aux_params {
        let sym = format!("__aux_{a}");
        env.var_polys
            .insert(a.clone(), PolyExpr::ArgVar(sym.clone()));
        all_vars.push(sym);
    }

    let ncols = all_vars.len();
    let mut mat_rows = Vec::new();
    for (lhs, rhs) in eq_pairs {
        let lp = match expr_to_poly(lhs, &env, 0) {
            Ok(p) => p,
            Err(e) => {
                poly_lower_err_to_eval_opt(e)?;
                return Ok(None);
            }
        };
        let rp = match expr_to_poly(rhs, &env, 0) {
            Ok(p) => p,
            Err(e) => {
                poly_lower_err_to_eval_opt(e)?;
                return Ok(None);
            }
        };
        let diff = PolyExpr::diff(lp, rp);
        let (row, rhs_lit) = match poly_to_affine_row(&diff, &all_vars, &CoeffDomain::Z) {
            Ok(pair) => pair,
            Err(e) => {
                poly_lower_err_to_eval_opt(e)?;
                return Ok(None);
            }
        };
        let ScalarLit::Z(c_rhs) = rhs_lit else {
            return Ok(None);
        };
        if !c_rhs.is_zero() {
            return Ok(None);
        }
        let zrow: Option<Vec<BigInt>> = row
            .into_iter()
            .map(|lit| match lit {
                ScalarLit::Z(v) => Some(v),
                _ => None,
            })
            .collect();
        let Some(zrow) = zrow else {
            return Ok(None);
        };
        mat_rows.push(zrow);
    }

    let limits = ctx.ir.limits.clone();
    let snf = match run_shigure_guarded(ctx.ir, ctx.control, || {
        SnfFactorizationZ::compute_with_limits(&mat_rows, ncols, &limits)
    }) {
        Ok(Ok(s)) => s,
        Ok(Err(AlgebraError::Cancelled { signal, detail })) => {
            return Err(EvalError::interrupted(signal, detail));
        }
        Ok(Err(AlgebraError::ResourceLimitExceeded {
            limit_name,
            limit,
            observed,
            detail,
        })) => {
            return Err(EvalError::resource_limit(
                ResourceLimitInfo::new(limit_name, limit, observed),
                detail,
            ));
        }
        Ok(Err(e)) => {
            return Err(EvalError::undetermined(
                UndeterminedCode::ApplicabilityConditionNotMet,
                e.to_string(),
            ));
        }
        Err(e) => return Err(e),
    };

    let d = ambient_fields.len();
    let mut kept_kernel = Vec::new();
    let mut zero_proj_kernel = Vec::new();
    let mut u_gens = Vec::new();
    for k in &snf.kernel_basis {
        let proj = k[..d].to_vec();
        if proj.iter().any(|x| !x.is_zero()) {
            u_gens.push(proj);
            kept_kernel.push(k.clone());
        } else {
            zero_proj_kernel.push(k.clone());
        }
    }

    let value_map_u = if !op.post_assigns.is_empty() && !kept_kernel.is_empty() {
        extract_post_assign_value_map(
            op,
            &ent_param,
            &env,
            &all_vars,
            &kept_kernel,
            &zero_proj_kernel,
        )?
    } else {
        None
    };

    Ok(Some(ExtractedGuardedOp {
        qname: op.qname.clone(),
        u_gens,
        value_map_u,
        ambient_fields: ambient_fields.to_vec(),
    }))
}

fn flatten_eq_conj<'a>(expr: &'a TypedExpr, out: &mut Vec<(&'a TypedExpr, &'a TypedExpr)>) -> bool {
    match &expr.kind {
        TypedExprKind::Binary {
            op: BinaryOp::And,
            lhs,
            rhs,
        } => flatten_eq_conj(lhs, out) && flatten_eq_conj(rhs, out),
        TypedExprKind::Binary {
            op: BinaryOp::Eq,
            lhs,
            rhs,
        } => {
            out.push((lhs, rhs));
            true
        }
        _ => false,
    }
}

fn poly_lower_err_to_eval_opt(err: PolyLowerError) -> archsig_eval::EvalResult<()> {
    match err {
        PolyLowerError::Cancelled { signal, detail } => Err(EvalError::interrupted(signal, detail)),
        PolyLowerError::ResourceLimitExceeded { info, detail } => {
            Err(EvalError::resource_limit(info, detail))
        }
        PolyLowerError::Unobserved(slots) => {
            Err(crate::shigure_bridge::poly_lower_err_to_eval_err(
                None,
                PolyLowerError::Unobserved(slots),
                UndeterminedCode::ApplicabilityConditionNotMet,
                "modular_domain",
            ))
        }
        PolyLowerError::UnsupportedCoeffDomain(msg) => Err(EvalError::undetermined(
            UndeterminedCode::UnsupportedCoeffRing,
            msg,
        )),
        PolyLowerError::NonPolynomial(_)
        | PolyLowerError::EqualityExpected(_)
        | PolyLowerError::Nonlinear(_) => Ok(()),
    }
}

fn extract_post_assign_value_map(
    op: &IrOperation,
    ent_param: &str,
    env: &PolyLowerEnv<'_>,
    all_vars: &[String],
    kept_kernel: &[Vec<BigInt>],
    zero_proj_kernel: &[Vec<BigInt>],
) -> archsig_eval::EvalResult<Option<Vec<Vec<BigInt>>>> {
    let mut assign_rows = Vec::new();
    for pa in &op.post_assigns {
        if pa.target != ent_param {
            return Ok(None);
        }
        let pe = match expr_to_poly(&pa.value, env, 0) {
            Ok(p) => p,
            Err(e) => {
                poly_lower_err_to_eval_opt(e)?;
                return Ok(None);
            }
        };
        let (row, rhs_lit) = match poly_to_affine_row(&pe, all_vars, &CoeffDomain::Z) {
            Ok(pair) => pair,
            Err(e) => {
                poly_lower_err_to_eval_opt(e)?;
                return Ok(None);
            }
        };
        let ScalarLit::Z(c_rhs) = rhs_lit else {
            return Ok(None);
        };
        if !c_rhs.is_zero() {
            return Ok(None);
        }
        let zrow: Option<Vec<BigInt>> = row
            .into_iter()
            .map(|l| match l {
                ScalarLit::Z(v) => Some(v),
                _ => None,
            })
            .collect();
        let Some(zrow) = zrow else {
            return Ok(None);
        };
        assign_rows.push(zrow);
    }
    // 状態射影が 0 の補助変数カーネル（未束縛補助変数）に値写像が依存する場合は Z 上で well-defined でないため除外
    for zk in zero_proj_kernel {
        for row in &assign_rows {
            let val: BigInt = row.iter().zip(zk.iter()).map(|(a, b)| a * b).sum();
            if !val.is_zero() {
                return Ok(None);
            }
        }
    }
    let mut cols = Vec::with_capacity(kept_kernel.len());
    for kvec in kept_kernel {
        let mut img = Vec::with_capacity(assign_rows.len());
        for row in &assign_rows {
            let val: BigInt = row.iter().zip(kvec.iter()).map(|(a, b)| a * b).sum();
            img.push(val);
        }
        cols.push(img);
    }
    let _ = &op.qname;
    Ok(Some(cols))
}

fn entity_locations(
    _ctx: &CompileCtx<'_>,
    snap_opt: Option<&IrSnapshot>,
    ent_qname: &str,
) -> Vec<SourceLocation> {
    let Some(snap) = snap_opt else {
        return Vec::new();
    };
    snap.subjects_by_type
        .get(ent_qname)
        .map(|ids| {
            ids.iter()
                .filter_map(|id| {
                    snap.subjects
                        .get(id)
                        .and_then(|s| provenance_to_location(&s.provenance))
                })
                .collect()
        })
        .unwrap_or_default()
}
