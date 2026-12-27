//! Stage B-4 `diff` 代数改訂核: 影響範囲・評価単調性・SNF 分解再利用判定（Finding 6・7 対応）。

use crate::diff::DiffRequest;
use crate::diff::revision_lower::{SnfBuildInput, build_revision_constraints_and_snf};
use crate::inv_support::{DepAnalysisMode, analyze_invariant_support, field_matches_support_set};
use crate::poly_lower::{
    coeff_domain_from_stats, int_to_scalar, provenance_to_source_ref, scalar_from_typed_ir_value,
};
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, EvalErrorHandleArgs, UndeterminedOutcomeArgs,
    actions_for_undetermined, eval_err_to_ir, finalize_compute_outcome, finalize_interrupted,
    finalize_undetermined_outcome, handle_eval_err_or_undet, handle_eval_error,
    map_shigure_verdict, run_shigure_guarded, run_shigure_validated, shigure_checks_to_ir,
    slot_keys_to_missing_slots,
};
use archsig_eval::{InvariantEvalOutcome, SlotKey};
use archsig_ir::model::{FieldState, IrSnapshot, IrValue};
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, CandidateEntry, CoeffDomainStats, EvidenceDoc, Finding, FindingCode, HumanGate,
    InvariantRole, IrInvariant, IrResult, NextAction, ProofScopeKind, ResourceLimitInfo,
    ResponseEnvelope, SnapshotOverlay, UndeterminedCode, UnifiedIr, Verdict, WireJson,
    resolve_named_decl,
};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::provenance::{MathClause, Provenance};
use archsig_shigure::ir::revision::{
    CheckedRevisionTask, RevisionCoordSpec, RevisionKind, RevisionSideSpec, RevisionTaskSpec,
};
use archsig_shigure::ir::term::{CoeffDomain, ScalarLit};
use archsig_shigure::solve_revision_task;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct DiffEvalSummary<'a> {
    pub base_id: &'a str,
    pub after_eval_snap: &'a str,
    pub target_label: &'a str,
    pub changed_slots: &'a [(String, String, Option<String>, Option<String>)],
    pub base_evals: &'a [InvariantEvalOutcome],
    pub after_evals: &'a [InvariantEvalOutcome],
    pub pre_findings: Vec<Finding>,
    pub pre_next_actions: Vec<NextAction>,
    pub after_has_refuted: bool,
    pub after_undetermined: Option<(
        UndeterminedCode,
        Option<ResourceLimitInfo>,
        BTreeSet<SlotKey>,
        String,
    )>,
}

pub(crate) struct DiffRevisionArgs<'a> {
    pub base_snap: &'a IrSnapshot,
    pub after_snap_opt: Option<&'a IrSnapshot>,
    pub after_overlay_opt: Option<&'a SnapshotOverlay>,
    pub summary_in: DiffEvalSummary<'a>,
    pub cache_key: &'a CommandCacheKey,
    pub canonical_args: &'a str,
    pub inputs_doc: WireJson,
    pub dep_mode: DepAnalysisMode,
}

pub(crate) fn run_diff_revision(
    ctx: &CompileCtx<'_>,
    req: &DiffRequest,
    args: DiffRevisionArgs<'_>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let base_snap = args.base_snap;
    let after_snap_opt = args.after_snap_opt;
    let after_overlay_opt = args.after_overlay_opt;
    let summary_in = args.summary_in;
    let cache_key = args.cache_key;
    let canonical_args = args.canonical_args;
    let inputs_doc = args.inputs_doc;
    let dep_mode = args.dep_mode;

    let mut invs = collect_diff_invariants(ctx.ir, req)?;
    if req.targets.is_empty()
        && let Some(ov) = after_overlay_opt
    {
        let changed_types: BTreeSet<String> = ov
            .override_keys()
            .filter_map(|(sid, _)| base_snap.subjects.get(sid).map(|s| s.type_qname.clone()))
            .collect();
        if !changed_types.is_empty() {
            invs.retain(|inv| {
                inv.entity_params.iter().any(|(_, ty)| {
                    ty.target_qname().is_some_and(|tq| {
                        changed_types
                            .iter()
                            .any(|ct| crate::inv_support::entity_matches_qname(ct, tq))
                    })
                }) || inv.support_fields.iter().any(|(et, _)| {
                    changed_types
                        .iter()
                        .any(|ct| crate::inv_support::entity_matches_qname(ct, et))
                })
            });
        }
    }
    let active_support = if invs.is_empty() || dep_mode == DepAnalysisMode::NaiveOracle {
        if let Some(ov) = after_overlay_opt {
            let mut fields = BTreeSet::new();
            for (sid, fld) in ov.override_keys() {
                if let Some(subj) = base_snap.subjects.get(sid) {
                    fields.insert((subj.type_qname.clone(), fld.clone()));
                }
            }
            (!fields.is_empty()).then_some(fields)
        } else {
            None
        }
    } else {
        let mut fields = BTreeSet::new();
        for inv in &invs {
            fields.extend(
                analyze_invariant_support(ctx.ir, inv)
                    .support_fields
                    .into_iter(),
            );
        }
        Some(fields)
    };

    let coeff_domain = match infer_diff_coeff_domain(
        base_snap,
        after_snap_opt,
        after_overlay_opt,
        active_support.as_ref(),
    ) {
        Ok(d) => d,
        Err(detail) => {
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "diff",
                    canonical_args,
                    code: UndeterminedCode::UnsupportedCoeffRing,
                    limit_info: None,
                    detail,
                    backends_used: vec![BackendKind::Revision],
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    vacuously_true_empty_fiber: false,
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                },
            );
        }
    };

    let mut coord_domains: BTreeMap<String, BTreeSet<ScalarLit>> = BTreeMap::new();
    let mut field_types: BTreeMap<String, ResolvedType> = BTreeMap::new();
    let mut before_assign = BTreeMap::new();
    let mut after_assign = BTreeMap::new();

    for (subj_id, subj) in &base_snap.subjects {
        for (fname, fs) in &subj.fields {
            let coord = format!("{subj_id}.{fname}");
            let ty = match fs {
                FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty.clone(),
            };
            if !is_scalar_ty(&ty) {
                continue;
            }
            field_types.insert(coord.clone(), ty.clone());
            seed_bool_domain(&mut coord_domains, &coord, &ty, &coeff_domain);
            if let FieldState::Known { value, .. } = fs
                && let Some(lit) = scalar_from_value_or_bool(value, &ty, &coeff_domain)
            {
                coord_domains
                    .entry(coord.clone())
                    .or_default()
                    .insert(lit.clone());
                before_assign.insert(coord, lit);
            }
        }
    }

    for (subj_id, subj) in &base_snap.subjects {
        for (fname, fs) in &subj.fields {
            let coord = format!("{subj_id}.{fname}");
            let ty = match fs {
                FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty,
            };
            if !is_scalar_ty(ty) {
                continue;
            }
            let after_val_opt: Option<&IrValue> = if let Some(ov) = after_overlay_opt {
                ov.lookup_field(ctx.ir, summary_in.base_id, subj_id, fname)
                    .known_value()
            } else if let Some(after_s) = after_snap_opt {
                match after_s
                    .subjects
                    .get(subj_id)
                    .and_then(|s| s.fields.get(fname))
                {
                    Some(FieldState::Known { value, .. }) => Some(value),
                    _ => None,
                }
            } else {
                None
            };
            if let Some(av) = after_val_opt
                && let Some(lit) = scalar_from_value_or_bool(av, ty, &coeff_domain)
            {
                coord_domains
                    .entry(coord.clone())
                    .or_default()
                    .insert(lit.clone());
                after_assign.insert(coord, lit);
            }
        }
    }

    if let Some(ov) = after_overlay_opt {
        for ((subj_id, fname), entry) in ov.override_iter() {
            let Some(val) = entry.as_known() else {
                continue;
            };
            let coord = format!("{subj_id}.{fname}");
            let ty = field_types
                .get(&coord)
                .cloned()
                .unwrap_or_else(|| infer_val_type(val));
            if !is_scalar_ty(&ty) {
                continue;
            }
            field_types.insert(coord.clone(), ty.clone());
            seed_bool_domain(&mut coord_domains, &coord, &ty, &coeff_domain);
            if let Some(lit) = scalar_from_value_or_bool(val, &ty, &coeff_domain) {
                coord_domains
                    .entry(coord.clone())
                    .or_default()
                    .insert(lit.clone());
                after_assign.insert(coord, lit);
            }
        }
    }

    if let Some(after_s) = after_snap_opt {
        for (subj_id, subj) in &after_s.subjects {
            for (fname, fs) in &subj.fields {
                let coord = format!("{subj_id}.{fname}");
                let ty = match fs {
                    FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty.clone(),
                };
                if !is_scalar_ty(&ty) {
                    continue;
                }
                field_types.insert(coord.clone(), ty.clone());
                seed_bool_domain(&mut coord_domains, &coord, &ty, &coeff_domain);
                if let FieldState::Known { value, .. } = fs
                    && let Some(lit) = scalar_from_value_or_bool(value, &ty, &coeff_domain)
                {
                    coord_domains
                        .entry(coord.clone())
                        .or_default()
                        .insert(lit.clone());
                    after_assign.entry(coord).or_insert(lit);
                }
            }
        }
    }

    if !summary_in.after_has_refuted
        && let Some((code, limit_info, ms, detail)) = &summary_in.after_undetermined
    {
        let slots = slot_keys_to_missing_slots(ctx.ir, summary_in.after_eval_snap, ms);
        let acts = actions_for_undetermined(*code, limit_info.as_ref(), detail);
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "diff",
                canonical_args,
                code: *code,
                limit_info: limit_info.clone(),
                detail: detail.clone(),
                backends_used: vec![BackendKind::Revision],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: false,
                missing_slots: slots,
                next_actions: acts,
                inputs_doc,
            },
        );
    }

    let is_extension = before_assign.keys().all(|k| after_assign.contains_key(k))
        && before_assign
            .iter()
            .all(|(k, v)| after_assign.get(k) == Some(v))
        && after_assign.len() > before_assign.len();
    let rev_kind = if is_extension {
        RevisionKind::Extension
    } else {
        RevisionKind::Span
    };

    coord_domains.retain(|_, dom| !dom.is_empty());
    if coord_domains.is_empty() {
        return finalize_non_scalar_diff(ctx, &summary_in, cache_key, canonical_args, inputs_doc);
    }

    let explicit_delta_coords: Vec<String> = summary_in
        .changed_slots
        .iter()
        .filter_map(|(s, f, _, _)| {
            let c = format!("{s}.{f}");
            coord_domains.contains_key(&c).then_some(c)
        })
        .collect();

    let var_names: Vec<String> = coord_domains.keys().cloned().collect();
    let snf_input = SnfBuildInput {
        ir: ctx.ir,
        base_id: summary_in.base_id,
        after_eval_snap: summary_in.after_eval_snap,
        base_snap,
        after_snap_opt,
        after_overlay_opt,
        after_has_refuted: summary_in.after_has_refuted,
        invs: &invs,
        domain: &coeff_domain,
        var_names: &var_names,
        coord_domains: &coord_domains,
        field_types: &field_types,
        force_snf_reuse: req.force_snf_reuse,
        control: ctx.control,
        dep_mode,
    };
    let built_snf = match build_revision_constraints_and_snf(&snf_input) {
        Ok(v) => v,
        Err(e) => {
            return handle_eval_error(
                ctx,
                EvalErrorHandleArgs {
                    command: "diff",
                    canonical_args,
                    cache_key: Some(cache_key),
                    snap_id: Some(summary_in.after_eval_snap),
                    backends_used: vec![BackendKind::Revision],
                    inputs_doc,
                },
                e,
            );
        }
    };

    if let Some((code, limit_info, stop_slots, detail)) = built_snf.stop {
        let slots = slot_keys_to_missing_slots(ctx.ir, summary_in.after_eval_snap, &stop_slots);
        let acts = actions_for_undetermined(code, limit_info.as_ref(), &detail);
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "diff",
                canonical_args,
                code,
                limit_info,
                detail,
                backends_used: vec![BackendKind::Revision],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: false,
                missing_slots: slots,
                next_actions: acts,
                inputs_doc,
            },
        );
    }

    let coords: Vec<RevisionCoordSpec> = coord_domains
        .into_iter()
        .map(|(id, vals)| RevisionCoordSpec {
            id,
            domain_values: vals.into_iter().collect(),
        })
        .collect();

    let mut prov = Provenance::new(
        ctx.ir
            .object_model
            .origins
            .values()
            .map(provenance_to_source_ref)
            .collect(),
        vec![MathClause::AatCh19Thm19Dot7, MathClause::AatCh19Prop19Dot2],
    );
    if prov.origins.is_empty() {
        prov.origins
            .push(provenance_to_source_ref(&base_snap.provenance));
    }

    let task = RevisionTaskSpec {
        name: format!("diff_{}_{}", summary_in.base_id, summary_in.target_label),
        kind: rev_kind,
        coeff_domain,
        coords,
        shared_constraints: built_snf.shared_constraints,
        before: RevisionSideSpec {
            assignments: before_assign,
            extra_constraints: built_snf.before_extra_constraints,
        },
        after: RevisionSideSpec {
            assignments: after_assign,
            extra_constraints: built_snf.after_extra_constraints,
        },
        explicit_delta_coords,
        probes: Vec::new(),
        snf_spec: built_snf.snf_spec,
        max_completions: ctx.ir.limits.max_revision_completions,
        provenance: prov,
        undeclared_unobserved_slots: Vec::new(),
    };

    let checked = match run_shigure_validated(ctx.ir, ctx.control, "revision_validation", || {
        CheckedRevisionTask::validate(task)
    }) {
        Ok(c) => c,
        Err(archsig_eval::EvalError::Invalid(detail)) => {
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "diff",
                    canonical_args,
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    limit_info: None,
                    detail: format!("revision task validation failed: {detail}"),
                    backends_used: vec![BackendKind::Revision],
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    vacuously_true_empty_fiber: false,
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                },
            );
        }
        Err(e) => {
            return handle_eval_err_or_undet(
                ctx,
                "diff",
                canonical_args,
                vec![BackendKind::Revision],
                inputs_doc,
                e,
            );
        }
    };

    let rev_out = match run_shigure_guarded(ctx.ir, ctx.control, || solve_revision_task(&checked)) {
        Ok(o) => o,
        Err(archsig_eval::EvalError::Interrupted { signal, detail }) => {
            return finalize_interrupted(
                ctx,
                "diff",
                canonical_args,
                signal,
                detail,
                vec![BackendKind::Revision],
                inputs_doc,
            );
        }
        Err(e) => return Err(eval_err_to_ir(e)),
    };

    if let archsig_shigure::ir::result::Verdict::Undetermined(reason) = &rev_out.verdict {
        return crate::shigure_bridge::finalize_shigure_undetermined(
            ctx,
            crate::shigure_bridge::ShigureUndetArgs {
                command: "diff",
                canonical_args,
                cache_key: Some(cache_key),
                snap_id: Some(summary_in.after_eval_snap),
                backends_used: vec![BackendKind::Revision],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                extra_missing_slots: Vec::new(),
                extra_next_actions: Vec::new(),
                inputs_doc,
            },
            reason,
        );
    }

    let mut findings = summary_in.pre_findings;
    let mut next_actions = summary_in.pre_next_actions;
    let mut candidates = Vec::new();
    let mut certificates = BTreeMap::new();
    let mut reeval_ok = true;

    if let Some(rd) = &rev_out.revision() {
        certificates.insert("revision".to_owned(), rd.to_json());
        if let Some(snf) = &rd.snf_reuse {
            reeval_ok = snf.reeval.matched;
            candidates.push(CandidateEntry {
                index: 0,
                kind: "snf_reuse_summary".to_owned(),
                label: format!("rank {}, reused_snf={}", snf.rank, snf.reused_snf),
                cost: None,
                payload: rd.to_json(),
            });
        }
        if !rd.invalidation_cone.is_empty() {
            candidates.push(CandidateEntry {
                index: candidates.len(),
                kind: "revision_invalidation_cone".to_owned(),
                label: format!("impacted coords ({})", rd.invalidation_cone.len()),
                cost: None,
                payload: WireJson::Arr(
                    rd.invalidation_cone
                        .iter()
                        .cloned()
                        .map(WireJson::Str)
                        .collect(),
                ),
            });
        }
    }

    let has_regression = findings.iter().any(|f| {
        f.kind == archsig_ir::FindingKind::Regression
            || f.kind == archsig_ir::FindingKind::Violation
    });
    let verdict = if summary_in.after_has_refuted || has_regression {
        Verdict::Refuted
    } else {
        map_shigure_verdict(&rev_out.verdict)
    };
    if verdict == Verdict::Refuted
        && !findings
            .iter()
            .any(|f| f.severity == archsig_ir::Severity::Blocking)
    {
        let rev_detail = archsig_ir::finding_detail::composite_certificate_detail(
            "revision backend refuted snapshot transition",
            certificates.get("revision").cloned(),
        );
        findings.push(archsig_ir::Finding {
            id: "diff.revision.refuted".to_owned(),
            kind: archsig_ir::FindingKind::Regression,
            severity: archsig_ir::Severity::Blocking,
            code: FindingCode::Domain(archsig_ir::DomainFindingCode::RevisionRefuted),
            title: "revision backend refuted snapshot transition".to_owned(),
            detail: rev_detail,
            locations: Vec::new(),
        });
    }
    if verdict == Verdict::Refuted && next_actions.is_empty() {
        next_actions.push(NextAction::AskHuman {
            gate: HumanGate::ReviewConstraintsOrScope,
            options: vec!["fix_regression".to_owned(), "re_solve".to_owned()],
            reason: "snapshot revision introduced constraint failure or regression".to_owned(),
        });
    }

    finalize_compute_outcome(
        ctx,
        Some(cache_key),
        ComputeOutcomeArgs {
            command: "diff",
            canonical_args,
            verdict,
            interrupt_kind: None,
            summary: format!(
                "diff {} -> {}: {} (changed slots: {}, findings: {})",
                summary_in.base_id,
                summary_in.target_label,
                verdict.as_str(),
                summary_in.changed_slots.len(),
                findings.len()
            ),
            findings,
            candidates,
            missing_slots: Vec::new(),
            next_actions,
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: vec![BackendKind::Revision],
            applicability_satisfied: true,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: reeval_ok,
            caveat: "snapshot diff, invariant regression check, and SNF revision analysis"
                .to_owned(),
            applicability_checks: shigure_checks_to_ir(&rev_out.applicability),
            certificates,
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(reeval_ok))]),
            inputs_doc,
        },
    )
}

fn finalize_non_scalar_diff(
    ctx: &CompileCtx<'_>,
    summary_in: &DiffEvalSummary<'_>,
    cache_key: &CommandCacheKey,
    canonical_args: &str,
    inputs_doc: WireJson,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let has_regression = summary_in.pre_findings.iter().any(|f| {
        f.kind == archsig_ir::FindingKind::Regression
            || f.kind == archsig_ir::FindingKind::Violation
    });
    let verdict = if summary_in.after_has_refuted || has_regression {
        Verdict::Refuted
    } else {
        Verdict::Established
    };
    let mut certificates = BTreeMap::new();
    certificates.insert(
        "diff_summary".to_owned(),
        WireJson::obj([
            (
                "changed_slots",
                WireJson::Nat(summary_in.changed_slots.len() as u64),
            ),
            (
                "base_invariants",
                WireJson::Nat(summary_in.base_evals.len() as u64),
            ),
            (
                "after_invariants",
                WireJson::Nat(summary_in.after_evals.len() as u64),
            ),
        ]),
    );
    finalize_compute_outcome(
        ctx,
        Some(cache_key),
        ComputeOutcomeArgs {
            command: "diff",
            canonical_args,
            verdict,
            interrupt_kind: None,
            summary: format!(
                "diff {} -> {}: {} (changed slots: {})",
                summary_in.base_id,
                summary_in.target_label,
                verdict.as_str(),
                summary_in.changed_slots.len()
            ),
            findings: summary_in.pre_findings.clone(),
            candidates: Vec::new(),
            missing_slots: Vec::new(),
            next_actions: summary_in.pre_next_actions.clone(),
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: vec![BackendKind::Revision],
            applicability_satisfied: true,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: true,
            caveat: "non-scalar snapshot diff evaluated directly without SNF matrix".to_owned(),
            applicability_checks: Vec::new(),
            certificates,
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
            inputs_doc,
        },
    )
}

fn infer_val_type(v: &IrValue) -> ResolvedType {
    match v {
        IrValue::Int(_) => ResolvedType::Z,
        IrValue::Rat(_) => ResolvedType::Q,
        IrValue::Fp { modulus, .. } => ResolvedType::Fp(modulus.clone()),
        IrValue::Bool(_) => ResolvedType::Bool,
        _ => ResolvedType::Unit,
    }
}

fn is_scalar_ty(ty: &ResolvedType) -> bool {
    matches!(
        ty,
        ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_) | ResolvedType::Bool
    )
}

fn seed_bool_domain(
    coord_domains: &mut BTreeMap<String, BTreeSet<ScalarLit>>,
    coord: &str,
    ty: &ResolvedType,
    domain: &CoeffDomain,
) {
    let dom = coord_domains.entry(coord.to_owned()).or_default();
    if matches!(ty, ResolvedType::Bool) {
        for b in [false, true] {
            if let Some(lit) = scalar_from_value_or_bool(&IrValue::Bool(b), ty, domain) {
                dom.insert(lit);
            }
        }
    }
}

fn scalar_from_value_or_bool(
    val: &IrValue,
    ty: &ResolvedType,
    domain: &CoeffDomain,
) -> Option<ScalarLit> {
    if matches!(ty, ResolvedType::Bool)
        && let IrValue::Bool(b) = val
    {
        return int_to_scalar(&i64::from(*b).into(), domain).ok();
    }
    scalar_from_typed_ir_value(val, ty, domain)
}

fn infer_diff_coeff_domain(
    base: &IrSnapshot,
    after_opt: Option<&IrSnapshot>,
    overlay_opt: Option<&SnapshotOverlay>,
    active_support: Option<&BTreeSet<(String, String)>>,
) -> Result<CoeffDomain, String> {
    let mut stats = CoeffDomainStats::default();
    for s in std::iter::once(base).chain(after_opt) {
        for subj in s.subjects.values() {
            for (fname, fs) in &subj.fields {
                if active_support.is_some_and(|af| !field_matches_support_set(subj, fname, af)) {
                    continue;
                }
                let ty = match fs {
                    FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty,
                };
                stats.record_ty(ty);
            }
        }
    }
    if let Some(ov) = overlay_opt {
        for ((subj_id, fname), entry) in ov.override_iter() {
            if let Some(af) = active_support
                && let Some(subj) = base
                    .subjects
                    .get(subj_id)
                    .or_else(|| after_opt.and_then(|s| s.subjects.get(subj_id)))
                && !field_matches_support_set(subj, fname, af)
            {
                continue;
            }
            if let Some(val) = entry.as_known() {
                match val {
                    IrValue::Rat(_) => stats.has_q = true,
                    IrValue::Int(_) => stats.has_typed_z = true,
                    IrValue::Fp { modulus, .. } => {
                        stats.fp_moduli.insert(modulus.clone());
                    }
                    _ => {}
                }
            }
        }
    }
    coeff_domain_from_stats(&stats, "diff snapshots")
}

fn collect_diff_invariants<'a>(
    ir: &'a UnifiedIr,
    req: &DiffRequest,
) -> IrResult<Vec<&'a IrInvariant>> {
    if !req.targets.is_empty() {
        let mut out = Vec::with_capacity(req.targets.len());
        for t in &req.targets {
            let (_, inv) = resolve_named_decl(&ir.constraint_system.invariants, t, "target")?;
            out.push(inv);
        }
        return Ok(out);
    }
    Ok(ir
        .constraint_system
        .invariants
        .values()
        .filter(|inv| inv.role == InvariantRole::Required && inv.scalar_params.is_empty())
        .collect())
}
