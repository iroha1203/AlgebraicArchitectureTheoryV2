//! Stage B-4 パス 4 `triage`: 多源統合衝突トリアージ + 別名・文脈同値性解析（`computations.md §2.4`）。

pub(crate) mod aliases;
pub(crate) mod compare;
pub(crate) mod lower;
pub(crate) mod lower_fast;
pub(crate) mod quotient_norm;

use crate::inv_support::{
    DepAnalysisMode, analyze_expose_support, analyze_invariant_support, field_matches_support_set,
};
use crate::poly_lower::{coeff_domain_from_stats, int_to_scalar, provenance_to_source_ref};
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, EvalErrorHandleArgs, UndeterminedOutcomeArgs,
    actions_for_undetermined, collect_field_observe_costs, eval_err_to_ir,
    finalize_compute_outcome, finalize_interrupted, finalize_undetermined_outcome,
    handle_eval_err_or_undet, handle_eval_error, map_shigure_verdict, run_shigure_guarded,
    run_shigure_validated, shigure_checks_to_ir, slot_keys_to_missing_slots,
    try_load_cached_compute,
};
use crate::triage::aliases::run_triage_aliases;
use crate::triage::lower::{
    TriageLowerCtx, ir_rat_to_cost_lit, is_triage_coord_ty, lower_triage_constraints_with_jobs,
    scalar_from_triage_value_with_text,
};
use archsig_eval::resolve_target_snapshot;
use archsig_ir::model::{FieldState, IrCandidate, IrRat, IrSnapshot, IrSubject};
use archsig_ir::{
    BackendKind, CandidateEntry, CoeffDomainStats, EvidenceDoc, Finding, FindingCode, FindingKind,
    HumanGate, InvariantRole, IrError, IrInvariant, IrResult, NextAction, ProofScopeKind,
    ProvenanceRef, ResponseEnvelope, Severity, SourceLocation, UndeterminedCode, UnifiedIr,
    Verdict, WireJson, provenance_to_location,
};
use archsig_ir::{WireJsonExt, resolve_named_decl};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::multisource::{
    CandidateRecordSpec, CheckedMultisourceTask, MultisourceTaskSpec, SourcePresentationSpec,
    SupportGoalFormula, SupportGoalSpec,
};
use archsig_shigure::ir::provenance::{MathClause, Provenance};
use archsig_shigure::ir::revision::RevisionCoordSpec;
use archsig_shigure::ir::term::{CoeffDomain, ScalarLit};
use archsig_shigure::solve_multisource_task;
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};

/// `archsig triage` 実行要求。
#[derive(Clone, Debug, Default)]
pub struct TriageRequest {
    pub snapshot: Option<String>,
    pub law_module: Option<String>,
    pub targets: Vec<String>,
    pub aliases: bool,
    pub correspondence: Option<String>,
    pub exposes: Vec<String>,
    pub context_closed: bool,
    pub compare_snapshots: Vec<String>,
}

impl TriageRequest {
    pub fn canonical_args(&self, snap_id: &str) -> String {
        let mut pairs = vec![
            ("snapshot", WireJson::Str(snap_id.to_owned())),
            (
                "law_module",
                self.law_module
                    .as_ref()
                    .map_or(WireJson::Null, |m| WireJson::Str(m.clone())),
            ),
            (
                "targets",
                WireJson::Arr(self.targets.iter().cloned().map(WireJson::Str).collect()),
            ),
            ("aliases", WireJson::Bool(self.aliases)),
            (
                "correspondence",
                self.correspondence
                    .as_ref()
                    .map_or(WireJson::Null, |c| WireJson::Str(c.clone())),
            ),
            (
                "exposes",
                WireJson::Arr(self.exposes.iter().cloned().map(WireJson::Str).collect()),
            ),
            ("context_closed", WireJson::Bool(self.context_closed)),
        ];
        if !self.compare_snapshots.is_empty() {
            pairs.push((
                "compare",
                WireJson::Arr(
                    self.compare_snapshots
                        .iter()
                        .cloned()
                        .map(WireJson::Str)
                        .collect(),
                ),
            ));
        }
        WireJson::obj(pairs).to_canonical_json_line()
    }
}

pub(crate) fn collect_triage_violation_locations(
    snap: &IrSnapshot,
    inv: &IrInvariant,
    subj_opt: Option<&IrSubject>,
) -> Vec<archsig_ir::SourceLocation> {
    let mut locs: Vec<_> = provenance_to_location(&snap.provenance)
        .into_iter()
        .collect();
    if let Some(subj) = subj_opt {
        if let Some(sl) = provenance_to_location(&subj.provenance)
            && !locs.contains(&sl)
        {
            locs.push(sl);
        }
    } else {
        for subj in snap.subjects.values() {
            if inv
                .support_fields
                .iter()
                .any(|(ent, _)| crate::inv_support::entity_matches_qname(&subj.type_qname, ent))
                && let Some(sl) = provenance_to_location(&subj.provenance)
                && !locs.contains(&sl)
            {
                locs.push(sl);
            }
        }
    }
    locs
}

pub(crate) fn push_triage_non_scalar_violation(
    snap: &IrSnapshot,
    inv: &IrInvariant,
    subj_opt: Option<&IrSubject>,
    non_scalar_violations: &mut Vec<Finding>,
) {
    let suffix = subj_opt.map(|s| format!(".{}", s.id)).unwrap_or_default();
    non_scalar_violations.push(Finding {
        id: format!("triage.non_scalar_violation.{}{}", inv.qname, suffix),
        kind: FindingKind::Conflict,
        severity: Severity::Blocking,
        code: FindingCode::Domain(archsig_ir::DomainFindingCode::NonScalarInvariantViolation),
        title: format!(
            "invariant `{}` violated on non-scalar snapshot state",
            inv.qname
        ),
        detail: WireJson::obj([("invariant", WireJson::Str(inv.qname.clone()))]),
        locations: collect_triage_violation_locations(snap, inv, subj_opt),
    });
}

/// `archsig triage` コンパイル＆実行エントリポイント。
pub fn compile_and_run_triage(
    ctx: &CompileCtx<'_>,
    req: &TriageRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    compile_and_run_triage_with_dep_mode(ctx, req, 1, DepAnalysisMode::Pruned)
}

/// `--jobs` 指定対応の `triage` エントリポイント。
pub fn compile_and_run_triage_with_jobs(
    ctx: &CompileCtx<'_>,
    req: &TriageRequest,
    jobs: usize,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    compile_and_run_triage_with_dep_mode(ctx, req, jobs, DepAnalysisMode::Pruned)
}

/// 依存解析モード明示指定の `triage` エントリポイント（差分検証・オラクル比較用）。
pub fn compile_and_run_triage_with_dep_mode(
    ctx: &CompileCtx<'_>,
    req: &TriageRequest,
    jobs: usize,
    dep_mode: DepAnalysisMode,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    archsig_shigure::control::run_with_context(&ctx.ir.limits, ctx.control, || {
        compile_and_run_triage_with_dep_mode_inner(ctx, req, jobs, dep_mode)
    })
}

fn compile_and_run_triage_with_dep_mode_inner(
    ctx: &CompileCtx<'_>,
    req: &TriageRequest,
    jobs: usize,
    dep_mode: DepAnalysisMode,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let eff_ctx = CompileCtx {
        no_cache: ctx.no_cache || dep_mode == DepAnalysisMode::NaiveOracle,
        ..*ctx
    };
    if !req.compare_snapshots.is_empty() {
        for t in &req.targets {
            resolve_named_decl(&eff_ctx.ir.constraint_system.invariants, t, "target")?;
        }
        let canonical_args = req.canonical_args(&req.compare_snapshots[0]);
        let cache_key = crate::shigure_bridge::make_cache_key(&eff_ctx, "triage", &canonical_args);
        if let Some(hit) = try_load_cached_compute(&eff_ctx, &cache_key)? {
            return Ok(hit);
        }
        return compare::run_triage_compare(
            &eff_ctx,
            req,
            &cache_key,
            &canonical_args,
            jobs.max(1),
        );
    }

    let snap_id =
        resolve_target_snapshot(eff_ctx.ir, req.snapshot.as_deref()).map_err(eval_err_to_ir)?;
    for t in &req.targets {
        resolve_named_decl(&eff_ctx.ir.constraint_system.invariants, t, "target")?;
    }
    if let Some(c) = &req.correspondence {
        resolve_named_decl(
            &eff_ctx.ir.correspondence_model.correspondences,
            c,
            "correspondence",
        )?;
    }
    for e in &req.exposes {
        resolve_named_decl(&eff_ctx.ir.visibility_cover.exposes, e, "expose")?;
    }

    let canonical_args = req.canonical_args(&snap_id);
    let cache_key = crate::shigure_bridge::make_cache_key(&eff_ctx, "triage", &canonical_args);
    if let Some(hit) = try_load_cached_compute(&eff_ctx, &cache_key)? {
        return Ok(hit);
    }

    if req.aliases {
        return run_triage_aliases(&eff_ctx, &snap_id, req, &cache_key, &canonical_args);
    }
    run_triage_multisource(
        &eff_ctx,
        &snap_id,
        req,
        &cache_key,
        &canonical_args,
        jobs.max(1),
        dep_mode,
    )
}

fn run_triage_multisource(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    req: &TriageRequest,
    cache_key: &archsig_ir::store::CommandCacheKey,
    canonical_args: &str,
    jobs: usize,
    dep_mode: DepAnalysisMode,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let inputs_doc = WireJson::obj([
        ("snapshot", WireJson::Str(snap_id.to_owned())),
        (
            "targets",
            WireJson::Arr(req.targets.iter().cloned().map(WireJson::Str).collect()),
        ),
    ]);
    let snap = ctx.ir.object_model.snapshots.get(snap_id).ok_or_else(|| {
        IrError::usage("unknown_snapshot", format!("snapshot `{snap_id}` missing"))
    })?;
    let cands = ctx
        .ir
        .candidate_family
        .candidates_by_snapshot
        .get(snap_id)
        .map(Vec::as_slice)
        .unwrap_or(&[]);
    let selected_invs = collect_triage_invariants(ctx.ir, req)?;
    let active_support = if dep_mode == DepAnalysisMode::NaiveOracle {
        None
    } else {
        collect_triage_active_support(ctx.ir, req, snap, &selected_invs, cands)?
    };

    let coeff_domain = match infer_snapshot_coeff_domain(snap, active_support.as_ref()) {
        Ok(d) => d,
        Err(detail) => {
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "triage",
                    canonical_args,
                    code: UndeterminedCode::UnsupportedCoeffRing,
                    limit_info: None,
                    detail,
                    backends_used: vec![BackendKind::Multisource],
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    vacuously_true_empty_fiber: false,
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                },
            );
        }
    };

    let costs = collect_field_observe_costs(ctx.ir);
    let mut coord_domains: BTreeMap<String, BTreeSet<ScalarLit>> = BTreeMap::new();
    let mut source_groups: BTreeMap<String, (ProvenanceRef, BTreeMap<String, ScalarLit>)> =
        BTreeMap::new();
    let mut source_locs: BTreeMap<String, SourceLocation> = BTreeMap::new();
    let mut trusted_assignments: BTreeMap<String, ScalarLit> = BTreeMap::new();
    let mut field_types: BTreeMap<String, ResolvedType> = BTreeMap::new();
    let mut known_scalars: BTreeMap<String, ScalarLit> = BTreeMap::new();
    let mut text_value_sets: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

    for c in cands {
        let coord = format!("{}.{}", c.subject, c.field);
        if let Some(archsig_ir::model::IrValue::Str(s)) = &c.value {
            text_value_sets.entry(coord).or_default().insert(s.clone());
        }
    }
    for (subj_id, subj) in &snap.subjects {
        for (fname, fstate) in &subj.fields {
            let coord = format!("{subj_id}.{fname}");
            if let Some(set) = text_value_sets.get_mut(&coord)
                && let FieldState::Known {
                    value: archsig_ir::model::IrValue::Str(s),
                    ty: ResolvedType::Text,
                    ..
                } = fstate
            {
                set.insert(s.clone());
            }
        }
    }
    let text_codecs: BTreeMap<String, Vec<String>> = text_value_sets
        .into_iter()
        .map(|(k, v)| (k, v.into_iter().collect()))
        .collect();

    for (subj_id, subj) in &snap.subjects {
        for (fname, fstate) in &subj.fields {
            let coord = format!("{subj_id}.{fname}");
            let ty = match fstate {
                FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty.clone(),
            };
            if !is_triage_coord_ty(ctx.ir, &ty)
                || (matches!(ty, ResolvedType::Text) && !text_codecs.contains_key(&coord))
            {
                continue;
            }
            field_types.insert(coord.clone(), ty.clone());
            coord_domains.entry(coord.clone()).or_default();
            if let FieldState::Known {
                value, provenance, ..
            } = fstate
                && let Some(lit) = scalar_from_triage_value_with_text(
                    ctx.ir,
                    &coord,
                    value,
                    &ty,
                    &coeff_domain,
                    &text_codecs,
                )
            {
                coord_domains
                    .entry(coord.clone())
                    .or_default()
                    .insert(lit.clone());
                trusted_assignments.insert(coord.clone(), lit.clone());
                known_scalars.insert(coord.clone(), lit.clone());
                let base_sid = format!(
                    "observed:{}:{}",
                    provenance.origin_mode.as_str(),
                    provenance.origin_id
                );
                let sid =
                    insert_source_assignment(&mut source_groups, &base_sid, provenance, coord, lit);
                if let Some(loc) = provenance_to_location(provenance) {
                    source_locs.insert(sid, loc);
                }
            }
        }
    }

    let mut cand_specs = Vec::new();
    let mut cand_ir_values: BTreeMap<String, (String, archsig_ir::model::IrValue)> =
        BTreeMap::new();
    let mut covered_missing_coords = BTreeSet::new();
    let default_cost_rat = IrRat::from_i64(1);

    for (idx, c) in cands.iter().enumerate() {
        let coord = format!("{}.{}", c.subject, c.field);
        let ty = field_types.get(&coord).cloned().unwrap_or(ResolvedType::Z);
        let Some(lit) = c.value.as_ref().and_then(|v| {
            scalar_from_triage_value_with_text(ctx.ir, &coord, v, &ty, &coeff_domain, &text_codecs)
        }) else {
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "triage",
                    canonical_args,
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    limit_info: None,
                    detail: format!(
                        "candidate on non-scalar or domain-incompatible slot `{coord}` requires algebraic/triage extension"
                    ),
                    backends_used: vec![BackendKind::Multisource],
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    vacuously_true_empty_fiber: false,
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                },
            );
        };
        covered_missing_coords.insert(coord.clone());
        coord_domains
            .entry(coord.clone())
            .or_default()
            .insert(lit.clone());
        let base_sid = format!(
            "candidate:{}:{}:{}",
            c.from_snapshot,
            c.provenance.origin_mode.as_str(),
            c.provenance.origin_id
        );
        let src_id = insert_source_assignment(
            &mut source_groups,
            &base_sid,
            &c.provenance,
            coord.clone(),
            lit.clone(),
        );
        if let Some(loc) = provenance_to_location(&c.provenance) {
            source_locs.insert(src_id.clone(), loc);
        }
        let subj_tq = snap
            .subjects
            .get(&c.subject)
            .map_or("", |s| s.type_qname.as_str());
        let cost_rat = costs.lookup(subj_tq, &c.field).unwrap_or(&default_cost_rat);
        let cand_id = format!("cand_{idx}_{}", c.provenance.origin_id);
        if let Some(v) = &c.value {
            cand_ir_values.insert(cand_id.clone(), (coord.clone(), v.clone()));
        }
        cand_specs.push(CandidateRecordSpec {
            id: cand_id,
            coord: coord.clone(),
            value: lit,
            cost: ir_rat_to_cost_lit(cost_rat, &coeff_domain),
            origin: provenance_to_source_ref(&c.provenance),
            verified_actual_value: known_scalars.get(&coord).cloned(),
        });
    }

    let mut enum_codecs: BTreeMap<String, Vec<String>> = BTreeMap::new();
    coord_domains.retain(|coord, dom| {
        if dom.is_empty() {
            return false;
        }
        match field_types.get(coord) {
            Some(ResolvedType::Bool) => {
                if let Ok(z) = int_to_scalar(&BigInt::from(0), &coeff_domain) {
                    dom.insert(z);
                }
                if let Ok(o) = int_to_scalar(&BigInt::from(1), &coeff_domain) {
                    dom.insert(o);
                }
            }
            Some(ResolvedType::Data(dq)) => {
                if let Some(dt) = ctx.ir.object_model.data_types.get(dq)
                    && !dt.ctors.is_empty()
                    && dt.ctors.iter().all(|c| c.args.is_empty())
                {
                    let mut names = Vec::with_capacity(dt.ctors.len());
                    for (idx, c) in dt.ctors.iter().enumerate() {
                        names.push(c.name.clone());
                        if let Ok(s) = int_to_scalar(&BigInt::from(idx), &coeff_domain) {
                            dom.insert(s);
                        }
                    }
                    enum_codecs.insert(coord.clone(), names);
                }
            }
            _ => {}
        }
        true
    });

    let candidate_coords = crate::triage::lower::build_candidate_coord_set(ctx.ir, snap_id);
    let lowered = match lower_triage_constraints_with_jobs(
        &TriageLowerCtx {
            ir: ctx.ir,
            snap_id,
            snap,
            selected_invs: &selected_invs,
            coeff_domain: &coeff_domain,
            coord_domains: &coord_domains,
            field_types: &field_types,
            text_codecs: &text_codecs,
            covered_missing_coords: &covered_missing_coords,
            candidate_coords: &candidate_coords,
            control: ctx.control,
            dep_mode,
        },
        jobs,
    ) {
        Ok(l) => l,
        Err(e) => {
            return handle_eval_error(
                ctx,
                EvalErrorHandleArgs {
                    command: "triage",
                    canonical_args,
                    cache_key: Some(cache_key),
                    snap_id: Some(snap_id),
                    backends_used: vec![BackendKind::Multisource],
                    inputs_doc,
                },
                e,
            );
        }
    };

    if let Some(stop) = lowered.stop {
        let slots = slot_keys_to_missing_slots(ctx.ir, snap_id, &stop.missing_slots);
        let actions = actions_for_undetermined(stop.code, stop.limit_info.as_ref(), &stop.detail);
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "triage",
                canonical_args,
                code: stop.code,
                limit_info: stop.limit_info,
                detail: stop.detail,
                backends_used: vec![BackendKind::Multisource],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: false,
                missing_slots: slots,
                next_actions: actions,
                inputs_doc,
            },
        );
    }

    let missing_slots = slot_keys_to_missing_slots(ctx.ir, snap_id, &lowered.missing_slots);
    let undeclared_slots: Vec<String> = lowered
        .missing_slots
        .iter()
        .map(|k| format!("{}.{}.{}", k.snapshot, k.subject, k.display_field()))
        .collect();

    if coord_domains.is_empty() {
        let has_ns_violations = !lowered.non_scalar_violations.is_empty();
        if !missing_slots.is_empty() && !has_ns_violations {
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "triage",
                    canonical_args,
                    code: UndeterminedCode::UnobservedDependency,
                    limit_info: None,
                    detail: format!("unobserved target slots: {}", undeclared_slots.join(", ")),
                    backends_used: vec![BackendKind::Multisource],
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    vacuously_true_empty_fiber: false,
                    missing_slots,
                    next_actions: Vec::new(),
                    inputs_doc,
                },
            );
        }
        let v = if has_ns_violations {
            Verdict::Refuted
        } else {
            Verdict::Established
        };
        let next_actions = if has_ns_violations {
            vec![NextAction::AskHuman {
                gate: HumanGate::ConfirmObservation,
                options: vec![
                    "fix_snapshot_values".to_owned(),
                    "discard_candidate".to_owned(),
                ],
                reason: "non-scalar required invariant violated in snapshot".to_owned(),
            }]
        } else {
            Vec::new()
        };
        let summary = if has_ns_violations {
            format!("triage ({snap_id}): non-scalar invariant violation detected")
        } else {
            format!("triage ({snap_id}): no scalar sources or candidates to triage")
        };
        return finalize_compute_outcome(
            ctx,
            Some(cache_key),
            ComputeOutcomeArgs {
                command: "triage",
                canonical_args,
                verdict: v,
                interrupt_kind: None,
                summary,
                findings: lowered.non_scalar_violations,
                candidates: Vec::new(),
                missing_slots,
                next_actions,
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                backends_used: vec![BackendKind::Multisource],
                applicability_satisfied: true,
                bounded: false,
                vacuously_true_empty_fiber: false,
                reevaluation_verified: true,
                caveat: "non-scalar invariant evaluation over empty scalar space".to_owned(),
                applicability_checks: Vec::new(),
                certificates: BTreeMap::new(),
                reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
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

    let sources: Vec<SourcePresentationSpec> = source_groups
        .into_iter()
        .map(|(source_id, (prov, assignments))| SourcePresentationSpec {
            source_id,
            origin: provenance_to_source_ref(&prov),
            assignments,
            forbidden_values: Vec::new(),
            extra_constraints: Vec::new(),
        })
        .collect();

    let support_goal =
        if missing_slots.is_empty() && !cand_specs.is_empty() && !lowered.constraints.is_empty() {
            Some(SupportGoalSpec {
                trusted_assignments,
                candidates: cand_specs,
                goal: SupportGoalFormula::AllConstraints(lowered.constraints.clone()),
                expected_truth: true,
                check_post_adoption_stability: true,
            })
        } else {
            None
        };

    let mut prov = Provenance::new(
        ctx.ir
            .object_model
            .origins
            .values()
            .map(provenance_to_source_ref)
            .collect(),
        vec![MathClause::AatCh19Thm19Dot9, MathClause::AatCh19Prop19Dot2],
    );
    if prov.origins.is_empty() {
        prov.origins
            .push(provenance_to_source_ref(&snap.provenance));
    }

    let spec = MultisourceTaskSpec {
        name: format!("triage_{snap_id}"),
        coeff_domain,
        coords,
        background_constraints: lowered.constraints,
        sources,
        support_goal,
        max_sources_subset_steps: ctx.ir.limits.max_subset_steps,
        max_results: ctx.ir.limits.max_hitting_set_results,
        provenance: prov,
        undeclared_unobserved_slots: Vec::new(),
    };

    let checked = match run_shigure_validated(ctx.ir, ctx.control, "multisource_validation", || {
        CheckedMultisourceTask::validate(spec)
    }) {
        Ok(c) => c,
        Err(archsig_eval::EvalError::Invalid(detail)) => {
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "triage",
                    canonical_args,
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    limit_info: None,
                    detail: format!("multisource task validation failed: {detail}"),
                    backends_used: vec![BackendKind::Multisource],
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    vacuously_true_empty_fiber: false,
                    missing_slots,
                    next_actions: Vec::new(),
                    inputs_doc,
                },
            );
        }
        Err(e) => {
            return handle_eval_err_or_undet(
                ctx,
                "triage",
                canonical_args,
                vec![BackendKind::Multisource],
                inputs_doc,
                e,
            );
        }
    };

    let outcome =
        match run_shigure_guarded(ctx.ir, ctx.control, || solve_multisource_task(&checked)) {
            Ok(o) => o,
            Err(archsig_eval::EvalError::Interrupted { signal, detail }) => {
                return finalize_interrupted(
                    ctx,
                    "triage",
                    canonical_args,
                    signal,
                    detail,
                    vec![BackendKind::Multisource],
                    inputs_doc,
                );
            }
            Err(e) => return Err(eval_err_to_ir(e)),
        };

    if let archsig_shigure::ir::result::Verdict::Undetermined(reason) = &outcome.verdict {
        return crate::shigure_bridge::finalize_shigure_undetermined(
            ctx,
            crate::shigure_bridge::ShigureUndetArgs {
                command: "triage",
                canonical_args,
                cache_key: Some(cache_key),
                snap_id: Some(snap_id),
                backends_used: vec![BackendKind::Multisource],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                extra_missing_slots: missing_slots,
                extra_next_actions: Vec::new(),
                inputs_doc,
            },
            reason,
        );
    }

    finalize_triage_multisource_outcome(
        ctx,
        cache_key,
        canonical_args,
        TriageMultisourceFinalArgs {
            snap_id,
            snap,
            inputs_doc,
            selected_invs,
            source_locs,
            cand_ir_values,
            enum_codecs,
            text_codecs,
            non_scalar_violations: lowered.non_scalar_violations,
            missing_slots,
            undeclared_slots,
            covered_missing_coords,
            outcome,
        },
    )
}

struct TriageMultisourceFinalArgs<'a> {
    snap_id: &'a str,
    snap: &'a archsig_ir::model::IrSnapshot,
    inputs_doc: WireJson,
    selected_invs: Vec<&'a archsig_ir::model::IrInvariant>,
    source_locs: BTreeMap<String, SourceLocation>,
    cand_ir_values: BTreeMap<String, (String, archsig_ir::model::IrValue)>,
    enum_codecs: BTreeMap<String, Vec<String>>,
    text_codecs: BTreeMap<String, Vec<String>>,
    non_scalar_violations: Vec<Finding>,
    missing_slots: Vec<archsig_ir::MissingSlot>,
    undeclared_slots: Vec<String>,
    covered_missing_coords: BTreeSet<String>,
    outcome: archsig_shigure::ir::result::SolverOutcome,
}

fn finalize_triage_multisource_outcome(
    ctx: &CompileCtx<'_>,
    cache_key: &archsig_ir::store::CommandCacheKey,
    canonical_args: &str,
    args: TriageMultisourceFinalArgs<'_>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let TriageMultisourceFinalArgs {
        snap_id,
        snap,
        inputs_doc,
        selected_invs,
        source_locs,
        cand_ir_values,
        enum_codecs,
        text_codecs,
        non_scalar_violations,
        missing_slots,
        undeclared_slots,
        covered_missing_coords,
        outcome,
    } = args;
    let has_ns_violations = !non_scalar_violations.is_empty();
    let verdict = if has_ns_violations {
        Verdict::Refuted
    } else {
        map_shigure_verdict(&outcome.verdict)
    };
    if !missing_slots.is_empty() && verdict != Verdict::Refuted {
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "triage",
                canonical_args,
                code: UndeterminedCode::UnobservedDependency,
                limit_info: None,
                detail: format!("unobserved target slots: {}", undeclared_slots.join(", ")),
                backends_used: vec![BackendKind::Multisource],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: false,
                missing_slots,
                next_actions: Vec::new(),
                inputs_doc,
            },
        );
    }
    let mut findings = non_scalar_violations;
    let mut candidates_out = Vec::new();
    let mut certificates = BTreeMap::new();
    if !enum_codecs.is_empty() {
        certificates.insert(
            "enum_codecs".to_owned(),
            WireJson::obj(enum_codecs.iter().map(|(coord, names)| {
                (
                    coord.as_str(),
                    WireJson::Arr(names.iter().cloned().map(WireJson::Str).collect()),
                )
            })),
        );
    }
    if !text_codecs.is_empty() {
        certificates.insert(
            "text_codecs".to_owned(),
            WireJson::obj(text_codecs.iter().map(|(coord, vals)| {
                (
                    coord.as_str(),
                    WireJson::Arr(vals.iter().cloned().map(WireJson::Str).collect()),
                )
            })),
        );
    }

    if let Some(detail) = &outcome.multisource() {
        certificates.insert("multisource".to_owned(), detail.to_json());
        for (i, conflict) in detail.minimal_conflict_sets.iter().enumerate() {
            if conflict.is_empty() {
                findings.push(Finding {
                    id: format!("triage.baseline_violation.{i}"),
                    kind: FindingKind::Conflict,
                    severity: Severity::Blocking,
                    code: FindingCode::Domain(archsig_ir::DomainFindingCode::MultisourceConflict),
                    title: "baseline subject violates required invariant(s) independent of candidate sources".to_owned(),
                    detail: WireJson::obj([
                        ("kind", WireJson::Str("baseline_violation".to_owned())),
                        (
                            "detail",
                            WireJson::Str(
                                "baseline subject violates required invariant(s) independent of candidate sources"
                                    .to_owned(),
                            ),
                        ),
                        ("sources", WireJson::Arr(Vec::new())),
                    ]),
                    locations: provenance_to_location(&snap.provenance)
                        .into_iter()
                        .collect(),
                });
                continue;
            }
            let locs = conflict
                .iter()
                .filter_map(|sid| source_locs.get(sid).cloned())
                .collect();
            findings.push(Finding {
                id: format!("triage.conflict.{i}"),
                kind: FindingKind::Conflict,
                severity: Severity::Blocking,
                code: FindingCode::Domain(archsig_ir::DomainFindingCode::MultisourceConflict),
                title: format!("minimal conflict among sources: {}", conflict.join(", ")),
                detail: WireJson::obj([(
                    "sources",
                    WireJson::Arr(conflict.iter().cloned().map(WireJson::Str).collect()),
                )]),
                locations: locs,
            });
        }
        for (i, item) in detail.triage_items.iter().enumerate() {
            let mut locs: Vec<SourceLocation> = Vec::new();
            for sid in &item.source_ids {
                if let Some(sl) = source_locs.get(sid).cloned().or_else(|| {
                    ctx.ir
                        .object_model
                        .origins
                        .get(sid)
                        .and_then(provenance_to_location)
                }) && !locs.contains(&sl)
                {
                    locs.push(sl);
                }
            }
            if locs.is_empty() {
                for tl in &item.locations {
                    if let Some(sl) = source_locs.get(&tl.source).cloned().or_else(|| {
                        ctx.ir
                            .object_model
                            .origins
                            .get(&tl.source)
                            .and_then(provenance_to_location)
                    }) && !locs.contains(&sl)
                    {
                        locs.push(sl);
                    }
                }
            }
            let item_code = match item.kind.as_str() {
                "conflict_set" => archsig_ir::DomainFindingCode::ConflictSet,
                "support_candidate" => archsig_ir::DomainFindingCode::SupportCandidate,
                "insufficient_candidates" => archsig_ir::DomainFindingCode::InsufficientCandidates,
                other => {
                    return Err(IrError::invalid_envelope(format!(
                        "unexpected triage item kind `{other}`"
                    )));
                }
            };
            findings.push(Finding {
                id: format!("triage.item.{i}"),
                kind: FindingKind::Conflict,
                severity: Severity::Warning,
                code: FindingCode::Domain(item_code),
                title: item.reason.clone(),
                detail: item.to_json(),
                locations: locs,
            });
        }
        if let Some(sg) = &detail.support_goal {
            // `--target` / `--law-module` で選択された不変条件の support_fields に属する候補座標だけを
            // 既知値補完の対象に限定し、未審査スロットの `llm_candidate` 既知値昇格や候補削除を防ぐ（R5 Major-1）。
            let active_target_coords: BTreeSet<String> = covered_missing_coords
                .iter()
                .filter(|coord| {
                    let Some((subj_id, fname)) = coord.split_once('.') else {
                        return false;
                    };
                    let Some(subj) = snap.subjects.get(subj_id) else {
                        return false;
                    };
                    selected_invs.iter().any(|inv| {
                        inv.support_fields.iter().any(|(ent, f)| {
                            f == fname
                                && crate::inv_support::entity_matches_qname(&subj.type_qname, ent)
                        })
                    })
                })
                .cloned()
                .collect();
            for sup in &sg.minimal_supports {
                let mut assigns = BTreeMap::new();
                for cid in &sup.support {
                    if let Some((coord, val)) = cand_ir_values.get(cid) {
                        assigns.insert(coord.clone(), archsig_ir::encode_ir_value(val));
                    }
                }
                // `sup.support` で上書きされなかった選択対象スロットに既知値がある場合は、
                // 競合候補を棄却して既知値を人間採択できるよう `assignments` に含める。
                for coord in &active_target_coords {
                    if !assigns.contains_key(coord)
                        && let Some((subj_id, fname)) = coord.split_once('.')
                        && let Some(subj) = snap.subjects.get(subj_id)
                        && let Some(FieldState::Known { value, .. }) = subj.fields.get(fname)
                    {
                        assigns.insert(coord.clone(), archsig_ir::encode_ir_value(value));
                    }
                }
                candidates_out.push(CandidateEntry {
                    index: candidates_out.len(),
                    kind: "minimal_support".to_owned(),
                    label: sup.support.join(", "),
                    cost: sup.total_cost.clone(),
                    payload: WireJson::obj([
                        ("snapshot", WireJson::Str(snap_id.to_owned())),
                        (
                            "support",
                            WireJson::Arr(sup.support.iter().cloned().map(WireJson::Str).collect()),
                        ),
                        ("assignments", WireJson::Obj(assigns.into())),
                        ("stability_verified", WireJson::Bool(sup.stability_verified)),
                    ]),
                });
            }
        }
    }

    let next_actions = if verdict == Verdict::Refuted {
        vec![NextAction::AskHuman {
            gate: HumanGate::ConfirmObservation,
            options: vec!["adopt_source".to_owned(), "discard_candidate".to_owned()],
            reason: "resolve conflicting provenance sources detected by triage".to_owned(),
        }]
    } else {
        Vec::new()
    };

    finalize_compute_outcome(
        ctx,
        Some(cache_key),
        ComputeOutcomeArgs {
            command: "triage",
            canonical_args,
            verdict,
            interrupt_kind: None,
            summary: format!(
                "triage ({snap_id}): {} (conflicts: {}, candidates: {})",
                verdict.as_str(),
                outcome
                    .multisource()
                    .as_ref()
                    .map_or(0, |d| d.minimal_conflict_sets.len()),
                candidates_out.len()
            ),
            findings,
            candidates: candidates_out,
            missing_slots,
            next_actions,
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: vec![BackendKind::Multisource],
            applicability_satisfied: true,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: outcome
                .multisource()
                .as_ref()
                .is_some_and(|d| d.minimal_conflicts_verified),
            caveat: "exact finite-support multisource consistency and hitting-set triage"
                .to_owned(),
            applicability_checks: shigure_checks_to_ir(&outcome.applicability),
            certificates,
            reevaluation_doc: WireJson::obj([(
                "checked",
                WireJson::Bool(
                    outcome
                        .multisource()
                        .as_ref()
                        .is_some_and(|d| d.minimal_conflicts_verified),
                ),
            )]),
            inputs_doc,
        },
    )
}

fn collect_triage_active_support(
    ir: &UnifiedIr,
    req: &TriageRequest,
    snap: &IrSnapshot,
    selected_invs: &[&IrInvariant],
    cands: &[IrCandidate],
) -> IrResult<Option<BTreeSet<(String, String)>>> {
    if selected_invs.is_empty() && req.exposes.is_empty() {
        return Ok(None);
    }
    let mut fields = BTreeSet::new();
    for inv in selected_invs {
        fields.extend(
            analyze_invariant_support(ir, inv)
                .support_fields
                .into_iter(),
        );
    }
    for e in &req.exposes {
        let (_, exp) = resolve_named_decl(&ir.visibility_cover.exposes, e, "expose")?;
        fields.extend(analyze_expose_support(ir, exp));
    }
    for c in cands {
        if let Some(subj) = snap.subjects.get(&c.subject) {
            fields.insert((subj.type_qname.clone(), c.field.clone()));
        }
    }
    Ok(Some(fields))
}

fn infer_snapshot_coeff_domain(
    snap: &IrSnapshot,
    active_support: Option<&BTreeSet<(String, String)>>,
) -> Result<CoeffDomain, String> {
    let mut stats = CoeffDomainStats::default();
    for subj in snap.subjects.values() {
        for (fname, fstate) in &subj.fields {
            if active_support.is_some_and(|af| !field_matches_support_set(subj, fname, af)) {
                continue;
            }
            let ty = match fstate {
                FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty,
            };
            stats.record_ty(ty);
        }
    }
    coeff_domain_from_stats(&stats, "multisource coordinates")
}

fn insert_source_assignment(
    groups: &mut BTreeMap<String, (ProvenanceRef, BTreeMap<String, ScalarLit>)>,
    base_sid: &str,
    prov: &ProvenanceRef,
    coord: String,
    lit: ScalarLit,
) -> String {
    let key = (0usize..)
        .map(|idx| {
            if idx == 0 {
                base_sid.to_owned()
            } else {
                format!("{base_sid}#{idx}")
            }
        })
        .find(|k| !groups.get(k).is_some_and(|g| g.1.contains_key(&coord)))
        .unwrap_or_else(|| base_sid.to_owned());
    let entry = groups
        .entry(key.clone())
        .or_insert_with(|| (prov.clone(), BTreeMap::new()));
    entry.1.insert(coord, lit);
    key
}

fn collect_triage_invariants<'a>(
    ir: &'a UnifiedIr,
    req: &TriageRequest,
) -> IrResult<Vec<&'a IrInvariant>> {
    if let Some(lm) = req.law_module.as_deref() {
        crate::shigure_bridge::validate_law_module_exists(ir, lm)?;
    }
    if !req.targets.is_empty() {
        let mut out = Vec::with_capacity(req.targets.len());
        for t in &req.targets {
            let (_, inv) = resolve_named_decl(&ir.constraint_system.invariants, t, "target")?;
            if let Some(lm) = req.law_module.as_deref()
                && inv.module != lm
            {
                return Err(archsig_ir::IrError::usage(
                    "target_law_module_mismatch",
                    format!(
                        "`--target {t}` belongs to law module `{}`, not `--law-module {lm}`",
                        inv.module
                    ),
                ));
            }
            out.push(inv);
        }
        return Ok(out);
    }
    Ok(ir
        .constraint_system
        .invariants
        .values()
        .filter(|inv| {
            inv.role == InvariantRole::Required
                && req.law_module.as_deref().is_none_or(|lm| inv.module == lm)
        })
        .collect())
}
