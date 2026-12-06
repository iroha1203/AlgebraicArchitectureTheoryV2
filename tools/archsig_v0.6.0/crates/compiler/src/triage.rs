//! Stage B-4 パス 4 `triage`: 多源統合衝突トリアージ + 別名・文脈同値性解析（`computations.md §2.4`）。

use crate::poly_lower::{
    PolyLowerEnv, formula_to_poly_equations, poly_to_affine_row, provenance_to_source_ref,
    scalar_from_typed_ir_value,
};
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, UndeterminedOutcomeArgs, eval_err_to_ir,
    finalize_compute_outcome, finalize_interrupted, finalize_undetermined_outcome,
    map_shigure_verdict, map_silence_reason, run_shigure_guarded, shigure_checks_to_ir,
    shigure_json_to_wire, slot_keys_to_missing_slots,
};
use crate::triage_aliases::run_triage_aliases;
use archsig_eval::overlay::SnapshotOverlay;
use archsig_eval::{
    InvariantStatus, SlotKey, VerifyEvalOptions, evaluate_invariants, resolve_target_snapshot,
};
use archsig_ir::model::{FieldState, IrRat, IrSnapshot, IrValue};
use archsig_ir::store::{load_cached_response, load_evidence};
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, Finding, FindingKind, HumanGate, IrError,
    IrInvariant, IrResult, NextAction, ProofScopeKind, ProvenanceRef, ResponseEnvelope, Severity,
    SourceLocation, UndeterminedCode, UnifiedIr, Verdict, WireJson, provenance_to_location,
};
use archsig_lang::ast::law::InvariantRole;
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::multisource::{
    CandidateRecordSpec, CheckedMultisourceTask, MultisourceTaskSpec, SourcePresentationSpec,
    SupportGoalFormula, SupportGoalSpec,
};
use archsig_shigure::ir::provenance::{MathClause, Provenance};
use archsig_shigure::ir::revision::{RevisionConstraintSpec, RevisionCoordSpec, RevisionPredicate};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use archsig_shigure::solve_multisource_task;
use num_bigint::{BigInt, BigUint};
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet};

/// `archsig triage` 実行要求。
#[derive(Clone, Debug, Default)]
pub struct TriageRequest {
    pub snapshot: Option<String>,
    pub targets: Vec<String>,
    pub aliases: bool,
    pub correspondence: Option<String>,
    pub exposes: Vec<String>,
    pub context_closed: bool,
}

impl TriageRequest {
    pub fn canonical_args(&self, snap_id: &str) -> String {
        WireJson::obj([
            ("snapshot", WireJson::Str(snap_id.to_owned())),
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
        ])
        .to_canonical_json_line()
    }
}

/// 名前または `.name` 接尾辞から一意の宣言を引く。
pub(crate) fn resolve_named_decl<'a, T>(
    map: &'a BTreeMap<String, T>,
    key: &str,
    kind: &str,
) -> IrResult<(&'a String, &'a T)> {
    if let Some((k, v)) = map.get_key_value(key) {
        return Ok((k, v));
    }
    let matches: Vec<(&String, &T)> = map
        .iter()
        .filter(|(q, _)| q.ends_with(&format!(".{key}")))
        .collect();
    match matches.as_slice() {
        [(k, v)] => Ok((*k, *v)),
        [] => Err(IrError::usage(
            format!("unknown_{kind}"),
            format!("unknown {kind} `{key}`"),
        )),
        _ => Err(IrError::usage(
            format!("ambiguous_{kind}"),
            format!("ambiguous {kind} `{key}`"),
        )),
    }
}

/// `archsig triage` コンパイル＆実行エントリポイント。
pub fn compile_and_run_triage(
    ctx: &CompileCtx<'_>,
    req: &TriageRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let snap_id =
        resolve_target_snapshot(ctx.ir, req.snapshot.as_deref()).map_err(eval_err_to_ir)?;
    for t in &req.targets {
        resolve_named_decl(&ctx.ir.constraint_system.invariants, t, "target")?;
    }
    if let Some(c) = &req.correspondence {
        resolve_named_decl(
            &ctx.ir.correspondence_model.correspondences,
            c,
            "correspondence",
        )?;
    }
    for e in &req.exposes {
        resolve_named_decl(&ctx.ir.visibility_cover.exposes, e, "expose")?;
    }

    let canonical_args = req.canonical_args(&snap_id);
    let cache_key = crate::shigure_bridge::make_cache_key(ctx, "triage", &canonical_args);
    if !ctx.no_cache
        && let Some(sd) = ctx.state_dir
        && let Some(env) = load_cached_response(sd, &cache_key)?
        && let Some(h) = &env.handle
    {
        let ev = load_evidence(sd, h)?;
        return Ok((env, ev));
    }

    if req.aliases {
        return run_triage_aliases(ctx, &snap_id, req, &cache_key, &canonical_args);
    }
    run_triage_multisource(ctx, &snap_id, req, &cache_key, &canonical_args)
}

fn run_triage_multisource(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    req: &TriageRequest,
    cache_key: &archsig_ir::store::CommandCacheKey,
    canonical_args: &str,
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

    let coeff_domain = match infer_snapshot_coeff_domain(ctx.ir, snap) {
        Ok(d) => d,
        Err(detail) => {
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "triage",
                    canonical_args,
                    code: UndeterminedCode::UnsupportedCoeffRing,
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

    let cands = ctx
        .ir
        .candidate_family
        .candidates_by_snapshot
        .get(snap_id)
        .map(Vec::as_slice)
        .unwrap_or(&[]);

    let mut coord_domains: BTreeMap<String, BTreeSet<ScalarLit>> = BTreeMap::new();
    let mut source_groups: BTreeMap<String, (ProvenanceRef, BTreeMap<String, ScalarLit>)> =
        BTreeMap::new();
    let mut trusted_assignments: BTreeMap<String, ScalarLit> = BTreeMap::new();
    let mut field_types: BTreeMap<String, ResolvedType> = BTreeMap::new();
    let mut known_scalars: BTreeMap<String, ScalarLit> = BTreeMap::new();

    for (subj_id, subj) in &snap.subjects {
        for (fname, fstate) in &subj.fields {
            let coord = format!("{subj_id}.{fname}");
            let ty = match fstate {
                FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty.clone(),
            };
            if !is_scalar_coord_ty(&ty) {
                continue;
            }
            field_types.insert(coord.clone(), ty.clone());
            coord_domains.entry(coord.clone()).or_default();
            if let FieldState::Known {
                value, provenance, ..
            } = fstate
                && let Some(lit) = scalar_from_value_or_bool(value, &ty, &coeff_domain)
            {
                coord_domains
                    .entry(coord.clone())
                    .or_default()
                    .insert(lit.clone());
                trusted_assignments.insert(coord.clone(), lit.clone());
                known_scalars.insert(coord.clone(), lit.clone());
                let sid = format!(
                    "observed:{}:{}",
                    provenance.origin_mode.as_str(),
                    provenance.origin_id
                );
                insert_source_assignment(&mut source_groups, &sid, provenance, coord, lit);
            }
        }
    }

    let mut cand_specs = Vec::new();
    let mut cand_locs: BTreeMap<String, SourceLocation> = BTreeMap::new();
    let mut covered_missing_coords = BTreeSet::new();
    for (idx, c) in cands.iter().enumerate() {
        let coord = format!("{}.{}", c.subject, c.field);
        let ty = field_types.get(&coord).cloned().unwrap_or(ResolvedType::Z);
        let Some(lit) = scalar_from_value_or_bool(&c.value, &ty, &coeff_domain) else {
            continue;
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
            cand_locs.insert(src_id.clone(), loc);
        }
        cand_specs.push(CandidateRecordSpec {
            id: format!("cand_{idx}_{}", c.provenance.origin_id),
            coord: coord.clone(),
            value: lit,
            cost: None,
            origin: provenance_to_source_ref(&c.provenance),
            verified_actual_value: known_scalars.get(&coord).cloned(),
        });
    }

    if coord_domains.is_empty() {
        return finalize_compute_outcome(
            ctx,
            Some(cache_key),
            ComputeOutcomeArgs {
                command: "triage",
                canonical_args,
                verdict: Verdict::Established,
                interrupt_kind: None,
                summary: format!("triage ({snap_id}): no scalar sources or candidates to triage"),
                findings: Vec::new(),
                candidates: Vec::new(),
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                backends_used: vec![BackendKind::Multisource],
                applicability_satisfied: true,
                bounded: false,
                vacuously_true_empty_fiber: false,
                reevaluation_verified: true,
                caveat: "empty multisource coordinate space".to_owned(),
                applicability_checks: Vec::new(),
                certificates: BTreeMap::new(),
                reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
                inputs_doc,
            },
        );
    }

    for (coord, dom) in &mut coord_domains {
        let ty = field_types.get(coord);
        if matches!(ty, Some(ResolvedType::Bool)) {
            if let Ok(z) = crate::poly_lower::int_to_scalar(&0.into(), &coeff_domain) {
                dom.insert(z);
            }
            if let Ok(o) = crate::poly_lower::int_to_scalar(&1.into(), &coeff_domain) {
                dom.insert(o);
            }
        }
        if dom.is_empty() {
            if let Ok(z) = crate::poly_lower::int_to_scalar(&0.into(), &coeff_domain) {
                dom.insert(z);
            }
            if let Ok(o) = crate::poly_lower::int_to_scalar(&1.into(), &coeff_domain) {
                dom.insert(o);
            }
        }
    }

    let selected_invs = collect_triage_invariants(ctx.ir, req)?;
    let lowered = match lower_triage_constraints(&TriageLowerCtx {
        ir: ctx.ir,
        snap_id,
        snap,
        selected_invs: &selected_invs,
        coeff_domain: &coeff_domain,
        coord_domains: &coord_domains,
        field_types: &field_types,
        covered_missing_coords: &covered_missing_coords,
        control: ctx.control,
    }) {
        Ok(l) => l,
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
    let mut target_cons = lowered.constraints;
    let missing_slots_keys = lowered.missing_slots;
    let limit_err = lowered.limit_err;

    if let Some((code, detail)) = limit_err {
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "triage",
                canonical_args,
                code,
                detail: detail.clone(),
                backends_used: vec![BackendKind::Multisource],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: false,
                missing_slots: Vec::new(),
                next_actions: crate::shigure_bridge::build_limit_actions_from_code(
                    ctx.ir, code, &detail,
                ),
                inputs_doc,
            },
        );
    }

    let missing_slots = slot_keys_to_missing_slots(ctx.ir, snap_id, &missing_slots_keys);
    let undeclared_slots: Vec<String> = missing_slots_keys
        .iter()
        .map(|k| format!("{}.{}.{}", k.0, k.1, k.2))
        .collect();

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
        if !req.targets.is_empty() && !cand_specs.is_empty() && !target_cons.is_empty() {
            let goal_cons = target_cons.clone();
            target_cons.clear();
            Some(SupportGoalSpec {
                trusted_assignments,
                candidates: cand_specs,
                goal: SupportGoalFormula::AllConstraints(goal_cons),
                expected_truth: true,
                check_post_adoption_stability: false,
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
        background_constraints: target_cons,
        sources,
        support_goal,
        max_sources_subset_steps: ctx.ir.limits.max_subset_steps,
        max_results: ctx.ir.limits.max_enum_points,
        provenance: prov,
        undeclared_unobserved_slots: undeclared_slots,
    };

    let checked = match CheckedMultisourceTask::validate(spec) {
        Ok(c) => c,
        Err(e) => {
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "triage",
                    canonical_args,
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail: format!("multisource task validation failed: {e:?}"),
                    backends_used: vec![BackendKind::Multisource],
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    vacuously_true_empty_fiber: false,
                    missing_slots,
                    next_actions: Vec::new(),
                    inputs_doc,
                },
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
        let (code, detail, acts) = map_silence_reason(reason);
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "triage",
                canonical_args,
                code,
                detail,
                backends_used: vec![BackendKind::Multisource],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: false,
                missing_slots,
                next_actions: acts,
                inputs_doc,
            },
        );
    }

    let verdict = map_shigure_verdict(&outcome.verdict);
    let mut findings = Vec::new();
    let mut candidates_out = Vec::new();
    let mut certificates = BTreeMap::new();

    if let Some(detail) = &outcome.multisource {
        certificates.insert(
            "multisource".to_owned(),
            shigure_json_to_wire(&detail.to_json()),
        );
        for (i, conflict) in detail.minimal_conflict_sets.iter().enumerate() {
            let locs = conflict
                .iter()
                .filter_map(|sid| cand_locs.get(sid).cloned())
                .collect();
            findings.push(Finding {
                id: format!("triage.conflict.{i}"),
                kind: FindingKind::Conflict,
                severity: Severity::Blocking,
                code: "multisource_conflict".to_owned(),
                title: format!("minimal conflict among sources: {}", conflict.join(", ")),
                detail: WireJson::obj([(
                    "sources",
                    WireJson::Arr(conflict.iter().cloned().map(WireJson::Str).collect()),
                )]),
                locations: locs,
            });
        }
        for (i, item) in detail.triage_items.iter().enumerate() {
            findings.push(Finding {
                id: format!("triage.item.{i}"),
                kind: FindingKind::Conflict,
                severity: Severity::Warning,
                code: item.kind.clone(),
                title: item.reason.clone(),
                detail: shigure_json_to_wire(&item.to_json()),
                locations: Vec::new(),
            });
        }
        if let Some(sg) = &detail.support_goal {
            for sup in &sg.minimal_supports {
                candidates_out.push(CandidateEntry {
                    index: candidates_out.len(),
                    kind: "minimal_support".to_owned(),
                    label: sup.support.join(", "),
                    cost: sup.total_cost.clone(),
                    payload: WireJson::obj([
                        (
                            "support",
                            WireJson::Arr(sup.support.iter().cloned().map(WireJson::Str).collect()),
                        ),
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
                    .multisource
                    .as_ref()
                    .map_or(0, |d| d.minimal_conflict_sets.len()),
                candidates_out.len()
            ),
            findings,
            candidates: candidates_out,
            missing_slots: Vec::new(),
            next_actions,
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: vec![BackendKind::Multisource],
            applicability_satisfied: true,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: outcome
                .multisource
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
                        .multisource
                        .as_ref()
                        .is_some_and(|d| d.minimal_conflicts_verified),
                ),
            )]),
            inputs_doc,
        },
    )
}

fn is_scalar_coord_ty(ty: &ResolvedType) -> bool {
    matches!(
        ty,
        ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_) | ResolvedType::Bool
    )
}

fn scalar_from_value_or_bool(
    val: &IrValue,
    ty: &ResolvedType,
    domain: &CoeffDomain,
) -> Option<ScalarLit> {
    if matches!(ty, ResolvedType::Bool)
        && let IrValue::Bool(b) = val
    {
        return crate::poly_lower::int_to_scalar(&i64::from(*b).into(), domain).ok();
    }
    scalar_from_typed_ir_value(val, ty, domain)
}

fn infer_snapshot_coeff_domain(ir: &UnifiedIr, snap: &IrSnapshot) -> Result<CoeffDomain, String> {
    let mut has_q = false;
    let mut has_z = false;
    let mut fps: BTreeSet<BigUint> = BTreeSet::new();
    for subj in snap.subjects.values() {
        for fstate in subj.fields.values() {
            let ty = match fstate {
                FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty,
            };
            match ty {
                ResolvedType::Q => has_q = true,
                ResolvedType::Z => has_z = true,
                ResolvedType::Fp(p) => {
                    fps.insert(p.clone());
                }
                _ => {}
            }
        }
    }
    if fps.len() > 1 || (!fps.is_empty() && (has_q || has_z)) {
        return Err("mixed finite-field and integer/rational scalar types".to_owned());
    }
    if has_q && has_z {
        return Err("mixed Z and Q scalar types across multisource coordinates".to_owned());
    }
    if let Some(p) = fps.into_iter().next() {
        return Ok(CoeffDomain::Fp(p));
    }
    if has_q {
        return Ok(CoeffDomain::Q);
    }
    let _ = ir;
    Ok(CoeffDomain::Z)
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

struct TriageLowerCtx<'a> {
    ir: &'a UnifiedIr,
    snap_id: &'a str,
    snap: &'a IrSnapshot,
    selected_invs: &'a [&'a IrInvariant],
    coeff_domain: &'a CoeffDomain,
    coord_domains: &'a BTreeMap<String, BTreeSet<ScalarLit>>,
    field_types: &'a BTreeMap<String, ResolvedType>,
    covered_missing_coords: &'a BTreeSet<String>,
    control: &'a archsig_common::control::Control,
}

struct LoweredTriageConstraints {
    constraints: Vec<RevisionConstraintSpec>,
    missing_slots: BTreeSet<SlotKey>,
    limit_err: Option<(UndeterminedCode, String)>,
}

fn lower_triage_constraints(
    lc: &TriageLowerCtx<'_>,
) -> archsig_eval::EvalResult<LoweredTriageConstraints> {
    let mut constraints = Vec::new();
    let mut missing_slots = BTreeSet::new();

    for inv in lc.selected_invs {
        if !inv.scalar_params.is_empty() {
            continue;
        }
        let mut related_coords = Vec::new();
        for (subj_id, subj) in &lc.snap.subjects {
            for fname in subj.fields.keys() {
                let coord = format!("{subj_id}.{fname}");
                if !lc.coord_domains.contains_key(&coord) {
                    continue;
                }
                let matches_support = inv.support_fields.iter().any(|(ent, fld)| {
                    fld == fname
                        && (ent == &subj.type_qname
                            || subj.type_qname.ends_with(&format!(".{ent}")))
                });
                if matches_support {
                    related_coords.push((coord.clone(), subj_id.clone(), fname.clone()));
                    if let Some(FieldState::Missing { .. }) = subj.fields.get(fname)
                        && !lc.covered_missing_coords.contains(&coord)
                    {
                        missing_slots.insert((
                            lc.snap_id.to_owned(),
                            subj_id.clone(),
                            fname.clone(),
                        ));
                    }
                }
            }
        }
        if related_coords.is_empty() {
            continue;
        }

        if let Some(lin_con) = try_lower_homogeneous_linear(lc, inv) {
            constraints.extend(lin_con);
            continue;
        }

        let support_names: Vec<String> = related_coords.iter().map(|(c, _, _)| c.clone()).collect();
        let mut prod = 1usize;
        for name in &support_names {
            let sz = lc.coord_domains.get(name).map_or(0, BTreeSet::len);
            prod = prod.saturating_mul(sz.max(1));
            if prod > lc.ir.limits.max_enum_points {
                return Ok(LoweredTriageConstraints {
                    constraints,
                    missing_slots,
                    limit_err: Some((
                        UndeterminedCode::ResourceLimitExceeded,
                        format!(
                            "triage finite constraint enumeration exceeds max_enum_points ({})",
                            lc.ir.limits.max_enum_points
                        ),
                    )),
                });
            }
        }
        let mut tuples: Vec<Vec<ScalarLit>> = vec![Vec::new()];
        for name in &support_names {
            let vals: Vec<ScalarLit> = lc
                .coord_domains
                .get(name)
                .map(|s| s.iter().cloned().collect())
                .unwrap_or_default();
            let mut next = Vec::with_capacity(tuples.len().saturating_mul(vals.len().max(1)));
            for base in &tuples {
                for v in &vals {
                    let mut row = base.clone();
                    row.push(v.clone());
                    next.push(row);
                }
            }
            tuples = next;
        }

        let mut valid_tuples = Vec::new();
        for tup in tuples {
            let mut overrides = BTreeMap::new();
            for ((_, subj_id, fname), lit) in related_coords.iter().zip(&tup) {
                let coord = format!("{subj_id}.{fname}");
                let ty = lc
                    .field_types
                    .get(&coord)
                    .cloned()
                    .unwrap_or(ResolvedType::Z);
                overrides.insert(
                    (subj_id.clone(), fname.clone()),
                    scalar_to_ir_value(lit, &ty),
                );
            }
            let overlay = SnapshotOverlay {
                snapshot_id: Some(lc.snap_id.to_owned()),
                overrides,
                ..Default::default()
            };
            let opts = VerifyEvalOptions {
                snapshot: Some(lc.snap_id.to_owned()),
                targets: vec![inv.qname.clone()],
                bindings: BTreeMap::new(),
                overlay: Some(overlay),
            };
            let outcomes = evaluate_invariants(lc.ir, &opts, Some(lc.control))?;
            if outcomes
                .first()
                .is_some_and(|o| matches!(o.status, InvariantStatus::Established { .. }))
            {
                valid_tuples.push(tup);
            }
        }

        constraints.push(RevisionConstraintSpec {
            id: format!("inv:{}", inv.qname),
            support: support_names.clone(),
            predicate: RevisionPredicate::AllowedTuples {
                coords: support_names,
                tuples: valid_tuples,
            },
        });
    }

    Ok(LoweredTriageConstraints {
        constraints,
        missing_slots,
        limit_err: None,
    })
}

fn try_lower_homogeneous_linear(
    lc: &TriageLowerCtx<'_>,
    inv: &IrInvariant,
) -> Option<Vec<RevisionConstraintSpec>> {
    if inv.raw_ast.when_expr.is_some() || inv.entity_params.len() != 1 {
        return None;
    }
    let (param_name, _) = &inv.entity_params[0];
    let matching_subjects: Vec<&archsig_ir::model::IrSubject> = lc
        .snap
        .subjects
        .values()
        .filter(|s| {
            inv.support_fields
                .iter()
                .any(|(ent, _)| ent == &s.type_qname || s.type_qname.ends_with(&format!(".{ent}")))
        })
        .collect();
    if matching_subjects.len() != 1 {
        return None;
    }
    let subj = matching_subjects[0];
    let mut field_vars = BTreeMap::new();
    let mut var_names = Vec::new();
    for fname in subj.fields.keys() {
        let coord = format!("{}.{fname}", subj.id);
        if lc.coord_domains.contains_key(&coord) {
            field_vars.insert(
                (param_name.clone(), fname.clone()),
                PolyExpr::StateVar(coord.clone()),
            );
            var_names.push(coord);
        }
    }
    let mut entity_params = BTreeSet::new();
    entity_params.insert(param_name.clone());
    let env = PolyLowerEnv {
        ir: lc.ir,
        snapshot_id: Some(lc.snap_id),
        module_name: &inv.module,
        domain: lc.coeff_domain.clone(),
        var_polys: BTreeMap::new(),
        entity_params,
        field_vars,
        post_field_vars: BTreeMap::new(),
        arg_vars: BTreeMap::new(),
    };
    let eqs = formula_to_poly_equations(&inv.raw_ast.body, &env).ok()?;
    let mut out = Vec::with_capacity(eqs.len());
    for (idx, poly) in eqs.iter().enumerate() {
        let (coeffs, rhs) = poly_to_affine_row(poly, &var_names, lc.coeff_domain).ok()?;
        if !scalar_is_zero(&rhs) {
            return None;
        }
        let mut terms = Vec::new();
        let mut support = Vec::new();
        for (c, v) in coeffs.into_iter().zip(&var_names) {
            if !scalar_is_zero(&c) {
                terms.push((c, v.clone()));
                support.push(v.clone());
            }
        }
        if !terms.is_empty() {
            out.push(RevisionConstraintSpec {
                id: format!("lin:{}:{idx}", inv.qname),
                support,
                predicate: RevisionPredicate::LinearZero { terms },
            });
        }
    }
    Some(out)
}

fn scalar_is_zero(lit: &ScalarLit) -> bool {
    match lit {
        ScalarLit::Z(n) => n.is_zero(),
        ScalarLit::Q { num, .. } => num.is_zero(),
        ScalarLit::Fp { value, .. } => value.is_zero(),
    }
}

pub(crate) fn scalar_to_ir_value(lit: &ScalarLit, ty: &ResolvedType) -> IrValue {
    match (lit, ty) {
        (ScalarLit::Z(n), ResolvedType::Bool) => IrValue::Bool(!n.is_zero()),
        (ScalarLit::Z(n), _) => IrValue::Int(n.clone()),
        (ScalarLit::Q { num, den }, _) => IrValue::Rat(IrRat::new(num.clone(), den.clone())),
        (ScalarLit::Fp { value, modulus }, _) => IrValue::Fp {
            value: BigInt::from(value.clone()),
            modulus: modulus.clone(),
        },
    }
}
