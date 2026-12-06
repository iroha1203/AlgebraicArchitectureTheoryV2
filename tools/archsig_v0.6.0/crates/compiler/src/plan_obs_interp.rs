//! Stage B-4 `plan-obs --interpretation`: 複数解釈族の頑健判定・Chevalley 四分類・追加観測最小集合・適応観測木。

use crate::plan_obs::PlanObsRequest;
use crate::poly_lower::{
    PolyLowerEnv, formula_to_poly_equations, int_to_scalar, poly_to_affine_row,
    provenance_to_source_ref, scalar_from_typed_ir_value,
};
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, UndeterminedOutcomeArgs, eval_err_to_ir,
    finalize_compute_outcome, finalize_interrupted, finalize_undetermined_outcome,
    map_shigure_verdict, map_silence_reason, run_shigure_guarded, shigure_checks_to_ir,
    shigure_json_to_wire,
};
use crate::triage::{resolve_named_decl, scalar_to_ir_value};
use archsig_eval::expr::{EvalCtx, eval_expr};
use archsig_eval::overlay::SnapshotOverlay;
use archsig_eval::value_ops::EvalTrace;
use archsig_eval::{EvalVal, InvariantStatus, VerifyEvalOptions, evaluate_invariants};
use archsig_ir::model::{FieldState, IrInterpretation, IrSnapshot, IrValue};
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, Finding, FindingKind, HumanGate, IrError, IrResult,
    NextAction, ProofScopeKind, ResponseEnvelope, Severity, UndeterminedCode, Verdict, WireJson,
};
use archsig_lang::ast::archmap::{BranchVal, ValueExpr, ValueExprKind};
use archsig_lang::ast::law::InvariantRole;
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::change::{NamedPoly, PointDomain};
use archsig_shigure::ir::family::{
    CandidateFamilySpec, CandidateSpace, FamilySpec, GoodnessSpec, RealizationFamilySpec,
    RealizationMember, RealizationSpace,
};
use archsig_shigure::ir::observation::{CheckedObservationTask, ObservationTaskSpec};
use archsig_shigure::ir::presentation::CoordValue;
use archsig_shigure::ir::provenance::{MathClause, Provenance};
use archsig_shigure::ir::repair_obs::{AdaptiveSpec, CheckedRepairObsTask, RepairObsTaskSpec};
use archsig_shigure::ir::robustness::{
    CheckedChevalleyTask, CheckedRobustnessTask, ChevalleyTaskSpec, RobustnessTaskSpec,
};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use archsig_shigure::solver::{
    solve_chevalley_task, solve_observation_task, solve_repair_obs_task, solve_robustness_task,
};
use num_bigint::{BigInt, BigUint};
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) fn run_plan_obs_interpretation(
    ctx: &CompileCtx<'_>,
    req: &PlanObsRequest,
    cache_key: &CommandCacheKey,
    canonical_args: &str,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let interp_id = req.interpretation.as_deref().ok_or_else(|| {
        IrError::usage(
            "missing_interpretation",
            "`plan-obs --interpretation` requires an interpretation ID",
        )
    })?;
    let interp = ctx
        .ir
        .candidate_family
        .interpretations
        .get(interp_id)
        .ok_or_else(|| {
            IrError::usage(
                "unknown_interpretation",
                format!("interpretation `{interp_id}` not found"),
            )
        })?;
    let inputs_doc = WireJson::obj([
        ("interpretation", WireJson::Str(interp_id.to_owned())),
        ("snapshot", WireJson::Str(interp.on_snapshot.clone())),
        ("adaptive", WireJson::Bool(req.adaptive)),
    ]);

    if interp.branches.is_empty() {
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "plan-obs",
                canonical_args,
                code: UndeterminedCode::EmptyInterpretationFiber,
                detail: format!("interpretation `{interp_id}` has an empty fiber (0 branches)"),
                backends_used: vec![BackendKind::Robustness],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: true,
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
            },
        );
    }

    let snap_id = req.snapshot.as_deref().unwrap_or(&interp.on_snapshot);
    let snap = ctx.ir.object_model.snapshots.get(snap_id).ok_or_else(|| {
        IrError::usage("unknown_snapshot", format!("snapshot `{snap_id}` missing"))
    })?;

    let coeff_domain = infer_interp_coeff_domain(snap);
    let point_domain = match &coeff_domain {
        CoeffDomain::Z => PointDomain::IntegerPoints,
        CoeffDomain::Q => PointDomain::RationalPoints,
        CoeffDomain::Fp(p) => PointDomain::FiniteFieldPoints(p.clone()),
    };

    let target_invs = resolve_interp_targets(ctx, req)?;
    let built =
        match build_interp_family_spec(ctx, interp, snap_id, snap, &coeff_domain, &target_invs) {
            Ok(v) => v,
            Err(archsig_eval::EvalError::Interrupted { signal, detail }) => {
                return finalize_interrupted(
                    ctx,
                    "plan-obs",
                    canonical_args,
                    signal,
                    detail,
                    vec![BackendKind::Robustness],
                    inputs_doc,
                );
            }
            Err(e) => return Err(eval_err_to_ir(e)),
        };
    let family = built.family;
    let base_value = built.base_value;
    let obs_decls = built.obs_decls;
    let provenance = built.provenance;
    let empty_after_where = built.empty_after_where;

    if empty_after_where {
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "plan-obs",
                canonical_args,
                code: UndeterminedCode::EmptyInterpretationFiber,
                detail: format!(
                    "interpretation `{interp_id}` has an empty fiber after `where` filtering"
                ),
                backends_used: vec![BackendKind::Robustness],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: true,
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
            },
        );
    }

    let rob_spec = RobustnessTaskSpec {
        name: format!("robustness_{interp_id}"),
        family: family.clone(),
        point_domain: point_domain.clone(),
        base_value: base_value.clone(),
        designated_candidate: None,
        check_universal_ring: false,
        fine_base_value: None,
        provenance: provenance.clone(),
    };
    let checked_rob = CheckedRobustnessTask::validate(rob_spec).map_err(|e| {
        IrError::invalid(
            "robustness_validation",
            format!("robustness task validation failed: {e:?}"),
        )
    })?;

    let rob_out =
        match run_shigure_guarded(ctx.ir, ctx.control, || solve_robustness_task(&checked_rob)) {
            Ok(o) => o,
            Err(archsig_eval::EvalError::Interrupted { signal, detail }) => {
                return finalize_interrupted(
                    ctx,
                    "plan-obs",
                    canonical_args,
                    signal,
                    detail,
                    vec![BackendKind::Robustness],
                    inputs_doc,
                );
            }
            Err(e) => return Err(eval_err_to_ir(e)),
        };

    if let archsig_shigure::ir::result::Verdict::Undetermined(reason) = &rob_out.verdict {
        let (code, detail, acts) = map_silence_reason(reason);
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "plan-obs",
                canonical_args,
                code,
                detail,
                backends_used: vec![BackendKind::Robustness],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: false,
                missing_slots: Vec::new(),
                next_actions: acts,
                inputs_doc,
            },
        );
    }

    // N-12: 解釈ファイバ空時は vacuous Established にせず必ず Undetermined(EmptyInterpretationFiber) へ
    if rob_out
        .robustness
        .as_ref()
        .is_some_and(|r| !r.fiber_non_empty.non_empty)
    {
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "plan-obs",
                canonical_args,
                code: UndeterminedCode::EmptyInterpretationFiber,
                detail: format!(
                    "interpretation `{interp_id}` fiber over snapshot `{snap_id}` is empty"
                ),
                backends_used: vec![BackendKind::Robustness],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: true,
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
            },
        );
    }

    let mut backends_used = vec![BackendKind::Robustness];
    let mut certificates = BTreeMap::new();
    let mut app_checks = shigure_checks_to_ir(&rob_out.applicability);
    if let Some(rd) = &rob_out.robustness {
        certificates.insert("robustness".to_owned(), shigure_json_to_wire(&rd.to_json()));
    }

    if matches!(coeff_domain, CoeffDomain::Q | CoeffDomain::Z) {
        let chev_spec = ChevalleyTaskSpec {
            name: format!("chevalley_{interp_id}"),
            family: family.clone(),
            point_domain: PointDomain::AlgebraicClosure,
            base_value: Some(base_value.clone()),
            designated_candidate: None,
            rational_fiber_probes: Vec::new(),
            check_global_regular_section: false,
            check_universal_ring: false,
            provenance: provenance.clone(),
        };
        if let Ok(checked_chev) = CheckedChevalleyTask::validate(chev_spec) {
            match run_shigure_guarded(ctx.ir, ctx.control, || solve_chevalley_task(&checked_chev)) {
                Ok(co) => {
                    backends_used.push(BackendKind::Chevalley);
                    app_checks.extend(shigure_checks_to_ir(&co.applicability));
                    if let Some(cd) = &co.chevalley {
                        certificates
                            .insert("chevalley".to_owned(), shigure_json_to_wire(&cd.to_json()));
                    }
                }
                Err(archsig_eval::EvalError::Interrupted { signal, detail }) => {
                    return finalize_interrupted(
                        ctx,
                        "plan-obs",
                        canonical_args,
                        signal,
                        detail,
                        backends_used,
                        inputs_doc,
                    );
                }
                Err(e) => return Err(eval_err_to_ir(e)),
            }
        }
    }

    let obs_spec = ObservationTaskSpec {
        name: format!("observations_{interp_id}"),
        family,
        point_domain,
        base_value,
        observations: obs_decls,
        law_readout: None,
        provenance: provenance.clone(),
    };
    let checked_obs = CheckedObservationTask::validate(obs_spec).map_err(|e| {
        IrError::invalid(
            "observation_validation",
            format!("observation task validation failed: {e:?}"),
        )
    })?;

    let obs_out =
        match run_shigure_guarded(ctx.ir, ctx.control, || solve_observation_task(&checked_obs)) {
            Ok(o) => o,
            Err(archsig_eval::EvalError::Interrupted { signal, detail }) => {
                return finalize_interrupted(
                    ctx,
                    "plan-obs",
                    canonical_args,
                    signal,
                    detail,
                    backends_used,
                    inputs_doc,
                );
            }
            Err(e) => return Err(eval_err_to_ir(e)),
        };
    backends_used.push(BackendKind::Observations);
    app_checks.extend(shigure_checks_to_ir(&obs_out.applicability));

    let mut findings = Vec::new();
    let mut candidates = Vec::new();
    let mut next_actions = Vec::new();

    if let Some(od) = &obs_out.observations {
        certificates.insert(
            "observations".to_owned(),
            shigure_json_to_wire(&od.to_json()),
        );
        for (i, pair) in od.distinguishing_pairs.iter().enumerate() {
            findings.push(Finding {
                id: format!("plan-obs.interp.pair.{i}"),
                kind: FindingKind::VisibilityGap,
                severity: Severity::Warning,
                code: "interpretation_branch_ambiguity".to_owned(),
                title: format!(
                    "interpretation ambiguity pair #{i} (separating: {})",
                    pair.separating_observations.join(", ")
                ),
                detail: shigure_json_to_wire(&pair.to_json()),
                locations: Vec::new(),
            });
        }
        for set in &od.minimal_sufficient_sets {
            candidates.push(CandidateEntry {
                index: candidates.len(),
                kind: "minimal_observation_set".to_owned(),
                label: set.observations.join(", "),
                cost: set.total_cost.clone(),
                payload: shigure_json_to_wire(&set.to_json()),
            });
            for slot in &set.observations {
                if let Some((subj, fld)) = slot.split_once('.') {
                    next_actions.push(NextAction::RecordObservation {
                        snapshot: snap_id.to_owned(),
                        subject: subj.to_owned(),
                        field: fld.to_owned(),
                        suggested_locations: Vec::new(),
                        reason: format!(
                            "distinguish interpretation `{interp_id}` branches via `{slot}`"
                        ),
                    });
                }
            }
        }
    }

    if req.adaptive {
        let rep_spec = RepairObsTaskSpec {
            name: format!("adaptive_{interp_id}"),
            coeff_domain,
            adaptive: Some(AdaptiveSpec::FromObservations(Box::new(checked_obs))),
            conservation: None,
            integer_sufficiency: None,
            overwrite_pareto: None,
            provenance,
            undeclared_unobserved_slots: Vec::new(),
        };
        if let Ok(checked_rep) = CheckedRepairObsTask::validate(rep_spec) {
            match run_shigure_guarded(ctx.ir, ctx.control, || solve_repair_obs_task(&checked_rep)) {
                Ok(ro) => {
                    backends_used.push(BackendKind::RepairObs);
                    app_checks.extend(shigure_checks_to_ir(&ro.applicability));
                    if let Some(rd) = &ro.repair_obs {
                        certificates
                            .insert("repair_obs".to_owned(), shigure_json_to_wire(&rd.to_json()));
                    }
                }
                Err(archsig_eval::EvalError::Interrupted { signal, detail }) => {
                    return finalize_interrupted(
                        ctx,
                        "plan-obs",
                        canonical_args,
                        signal,
                        detail,
                        backends_used,
                        inputs_doc,
                    );
                }
                Err(e) => return Err(eval_err_to_ir(e)),
            }
        }
    }

    if let archsig_shigure::ir::result::Verdict::Undetermined(reason) = &obs_out.verdict {
        let (code, detail, acts) = map_silence_reason(reason);
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "plan-obs",
                canonical_args,
                code,
                detail,
                backends_used,
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: false,
                missing_slots: Vec::new(),
                next_actions: if acts.is_empty() { next_actions } else { acts },
                inputs_doc,
            },
        );
    }

    let verdict = match obs_out.observations.as_ref() {
        Some(od) if !od.sufficient => Verdict::Refuted,
        _ => map_shigure_verdict(&rob_out.verdict),
    };

    if verdict == Verdict::Refuted && next_actions.is_empty() {
        next_actions.push(NextAction::AskHuman {
            gate: HumanGate::AdoptRequiredLaw,
            options: vec![
                "add_view_observation".to_owned(),
                "narrow_branches".to_owned(),
            ],
            reason: "candidate observations are insufficient to distinguish branches".to_owned(),
        });
    }

    finalize_compute_outcome(
        ctx,
        Some(cache_key),
        ComputeOutcomeArgs {
            command: "plan-obs",
            canonical_args,
            verdict,
            interrupt_kind: None,
            summary: format!(
                "plan-obs --interpretation {interp_id}: {} ({} minimal set(s))",
                verdict.as_str(),
                candidates.len()
            ),
            findings,
            candidates,
            missing_slots: Vec::new(),
            next_actions,
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used,
            applicability_satisfied: true,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: true,
            caveat: "fiber robustness, Chevalley stratification, and observation sufficiency"
                .to_owned(),
            applicability_checks: app_checks,
            certificates,
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
            inputs_doc,
        },
    )
}

fn infer_interp_coeff_domain(snap: &IrSnapshot) -> CoeffDomain {
    let mut fps = BTreeSet::new();
    let mut has_q = false;
    for subj in snap.subjects.values() {
        for fs in subj.fields.values() {
            let ty = match fs {
                FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty,
            };
            match ty {
                ResolvedType::Q => has_q = true,
                ResolvedType::Fp(p) => {
                    fps.insert(p.clone());
                }
                _ => {}
            }
        }
    }
    if has_q {
        CoeffDomain::Q
    } else if fps.len() == 1 {
        CoeffDomain::Fp(fps.into_iter().next().unwrap_or_else(|| BigUint::from(2u8)))
    } else {
        CoeffDomain::Z
    }
}

fn resolve_interp_targets<'a>(
    ctx: &'a CompileCtx<'_>,
    req: &PlanObsRequest,
) -> IrResult<Vec<&'a archsig_ir::IrInvariant>> {
    if !req.targets.is_empty() {
        let mut out = Vec::with_capacity(req.targets.len());
        for t in &req.targets {
            let (_, inv) = resolve_named_decl(&ctx.ir.constraint_system.invariants, t, "target")?;
            out.push(inv);
        }
        return Ok(out);
    }
    Ok(ctx
        .ir
        .constraint_system
        .invariants
        .values()
        .filter(|inv| inv.role == InvariantRole::Required && inv.scalar_params.is_empty())
        .collect())
}

struct BuiltInterpFamily {
    family: FamilySpec,
    base_value: Vec<ScalarLit>,
    obs_decls: Vec<archsig_shigure::ir::observation::CandidateObservationDecl>,
    provenance: Provenance,
    empty_after_where: bool,
}

fn build_interp_family_spec(
    ctx: &CompileCtx<'_>,
    interp: &IrInterpretation,
    snap_id: &str,
    snap: &IrSnapshot,
    domain: &CoeffDomain,
    target_invs: &[&archsig_ir::IrInvariant],
) -> archsig_eval::EvalResult<BuiltInterpFamily> {
    let mut b_coords: Vec<(String, ScalarLit)> = Vec::new();
    let mut field_types: BTreeMap<String, ResolvedType> = BTreeMap::new();
    let mut known_map: BTreeMap<String, ScalarLit> = BTreeMap::new();

    for (subj_id, subj) in &snap.subjects {
        for (fname, fs) in &subj.fields {
            let coord = format!("{subj_id}.{fname}");
            let ty = match fs {
                FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty.clone(),
            };
            if !matches!(
                ty,
                ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_) | ResolvedType::Bool
            ) {
                continue;
            }
            field_types.insert(coord.clone(), ty.clone());
            if let FieldState::Known { value, .. } = fs
                && let Some(lit) = scalar_from_value_or_bool(value, &ty, domain)
            {
                known_map.insert(coord.clone(), lit.clone());
                b_coords.push((coord, lit));
            }
        }
    }

    let mut branch_coords: BTreeSet<String> = b_coords.iter().map(|(c, _)| c.clone()).collect();
    for br in &interp.branches {
        for (s, f, _, _) in &br.assigns {
            branch_coords.insert(format!("{s}.{f}"));
        }
    }
    let needs_indicator = !target_invs.is_empty();
    let mut u_vars: Vec<String> = branch_coords.iter().cloned().collect();
    if needs_indicator {
        u_vars.push("__target_ok".to_owned());
    }
    if u_vars.is_empty() {
        u_vars.push("__branch_slot".to_owned());
    }
    if b_coords.is_empty() {
        let zero = int_to_scalar(&BigInt::zero(), domain).unwrap_or_else(|_| ScalarLit::int(0));
        b_coords.push((u_vars[0].clone(), zero));
    }
    let b_vars: Vec<String> = b_coords.iter().map(|(c, _)| format!("b:{c}")).collect();
    let base_value: Vec<ScalarLit> = b_coords.iter().map(|(_, v)| v.clone()).collect();
    let reading_q: Vec<PolyExpr> = b_coords
        .iter()
        .map(|(c, _)| PolyExpr::ParamVar(c.clone()))
        .collect();
    let c_vars: Vec<String> = b_coords.iter().map(|(c, _)| format!("c:{c}")).collect();
    let pi: Vec<PolyExpr> = c_vars
        .iter()
        .map(|c| PolyExpr::ParamVar(c.clone()))
        .collect();

    let mut members = Vec::with_capacity(interp.branches.len());
    let default_origin = ctx
        .ir
        .object_model
        .origins
        .values()
        .next()
        .map(provenance_to_source_ref)
        .unwrap_or_else(|| provenance_to_source_ref(&snap.provenance));

    for (idx, br) in interp.branches.iter().enumerate() {
        let origin = interp
            .branch_origins
            .get(idx)
            .map(|(_, p)| provenance_to_source_ref(p))
            .unwrap_or_else(|| default_origin.clone());
        let mut assignments = BTreeMap::new();
        for c in &u_vars {
            if let Some(v) = known_map.get(c) {
                assignments.insert(c.clone(), CoordValue::Observed(v.clone()));
            }
        }
        let mut overlay_overrides = BTreeMap::new();
        for (s, f, bv, _) in &br.assigns {
            let coord = format!("{s}.{f}");
            let ty = field_types.get(&coord).cloned().unwrap_or(ResolvedType::Z);
            if let Some(lit) = branch_val_to_scalar(bv, &ty, domain) {
                assignments.insert(coord.clone(), CoordValue::Observed(lit.clone()));
                overlay_overrides.insert((s.clone(), f.clone()), scalar_to_ir_value(&lit, &ty));
            } else {
                assignments.insert(coord, CoordValue::Missing);
            }
        }
        if let Some(where_expr) = &br.where_expr
            && br.params.is_empty()
        {
            let ov = SnapshotOverlay {
                snapshot_id: Some(snap_id.to_owned()),
                overrides: overlay_overrides.clone(),
                ..Default::default()
            };
            let ev_ctx = EvalCtx {
                ir: ctx.ir,
                snapshot_id: snap_id,
                overlay: Some(&ov),
                post_overlay: None,
                module_name: "",
                using_schemas: &snap.using_schemas,
                control: Some(ctx.control),
            };
            let mut tr = EvalTrace {
                accessed_provenances: BTreeSet::new(),
            };
            if let Ok(EvalVal::Known(IrValue::Bool(false))) =
                eval_expr(&ev_ctx, where_expr, &BTreeMap::new(), &mut tr, 0)
            {
                continue;
            }
        }
        if needs_indicator {
            let ok = check_branch_satisfies_targets(ctx, snap_id, target_invs, overlay_overrides)?;
            let ind = if ok {
                int_to_scalar(&BigInt::zero(), domain).unwrap_or_else(|_| ScalarLit::int(0))
            } else {
                int_to_scalar(&BigInt::from(1), domain).unwrap_or_else(|_| ScalarLit::int(1))
            };
            assignments.insert("__target_ok".to_owned(), CoordValue::Observed(ind));
        }
        for c in &u_vars {
            assignments.entry(c.clone()).or_insert(CoordValue::Symbolic);
        }
        members.push(RealizationMember {
            id: br.id.clone(),
            assignments,
            is_raw_candidate: false,
            presentation: None,
            origin,
        });
    }

    let equations = if needs_indicator {
        vec![NamedPoly::new(
            "target_satisfied",
            PolyExpr::ParamVar("__target_ok".to_owned()),
        )]
    } else {
        try_lower_target_equations(ctx.ir, snap_id, snap, domain, target_invs)
    };

    let obs_decls =
        build_candidate_observations(ctx, snap_id, &branch_coords, &known_map, &default_origin);

    let mut prov = Provenance::new(
        ctx.ir
            .object_model
            .origins
            .values()
            .map(provenance_to_source_ref)
            .collect(),
        vec![MathClause::AatCh18Thm18Dot3, MathClause::AatCh18Prop18Dot9],
    );
    if prov.origins.is_empty() {
        prov.origins.push(default_origin.clone());
    }

    let empty_after_where = members.is_empty();
    let family = FamilySpec {
        name: format!("interp_{}", interp.id),
        coeff_domain: domain.clone(),
        realizations: RealizationFamilySpec {
            name: format!("real_{}", interp.id),
            u_vars: u_vars.clone(),
            b_vars: b_vars.clone(),
            reading_q,
            space: RealizationSpace::FiniteMembers(members),
        },
        candidates: CandidateFamilySpec {
            name: format!("cand_{}", interp.id),
            c_vars,
            pi,
            space: CandidateSpace::FiniteMembers(Vec::new()),
        },
        goodness: GoodnessSpec::Direct {
            equations,
            invertibles: Vec::new(),
            preservation: None,
            raw_sequence: None,
        },
        reading_comparison: None,
        provenance: prov.clone(),
    };

    Ok(BuiltInterpFamily {
        family,
        base_value,
        obs_decls,
        provenance: prov,
        empty_after_where,
    })
}

fn check_branch_satisfies_targets(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    target_invs: &[&archsig_ir::IrInvariant],
    overrides: BTreeMap<(String, String), IrValue>,
) -> archsig_eval::EvalResult<bool> {
    let overlay = SnapshotOverlay {
        snapshot_id: Some(snap_id.to_owned()),
        overrides,
        ..Default::default()
    };
    let opts = VerifyEvalOptions {
        snapshot: Some(snap_id.to_owned()),
        targets: target_invs.iter().map(|i| i.qname.clone()).collect(),
        bindings: BTreeMap::new(),
        overlay: Some(overlay),
    };
    let outcomes = evaluate_invariants(ctx.ir, &opts, Some(ctx.control))?;
    Ok(outcomes
        .iter()
        .all(|o| matches!(o.status, InvariantStatus::Established { .. })))
}

fn try_lower_target_equations(
    ir: &archsig_ir::UnifiedIr,
    snap_id: &str,
    snap: &IrSnapshot,
    domain: &CoeffDomain,
    target_invs: &[&archsig_ir::IrInvariant],
) -> Vec<NamedPoly> {
    let mut out = Vec::new();
    for inv in target_invs {
        if inv.entity_params.len() != 1 || !inv.scalar_params.is_empty() {
            continue;
        }
        let (pname, _) = &inv.entity_params[0];
        let Some(subj) = snap.subjects.values().find(|s| {
            inv.support_fields
                .iter()
                .any(|(ent, _)| ent == &s.type_qname || s.type_qname.ends_with(&format!(".{ent}")))
        }) else {
            continue;
        };
        let mut field_vars = BTreeMap::new();
        for fname in subj.fields.keys() {
            field_vars.insert(
                (pname.clone(), fname.clone()),
                PolyExpr::ParamVar(format!("{}.{fname}", subj.id)),
            );
        }
        let mut entity_params = BTreeSet::new();
        entity_params.insert(pname.clone());
        let env = PolyLowerEnv {
            ir,
            snapshot_id: Some(snap_id),
            module_name: &inv.module,
            domain: domain.clone(),
            var_polys: BTreeMap::new(),
            entity_params,
            field_vars,
            post_field_vars: BTreeMap::new(),
            arg_vars: BTreeMap::new(),
        };
        if let Ok(polys) = formula_to_poly_equations(&inv.raw_ast.body, &env) {
            let var_names: Vec<String> = subj
                .fields
                .keys()
                .map(|f| format!("{}.{f}", subj.id))
                .collect();
            for (idx, p) in polys.into_iter().enumerate() {
                if poly_to_affine_row(&p, &var_names, domain).is_ok() {
                    out.push(NamedPoly::new(format!("{}:{idx}", inv.qname), p));
                }
            }
        }
    }
    out
}

fn build_candidate_observations(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    branch_coords: &BTreeSet<String>,
    known_map: &BTreeMap<String, ScalarLit>,
    origin: &archsig_shigure::ir::provenance::SourceRef,
) -> Vec<archsig_shigure::ir::observation::CandidateObservationDecl> {
    let mut cost_by_field: BTreeMap<String, BigInt> = BTreeMap::new();
    for v in ctx.ir.visibility_cover.views.values() {
        let c = v
            .observe_cost
            .as_ref()
            .map(|r| {
                if r.den.is_zero() || r.num.is_zero() {
                    BigInt::from(1)
                } else {
                    (r.num.clone() + r.den.clone() - BigInt::from(1)) / r.den.clone()
                }
            })
            .unwrap_or_else(|| BigInt::from(1));
        for (_, fld) in &v.support_fields {
            cost_by_field.insert(fld.clone(), c.clone());
        }
    }
    let mut decls = Vec::new();
    for coord in branch_coords {
        if known_map.contains_key(coord) {
            continue;
        }
        let fld = coord.split_once('.').map_or(coord.as_str(), |(_, f)| f);
        let cost = cost_by_field
            .get(fld)
            .cloned()
            .unwrap_or_else(|| BigInt::from(1));
        let _ = snap_id;
        decls.push(archsig_shigure::ir::observation::CandidateObservationDecl {
            id: coord.clone(),
            components: vec![NamedPoly::new(
                coord.clone(),
                PolyExpr::ParamVar(coord.clone()),
            )],
            cost: Some(cost),
            origin: origin.clone(),
        });
    }
    decls
}

fn branch_val_to_scalar(
    bv: &BranchVal,
    ty: &ResolvedType,
    domain: &CoeffDomain,
) -> Option<ScalarLit> {
    match bv {
        BranchVal::Value(ve) => value_expr_to_scalar(ve, domain),
        BranchVal::Expr(e) => match &e.kind {
            archsig_lang::ast::expr::ExprKind::Int(n) => int_to_scalar(n, domain).ok(),
            archsig_lang::ast::expr::ExprKind::Bool(b) => {
                let _ = ty;
                int_to_scalar(&i64::from(*b).into(), domain).ok()
            }
            _ => None,
        },
    }
}

fn value_expr_to_scalar(ve: &ValueExpr, domain: &CoeffDomain) -> Option<ScalarLit> {
    match &ve.kind {
        ValueExprKind::Int(n) => int_to_scalar(n, domain).ok(),
        ValueExprKind::Bool(b) => int_to_scalar(&i64::from(*b).into(), domain).ok(),
        ValueExprKind::Rat { num, den } => match domain {
            CoeffDomain::Q => ScalarLit::rat(num.clone(), den.clone()),
            CoeffDomain::Z if *den == BigInt::from(1) => Some(ScalarLit::int(num.clone())),
            _ => None,
        },
        ValueExprKind::Fp(fp) => match domain {
            CoeffDomain::Fp(m) if *m == fp.modulus => ScalarLit::fp(fp.value.clone(), m.clone()),
            _ => None,
        },
        ValueExprKind::Annotated { expr, .. } => value_expr_to_scalar(expr, domain),
        _ => None,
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
