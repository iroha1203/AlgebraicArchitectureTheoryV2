//! Stage B-4 `plan-obs --interpretation` 低下ヘルパ（Finding 1・2・7 対応）。

use crate::plan_obs::PlanObsRequest;
use crate::plan_obs::interp_candidates::{
    TargetEqLowerArgs, build_base_and_candidates, build_candidate_observations,
    collect_allowed_change_coords, extract_single_candidate_overrides,
    try_lower_target_equations_with_change,
};
use crate::poly_lower::{
    coeff_domain_from_stats, int_to_scalar, provenance_to_source_ref, scalar_from_typed_ir_value,
    scalar_to_ir_value,
};
use archsig_eval::expr::{EvalCtx, eval_expr};
use archsig_eval::{
    EvalError, EvalTrace, EvalVal, InvariantStatus, SlotKey, VerifyEvalOptions, evaluate_invariants,
};
use archsig_ir::SnapshotOverlay;
use archsig_ir::model::{FieldState, IrChange, IrInterpretation, IrSnapshot, IrValue};
use archsig_ir::resolve_named_decl;
use archsig_ir::{
    CheckedBranchVal, CoeffDomainStats, InvariantRole, IrChangeClause, IrInvariant, IrResult,
    ResourceLimitInfo, TypedExpr, UndeterminedCode, UnifiedIr,
};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::change::NamedPoly;
use archsig_shigure::ir::family::{
    CandidateFamilySpec, CandidateSpace, FamilySpec, GoodnessSpec, RealizationFamilySpec,
    RealizationMember, RealizationSpace,
};
use archsig_shigure::ir::observation::CandidateObservationDecl;
use archsig_shigure::ir::presentation::CoordValue;
use archsig_shigure::ir::provenance::{MathClause, Provenance};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use num_bigint::BigInt;
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct BuiltInterpFamily {
    pub family: FamilySpec,
    pub base_value: Vec<ScalarLit>,
    pub obs_decls: Vec<CandidateObservationDecl>,
    pub provenance: Provenance,
    pub empty_fiber: bool,
    pub is_polynomial_scheme: bool,
}

pub(crate) enum InterpLowerStop {
    EmptyFiber(String),
    Undetermined {
        code: UndeterminedCode,
        limit_info: Option<ResourceLimitInfo>,
        missing_slots: BTreeSet<SlotKey>,
        detail: String,
    },
    Interrupted(EvalError),
}

pub(crate) fn infer_interp_coeff_domain(
    ir: &UnifiedIr,
    snap: &IrSnapshot,
    interp: &IrInterpretation,
    target_invs: &[&IrInvariant],
) -> Result<CoeffDomain, String> {
    let mut stats = CoeffDomainStats::default();
    let mut visited_views = std::collections::HashSet::new();
    let mut active_types: BTreeSet<String> = BTreeSet::new();

    for inv in target_invs {
        for (_, pty) in &inv.entity_params {
            if let Some(tq) = pty.target_qname() {
                active_types.insert(tq.to_owned());
            }
        }
        for (_, sty) in &inv.scalar_params {
            stats.record_ty(sty);
        }
        archsig_ir::collect_typed_coeff_stats(
            &inv.body,
            &ir.visibility_cover.views,
            &mut stats,
            &mut visited_views,
        );
        if let Some(wexpr) = &inv.when_expr {
            archsig_ir::collect_typed_coeff_stats(
                wexpr,
                &ir.visibility_cover.views,
                &mut stats,
                &mut visited_views,
            );
        }
    }

    for br in &interp.branches {
        for (_, ty) in &br.params {
            stats.record_ty(ty);
        }
        if let Some(wexpr) = &br.where_expr {
            archsig_ir::collect_typed_coeff_stats(
                wexpr,
                &ir.visibility_cover.views,
                &mut stats,
                &mut visited_views,
            );
        }
        for (sid, _, bv, _, _) in &br.assigns {
            if let Some(subj) = snap.subjects.get(sid) {
                active_types.insert(subj.type_qname.clone());
            }
            match bv {
                CheckedBranchVal::Value(Some(v)) => match v {
                    IrValue::Rat(_) => stats.has_q = true,
                    IrValue::Fp { modulus, .. } => {
                        stats.fp_moduli.insert(modulus.clone());
                    }
                    _ => {}
                },
                CheckedBranchVal::Value(None) => {}
                CheckedBranchVal::Expr(te) => {
                    archsig_ir::collect_typed_coeff_stats(
                        te,
                        &ir.visibility_cover.views,
                        &mut stats,
                        &mut visited_views,
                    );
                }
            }
        }
    }

    let mut inv_active_types: BTreeSet<String> = BTreeSet::new();
    let mut active_type_fields: BTreeSet<(String, String)> = BTreeSet::new();
    let mut active_subj_fields: BTreeSet<(String, String)> = BTreeSet::new();
    for inv in target_invs {
        for (_, pty) in &inv.entity_params {
            if let Some(tq) = pty.target_qname() {
                inv_active_types.insert(tq.to_owned());
            }
        }
        for (ent_qname, fname) in &inv.support_fields {
            active_type_fields.insert((ent_qname.clone(), fname.clone()));
        }
    }
    for br in &interp.branches {
        for (sid, fname, _, _, _) in &br.assigns {
            active_subj_fields.insert((sid.clone(), fname.clone()));
            if let Some(subj) = snap.subjects.get(sid) {
                active_type_fields.insert((subj.type_qname.clone(), fname.clone()));
            }
        }
    }

    for (sid, subj) in &snap.subjects {
        if !active_types.is_empty() && !active_types.contains(&subj.type_qname) {
            continue;
        }
        let filter_this_subj = inv_active_types
            .iter()
            .any(|et| crate::inv_support::entity_matches_qname(&subj.type_qname, et));
        for (fname, fs) in &subj.fields {
            if filter_this_subj
                && !active_subj_fields.contains(&(sid.clone(), fname.clone()))
                && !active_type_fields.iter().any(|(et, ef)| {
                    ef == fname && crate::inv_support::entity_matches_qname(&subj.type_qname, et)
                })
            {
                continue;
            }
            let ty = match fs {
                FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty,
            };
            stats.record_ty(ty);
        }
    }
    coeff_domain_from_stats(&stats, "interpretation")
}

pub(crate) fn resolve_interp_targets<'a>(
    ir: &'a UnifiedIr,
    snap: &IrSnapshot,
    interp: &IrInterpretation,
    change: Option<&IrChange>,
    req: &PlanObsRequest,
) -> IrResult<Vec<&'a IrInvariant>> {
    if !req.targets.is_empty() {
        let mut out = Vec::with_capacity(req.targets.len());
        for t in &req.targets {
            let (_, inv) = resolve_named_decl(&ir.constraint_system.invariants, t, "target")?;
            out.push(inv);
        }
        return Ok(out);
    }
    let mut seed_types: BTreeSet<String> = BTreeSet::new();
    for br in &interp.branches {
        for (sid, _, _, _, _) in &br.assigns {
            if let Some(subj) = snap.subjects.get(sid) {
                seed_types.insert(subj.type_qname.clone());
            }
        }
    }
    if let Some(ch) = change {
        for (_, pty) in &ch.params {
            if let Some(tq) = pty.target_qname() {
                seed_types.insert(tq.to_owned());
            }
        }
        for allow in &ch.allows {
            seed_types.insert(allow.type_field.0.clone());
        }
        for (tq, _) in &ch.target_fields {
            seed_types.insert(tq.clone());
        }
    }
    let req_invs: Vec<&IrInvariant> = ir
        .constraint_system
        .invariants
        .values()
        .filter(|inv| inv.role == InvariantRole::Required)
        .collect();
    if seed_types.is_empty() {
        return Ok(req_invs);
    }
    let mut component = seed_types;
    let mut changed = true;
    while changed {
        changed = false;
        for inv in &req_invs {
            let mut inv_types: BTreeSet<&str> = BTreeSet::new();
            for (_, pty) in &inv.entity_params {
                if let Some(tq) = pty.target_qname() {
                    inv_types.insert(tq);
                }
            }
            for (tq, _) in &inv.support_fields {
                inv_types.insert(tq.as_str());
            }
            if inv_types.iter().any(|t| component.contains(*t)) {
                for t in inv_types {
                    if component.insert(t.to_owned()) {
                        changed = true;
                    }
                }
            }
        }
    }
    Ok(req_invs
        .into_iter()
        .filter(|inv| {
            (inv.entity_params.is_empty() && inv.support_fields.is_empty())
                || inv
                    .entity_params
                    .iter()
                    .filter_map(|(_, pty)| pty.target_qname())
                    .any(|t| component.contains(t))
                || inv
                    .support_fields
                    .iter()
                    .any(|(tq, _)| component.contains(tq))
        })
        .collect())
}

pub(crate) struct BuildFamilyInput<'a> {
    pub ir: &'a UnifiedIr,
    pub control: &'a archsig_common::control::Control,
    pub interp: &'a IrInterpretation,
    pub snap_id: &'a str,
    pub snap: &'a IrSnapshot,
    pub domain: &'a CoeffDomain,
    pub target_invs: &'a [&'a IrInvariant],
    pub change: Option<&'a IrChange>,
}

pub(crate) fn build_interp_family_spec(
    inp: &BuildFamilyInput<'_>,
) -> Result<BuiltInterpFamily, InterpLowerStop> {
    let allowed_change_coords = collect_allowed_change_coords(inp.snap, inp.change);
    let mut b_coords: Vec<(String, ScalarLit)> = Vec::new();
    let mut field_types: BTreeMap<String, ResolvedType> = BTreeMap::new();
    let mut known_map: BTreeMap<String, ScalarLit> = BTreeMap::new();
    let mut missing_in_snap: BTreeMap<String, (String, String)> = BTreeMap::new();

    for (subj_id, subj) in &inp.snap.subjects {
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
            match fs {
                FieldState::Known { value, .. } => {
                    if let Some(lit) = scalar_from_value_or_bool(value, &ty, inp.domain) {
                        known_map.insert(coord.clone(), lit.clone());
                        if !allowed_change_coords.contains(&coord) {
                            b_coords.push((coord, lit));
                        }
                    }
                }
                FieldState::Missing { .. } => {
                    missing_in_snap.insert(coord, (subj_id.clone(), fname.clone()));
                }
            }
        }
    }

    let mut branch_coords: BTreeSet<String> = known_map.keys().cloned().collect();
    let mut has_parametric = false;
    for br in &inp.interp.branches {
        if !br.params.is_empty() {
            has_parametric = true;
        }
        for (s, f, _, _, _) in &br.assigns {
            branch_coords.insert(format!("{s}.{f}"));
        }
    }

    let default_origin = inp
        .ir
        .object_model
        .origins
        .values()
        .next()
        .map(provenance_to_source_ref)
        .unwrap_or_else(|| provenance_to_source_ref(&inp.snap.provenance));

    let zero =
        int_to_scalar(&BigInt::zero(), inp.domain).map_err(|e| InterpLowerStop::Undetermined {
            code: UndeterminedCode::UnsupportedCoeffRing,
            limit_info: None,
            missing_slots: BTreeSet::new(),
            detail: e.message(),
        })?;
    let has_scalar_change = inp.change.is_some_and(|ch| {
        ch.params.iter().any(|(_, ty)| {
            matches!(
                ty,
                ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_) | ResolvedType::Bool
            )
        })
    });
    if has_parametric || has_scalar_change {
        return crate::plan_obs::interp_scheme::build_scheme_interp_family(
            crate::plan_obs::interp_scheme::SchemeFamilyArgs {
                inp,
                b_coords: &b_coords,
                known_map: &known_map,
                missing_in_snap: &missing_in_snap,
                field_types: &field_types,
                branch_coords: &branch_coords,
                allowed_change_coords: &allowed_change_coords,
                zero: &zero,
                default_origin: &default_origin,
            },
        );
    }

    let base_cands = build_base_and_candidates(
        inp,
        &b_coords,
        &known_map,
        &missing_in_snap,
        &field_types,
        &zero,
        &default_origin,
    )?;
    let b_vars = base_cands.b_vars;
    let base_value = base_cands.base_value;
    let reading_q = base_cands.reading_q;
    let mut c_vars = base_cands.c_vars;
    let pi = base_cands.pi;
    let cand_members = base_cands.cand_members;

    let has_real_change = inp.change.is_some_and(|ch| {
        ch.clauses
            .iter()
            .any(|c| matches!(c, IrChangeClause::Allow { .. }))
    });
    let symbolic_eqs_opt = if has_real_change {
        try_lower_target_equations_with_change(TargetEqLowerArgs {
            ir: inp.ir,
            snap_id: inp.snap_id,
            snap: inp.snap,
            domain: inp.domain,
            target_invs: inp.target_invs,
            branch_coords: &branch_coords,
            allowed_change_coords: &allowed_change_coords,
            control: inp.control,
        })?
    } else {
        None
    };
    let can_use_symbolic_eqs =
        !inp.target_invs.is_empty() && has_real_change && symbolic_eqs_opt.is_some();
    let needs_indicator = !inp.target_invs.is_empty() && !can_use_symbolic_eqs;

    if has_real_change && !can_use_symbolic_eqs && cand_members.len() > 1 {
        return Err(InterpLowerStop::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            limit_info: None,
            missing_slots: BTreeSet::new(),
            detail: "non-equational target with multi-choice `--change` requires symbolic polynomial lowering".to_owned(),
        });
    }
    let single_cand_overrides = if has_real_change
        && !can_use_symbolic_eqs
        && cand_members.len() == 1
    {
        extract_single_candidate_overrides(&cand_members[0], &field_types, &allowed_change_coords)
            .map_err(InterpLowerStop::Interrupted)?
    } else {
        BTreeMap::new()
    };

    let mut u_vars: Vec<String> = branch_coords.iter().cloned().collect();
    if needs_indicator {
        u_vars.push("__target_ok".to_owned());
    }
    if u_vars.is_empty() {
        if inp.interp.branches.is_empty() {
            return Err(InterpLowerStop::EmptyFiber(format!(
                "interpretation `{}` has zero branches and zero scalar coordinates",
                inp.interp.id
            )));
        }
        return Err(InterpLowerStop::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            limit_info: None,
            missing_slots: BTreeSet::new(),
            detail: format!(
                "interpretation `{}` has zero scalar coordinates",
                inp.interp.id
            ),
        });
    }
    for cv in &c_vars {
        if u_vars.contains(cv) {
            return Err(InterpLowerStop::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                missing_slots: BTreeSet::new(),
                detail: format!("variable collision on candidate var `{cv}`"),
            });
        }
    }

    let mut members = Vec::with_capacity(inp.interp.branches.len());
    for (idx, br) in inp.interp.branches.iter().enumerate() {
        let origin = inp
            .interp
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
        let mut conflicts_with_known = false;
        for (s, f, bv, _, _) in &br.assigns {
            let coord = format!("{s}.{f}");
            let ty = field_types.get(&coord).cloned().unwrap_or(ResolvedType::Z);
            let lit = eval_ground_branch_val(inp, bv, &ty, &overlay_overrides)?;
            if let Some(known_lit) = known_map.get(&coord)
                && known_lit != &lit
            {
                conflicts_with_known = true;
                break;
            }
            assignments.insert(coord.clone(), CoordValue::Observed(lit.clone()));
            overlay_overrides.insert(
                (s.clone(), f.clone()),
                Some(scalar_to_ir_value(&lit, &ty).map_err(InterpLowerStop::Interrupted)?),
            );
        }
        if conflicts_with_known {
            continue;
        }

        if let Some(where_expr) = &br.where_expr {
            let keep = eval_ground_where(inp, where_expr, &overlay_overrides)?;
            if !keep {
                continue;
            }
        }

        let mut unassigned_missing = BTreeSet::new();
        for c in &u_vars {
            if c == "__target_ok" {
                continue;
            }
            if !assignments.contains_key(c) {
                if let Some((su, fl)) = missing_in_snap.get(c) {
                    unassigned_missing.insert(SlotKey::new(inp.snap_id, su, fl));
                } else {
                    return Err(InterpLowerStop::Undetermined {
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        limit_info: None,
                        missing_slots: BTreeSet::new(),
                        detail: format!("branch `{}` does not bind coordinate `{c}`", br.id),
                    });
                }
            }
        }
        if !unassigned_missing.is_empty() {
            return Err(InterpLowerStop::Undetermined {
                code: UndeterminedCode::UnobservedDependency,
                limit_info: None,
                missing_slots: unassigned_missing.into_iter().collect(),
                detail: format!("branch `{}` leaves snapshot slots unobserved", br.id),
            });
        }

        if needs_indicator {
            let mut target_overrides = overlay_overrides.clone();
            for (k, v) in &single_cand_overrides {
                target_overrides.insert(k.clone(), v.clone());
            }
            let ok = check_branch_satisfies_targets(inp, target_overrides)?;
            let ind =
                int_to_scalar(&BigInt::from(if ok { 0 } else { 1 }), inp.domain).map_err(|e| {
                    InterpLowerStop::Undetermined {
                        code: UndeterminedCode::UnsupportedCoeffRing,
                        limit_info: None,
                        missing_slots: BTreeSet::new(),
                        detail: e.message(),
                    }
                })?;
            assignments.insert("__target_ok".to_owned(), CoordValue::Observed(ind));
        }
        members.push(RealizationMember {
            id: br.id.clone(),
            assignments,
            is_raw_candidate: false,
            presentation: None,
            origin,
        });
    }

    if members.is_empty() {
        return Err(InterpLowerStop::EmptyFiber(format!(
            "interpretation `{}` has an empty fiber after `where` filtering",
            inp.interp.id
        )));
    }

    let equations = if needs_indicator {
        vec![NamedPoly::new(
            "target_satisfied",
            PolyExpr::ParamVar("__target_ok".to_owned()),
        )]
    } else {
        symbolic_eqs_opt.unwrap_or_default()
    };

    let obs_decls = build_candidate_observations(
        inp.ir,
        inp.snap,
        inp.domain,
        &branch_coords,
        &known_map,
        &default_origin,
    )?;

    let mut prov = Provenance::new(
        inp.ir
            .object_model
            .origins
            .values()
            .map(provenance_to_source_ref)
            .collect(),
        vec![MathClause::AatCh18Thm18Dot3, MathClause::AatCh18Prop18Dot9],
    );
    if prov.origins.is_empty() {
        prov.origins.push(default_origin);
    }

    if c_vars.is_empty() {
        c_vars.push("__cand_id".to_owned());
    }
    let family = FamilySpec {
        name: format!("interp_{}", inp.interp.id),
        coeff_domain: inp.domain.clone(),
        realizations: RealizationFamilySpec {
            name: format!("real_{}", inp.interp.id),
            u_vars,
            b_vars,
            reading_q,
            space: RealizationSpace::FiniteMembers(members),
        },
        candidates: CandidateFamilySpec {
            name: format!("cand_{}", inp.interp.id),
            c_vars,
            pi,
            space: CandidateSpace::FiniteMembers(cand_members),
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
        empty_fiber: false,
        is_polynomial_scheme: false,
    })
}

pub(crate) fn is_change_param_entity(ty: &ResolvedType) -> bool {
    matches!(
        ty,
        ResolvedType::Entity(_)
            | ResolvedType::Ref(_)
            | ResolvedType::Owned { .. }
            | ResolvedType::Arrow(_)
    )
}

pub(crate) fn resolve_entity_type_name(ty: &ResolvedType) -> Option<&str> {
    match ty {
        ResolvedType::Entity(q) | ResolvedType::Ref(q) | ResolvedType::Arrow(q) => Some(q.as_str()),
        ResolvedType::Owned { target, .. } => Some(target.as_str()),
        _ => None,
    }
}

fn eval_ground_branch_val(
    inp: &BuildFamilyInput<'_>,
    bv: &CheckedBranchVal,
    ty: &ResolvedType,
    overrides: &BTreeMap<(String, String), Option<IrValue>>,
) -> Result<ScalarLit, InterpLowerStop> {
    match bv {
        CheckedBranchVal::Value(Some(v)) => {
            ir_value_to_scalar(v, inp.domain).ok_or_else(|| InterpLowerStop::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                missing_slots: BTreeSet::new(),
                detail: "branch assignment value is missing or incompatible with scalar domain"
                    .to_owned(),
            })
        }
        CheckedBranchVal::Value(None) => Err(InterpLowerStop::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            limit_info: None,
            missing_slots: BTreeSet::new(),
            detail: "branch assignment value is missing or incompatible with scalar domain"
                .to_owned(),
        }),
        CheckedBranchVal::Expr(e) => {
            let mut ov = SnapshotOverlay::for_snapshot(inp.snap_id);
            for (k, v) in overrides {
                ov.insert_opt(k.clone(), v.clone());
            }
            let ev_ctx = EvalCtx {
                ir: inp.ir,
                snapshot_id: inp.snap_id,
                overlay: Some(&ov),
                post_overlay: None,
                control: Some(inp.control),
                excluded_subjects: None,
            };
            let mut tr = EvalTrace {
                accessed_provenances: BTreeSet::new(),
            };
            let val = eval_expr(&ev_ctx, e, &BTreeMap::new(), &mut tr, 0)
                .map_err(InterpLowerStop::Interrupted)?;
            match val {
                EvalVal::Known(iv) => {
                    scalar_from_value_or_bool(&iv, ty, inp.domain).ok_or_else(|| {
                        InterpLowerStop::Undetermined {
                            code: UndeterminedCode::UnsupportedCoeffRing,
                            limit_info: None,
                            missing_slots: BTreeSet::new(),
                            detail: "branch expression result incompatible with coefficient domain"
                                .to_owned(),
                        }
                    })
                }
                EvalVal::Unknown { missing_slots } => Err(InterpLowerStop::Undetermined {
                    code: UndeterminedCode::UnobservedDependency,
                    limit_info: None,
                    missing_slots,
                    detail: "branch assignment expression depends on unobserved slot".to_owned(),
                }),
            }
        }
    }
}

pub(crate) fn eval_expr_to_scalar(
    inp: &BuildFamilyInput<'_>,
    expr: &TypedExpr,
    env: &BTreeMap<String, EvalVal>,
    ty: &ResolvedType,
) -> Result<ScalarLit, InterpLowerStop> {
    let ev_ctx = EvalCtx {
        ir: inp.ir,
        snapshot_id: inp.snap_id,
        overlay: None,
        post_overlay: None,
        control: Some(inp.control),
        excluded_subjects: None,
    };
    let mut tr = EvalTrace {
        accessed_provenances: BTreeSet::new(),
    };
    match eval_expr(&ev_ctx, expr, env, &mut tr, 0).map_err(InterpLowerStop::Interrupted)? {
        EvalVal::Known(iv) => scalar_from_value_or_bool(&iv, ty, inp.domain).ok_or_else(|| {
            InterpLowerStop::Undetermined {
                code: UndeterminedCode::UnsupportedCoeffRing,
                limit_info: None,
                missing_slots: BTreeSet::new(),
                detail: "allow rule expression incompatible with scalar domain".to_owned(),
            }
        }),
        EvalVal::Unknown { missing_slots } => Err(InterpLowerStop::Undetermined {
            code: UndeterminedCode::UnobservedDependency,
            limit_info: None,
            missing_slots,
            detail: "allow rule expression depends on unobserved slot".to_owned(),
        }),
    }
}

fn eval_ground_where(
    inp: &BuildFamilyInput<'_>,
    where_expr: &TypedExpr,
    overrides: &BTreeMap<(String, String), Option<IrValue>>,
) -> Result<bool, InterpLowerStop> {
    let mut ov = SnapshotOverlay::for_snapshot(inp.snap_id);
    for (k, v) in overrides {
        ov.insert_opt(k.clone(), v.clone());
    }
    let ev_ctx = EvalCtx {
        ir: inp.ir,
        snapshot_id: inp.snap_id,
        overlay: Some(&ov),
        post_overlay: None,
        control: Some(inp.control),
        excluded_subjects: None,
    };
    let mut tr = EvalTrace {
        accessed_provenances: BTreeSet::new(),
    };
    match eval_expr(&ev_ctx, where_expr, &BTreeMap::new(), &mut tr, 0)
        .map_err(InterpLowerStop::Interrupted)?
    {
        EvalVal::Known(IrValue::Bool(b)) => Ok(b),
        EvalVal::Unknown { missing_slots } => Err(InterpLowerStop::Undetermined {
            code: UndeterminedCode::UnobservedDependency,
            limit_info: None,
            missing_slots,
            detail: "branch `where` condition depends on unobserved slot".to_owned(),
        }),
        _ => Err(InterpLowerStop::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            limit_info: None,
            missing_slots: BTreeSet::new(),
            detail: "branch `where` expression did not evaluate to Bool".to_owned(),
        }),
    }
}

fn check_branch_satisfies_targets(
    inp: &BuildFamilyInput<'_>,
    overrides: BTreeMap<(String, String), Option<IrValue>>,
) -> Result<bool, InterpLowerStop> {
    let mut overlay = SnapshotOverlay::for_snapshot(inp.snap_id);
    for (k, v) in overrides {
        overlay.insert_opt(k, v);
    }
    let opts = VerifyEvalOptions {
        snapshot: Some(inp.snap_id.to_owned()),
        targets: inp.target_invs.iter().map(|i| i.qname.clone()).collect(),
        bindings: BTreeMap::new(),
        overlay: Some(overlay),
        excluded_subjects: None,
    };
    let outcomes = evaluate_invariants(inp.ir, &opts, Some(inp.control))
        .map_err(InterpLowerStop::Interrupted)?;
    for o in &outcomes {
        if let InvariantStatus::Undetermined {
            code,
            limit_info,
            missing_slots,
            detail,
            ..
        } = &o.status
        {
            return Err(InterpLowerStop::Undetermined {
                code: *code,
                limit_info: limit_info.clone(),
                missing_slots: missing_slots.clone(),
                detail: detail.clone(),
            });
        }
    }
    Ok(outcomes
        .iter()
        .all(|o| matches!(o.status, InvariantStatus::Established { .. })))
}

pub(crate) fn ir_value_to_scalar(val: &IrValue, domain: &CoeffDomain) -> Option<ScalarLit> {
    match val {
        IrValue::Int(n) => int_to_scalar(n, domain).ok(),
        IrValue::Bool(b) => int_to_scalar(&i64::from(*b).into(), domain).ok(),
        IrValue::Rat(r) => match domain {
            CoeffDomain::Q => ScalarLit::rat(r.num().clone(), r.den().clone()),
            CoeffDomain::Z if *r.den() == BigInt::from(1) => Some(ScalarLit::int(r.num().clone())),
            _ => None,
        },
        IrValue::Fp { value, modulus } => match domain {
            CoeffDomain::Fp(m) if m == modulus => ScalarLit::fp(value.clone(), m.clone()),
            _ => None,
        },
        _ => None,
    }
}

pub(crate) fn scalar_from_value_or_bool(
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
