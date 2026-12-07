//! Stage B-4 `triage` 制約低下ヘルパ（Finding 4 対応）。

use crate::plan_obs_interp_lower::resolve_entity_type_name;
use crate::poly_lower::{
    PolyLowerEnv, formula_to_poly_equations, poly_to_affine_row, scalar_from_typed_ir_value,
};
use archsig_common::control::Control;
use archsig_eval::overlay::SnapshotOverlay;
use archsig_eval::{InvariantStatus, SlotKey, VerifyEvalOptions, evaluate_invariants};
use archsig_ir::model::{FieldState, IrRat, IrSnapshot, IrSubject, IrValue};
use archsig_ir::{
    Finding, FindingKind, IrInvariant, Severity, UndeterminedCode, UnifiedIr, WireJson,
    provenance_to_location,
};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::revision::{RevisionConstraintSpec, RevisionPredicate};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use num_bigint::BigInt;
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct TriageLowerCtx<'a> {
    pub ir: &'a UnifiedIr,
    pub snap_id: &'a str,
    pub snap: &'a IrSnapshot,
    pub selected_invs: &'a [&'a IrInvariant],
    pub coeff_domain: &'a CoeffDomain,
    pub coord_domains: &'a BTreeMap<String, BTreeSet<ScalarLit>>,
    pub field_types: &'a BTreeMap<String, ResolvedType>,
    pub covered_missing_coords: &'a BTreeSet<String>,
    pub control: &'a Control,
}

pub(crate) struct TriageEvalUndetermined {
    pub code: UndeterminedCode,
    pub missing_slots: BTreeSet<SlotKey>,
    pub detail: String,
}

pub(crate) struct LoweredTriageConstraints {
    pub constraints: Vec<RevisionConstraintSpec>,
    pub missing_slots: BTreeSet<SlotKey>,
    pub non_scalar_violations: Vec<Finding>,
    pub stop: Option<TriageEvalUndetermined>,
}

pub(crate) fn entity_matches_qname(subj_tq: &str, target_ent: &str) -> bool {
    target_ent == subj_tq || subj_tq.ends_with(&format!(".{target_ent}"))
}

pub(crate) fn subject_matches_inv(subj: &IrSubject, inv: &IrInvariant) -> bool {
    if inv.entity_params.len() == 1 {
        return resolve_entity_type_name(&inv.entity_params[0].1)
            .is_some_and(|param_tq| entity_matches_qname(&subj.type_qname, param_tq));
    }
    inv.support_fields
        .iter()
        .any(|(ent, _)| entity_matches_qname(&subj.type_qname, ent))
}

fn extract_subject_refs_from_value(
    val: &IrValue,
    snap_id: &str,
    queue: &mut std::collections::VecDeque<String>,
) {
    match val {
        IrValue::SubjectRef { snapshot, subject } if snapshot == snap_id => {
            queue.push_back(subject.clone());
        }
        IrValue::Some(inner) => extract_subject_refs_from_value(inner, snap_id, queue),
        IrValue::Tuple(items) | IrValue::List(items) | IrValue::Set(items) => {
            for item in items {
                extract_subject_refs_from_value(item, snap_id, queue);
            }
        }
        IrValue::Map(entries) => {
            for (k, v) in entries {
                extract_subject_refs_from_value(k, snap_id, queue);
                extract_subject_refs_from_value(v, snap_id, queue);
            }
        }
        IrValue::Ctor { args, .. } => {
            for arg in args {
                extract_subject_refs_from_value(arg, snap_id, queue);
            }
        }
        _ => {}
    }
}

pub(crate) fn collect_reachable_subjects(
    snap: &IrSnapshot,
    root_id: &str,
    overlay: Option<&SnapshotOverlay>,
) -> Vec<String> {
    let mut visited = BTreeSet::new();
    let mut order = Vec::new();
    let mut queue = std::collections::VecDeque::new();
    queue.push_back(root_id.to_owned());
    while let Some(cur_id) = queue.pop_front() {
        if !visited.insert(cur_id.clone()) {
            continue;
        }
        let Some(subj) = snap.subjects.get(&cur_id) else {
            continue;
        };
        order.push(cur_id.clone());
        for child_id in &subj.children {
            if snap.subjects.contains_key(child_id) && !visited.contains(child_id) {
                queue.push_back(child_id.clone());
            }
        }
        for (fname, fstate) in &subj.fields {
            let eff_val = overlay
                .and_then(|ov| ov.overrides.get(&(cur_id.clone(), fname.clone())))
                .or(match fstate {
                    FieldState::Known { value, .. } => Some(value),
                    FieldState::Missing { .. } => None,
                });
            if let Some(v) = eff_val {
                extract_subject_refs_from_value(v, &snap.id, &mut queue);
            }
        }
    }
    order
}

fn field_matches_inv_support(subj: &IrSubject, fname: &str, inv: &IrInvariant) -> bool {
    inv.support_fields
        .iter()
        .any(|(ent, fld)| fld == fname && entity_matches_qname(&subj.type_qname, ent))
}

fn is_coord_in_candidates(lc: &TriageLowerCtx<'_>, subj_id: &str, fname: &str) -> bool {
    lc.ir
        .candidate_family
        .candidates_by_snapshot
        .get(lc.snap_id)
        .is_some_and(|cands| {
            cands
                .iter()
                .any(|c| c.subject == subj_id && c.field == fname)
        })
}

fn collect_violation_locations(
    lc: &TriageLowerCtx<'_>,
    inv: &IrInvariant,
    subj_opt: Option<&IrSubject>,
) -> Vec<archsig_ir::SourceLocation> {
    let mut locs: Vec<_> = provenance_to_location(&lc.snap.provenance)
        .into_iter()
        .collect();
    if let Some(subj) = subj_opt {
        if let Some(sl) = provenance_to_location(&subj.provenance)
            && !locs.contains(&sl)
        {
            locs.push(sl);
        }
    } else {
        for subj in lc.snap.subjects.values() {
            if inv
                .support_fields
                .iter()
                .any(|(ent, _)| entity_matches_qname(&subj.type_qname, ent))
                && let Some(sl) = provenance_to_location(&subj.provenance)
                && !locs.contains(&sl)
            {
                locs.push(sl);
            }
        }
    }
    locs
}

fn push_non_scalar_violation(
    lc: &TriageLowerCtx<'_>,
    inv: &IrInvariant,
    subj_opt: Option<&IrSubject>,
    non_scalar_violations: &mut Vec<Finding>,
) {
    let suffix = subj_opt.map(|s| format!(".{}", s.id)).unwrap_or_default();
    non_scalar_violations.push(Finding {
        id: format!("triage.non_scalar_violation.{}{}", inv.qname, suffix),
        kind: FindingKind::Conflict,
        severity: Severity::Blocking,
        code: "non_scalar_invariant_violation".to_owned(),
        title: format!(
            "invariant `{}` violated on non-scalar snapshot state",
            inv.qname
        ),
        detail: WireJson::obj([("invariant", WireJson::Str(inv.qname.clone()))]),
        locations: collect_violation_locations(lc, inv, subj_opt),
    });
}

fn record_uncovered_missing_slots(
    lc: &TriageLowerCtx<'_>,
    ms: &BTreeSet<SlotKey>,
    missing_slots: &mut BTreeSet<SlotKey>,
) {
    for slot in ms {
        let coord = format!("{}.{}", slot.1, slot.2);
        if !lc.covered_missing_coords.contains(&coord) {
            missing_slots.insert(slot.clone());
        }
    }
}

fn eval_and_record_non_scalar_or_missing(
    lc: &TriageLowerCtx<'_>,
    inv: &IrInvariant,
    bindings: BTreeMap<String, (String, String)>,
    subj_opt: Option<&IrSubject>,
    non_scalar_violations: &mut Vec<Finding>,
    missing_slots: &mut BTreeSet<SlotKey>,
) -> archsig_eval::EvalResult<Result<Option<InvariantStatus>, TriageEvalUndetermined>> {
    let opts = VerifyEvalOptions {
        snapshot: Some(lc.snap_id.to_owned()),
        targets: vec![inv.qname.clone()],
        bindings,
        overlay: None,
    };
    let outcomes = evaluate_invariants(lc.ir, &opts, Some(lc.control))?;
    let Some(first) = outcomes.into_iter().next() else {
        return Ok(Ok(None));
    };
    match &first.status {
        InvariantStatus::Established { .. } => {}
        InvariantStatus::Refuted { .. } => {
            push_non_scalar_violation(lc, inv, subj_opt, non_scalar_violations);
        }
        InvariantStatus::Undetermined {
            code,
            missing_slots: ms,
            detail,
            ..
        } => {
            if *code == UndeterminedCode::UnobservedDependency || !ms.is_empty() {
                record_uncovered_missing_slots(lc, ms, missing_slots);
            } else {
                return Ok(Err(TriageEvalUndetermined {
                    code: *code,
                    missing_slots: ms.clone(),
                    detail: detail.clone(),
                }));
            }
        }
    }
    Ok(Ok(Some(first.status)))
}

struct AllowedTupleEnumResult {
    valid_tuples: Vec<Vec<ScalarLit>>,
    hit_missing: bool,
}

fn enumerate_allowed_tuples(
    lc: &TriageLowerCtx<'_>,
    inv: &IrInvariant,
    related_coords: &[(String, String, String)],
    bindings: &BTreeMap<String, (String, String)>,
    pin_non_candidate_known: bool,
    missing_slots: &mut BTreeSet<SlotKey>,
) -> archsig_eval::EvalResult<Result<AllowedTupleEnumResult, TriageEvalUndetermined>> {
    let mut per_coord_vals: Vec<Vec<ScalarLit>> = Vec::with_capacity(related_coords.len());
    let mut prod = 1usize;
    for (name, subj_id, fname) in related_coords {
        let vals: Vec<ScalarLit> = if pin_non_candidate_known
            && !is_coord_in_candidates(lc, subj_id, fname)
            && let Some(subj) = lc.snap.subjects.get(subj_id)
            && let Some(FieldState::Known { value, ty, .. }) = subj.fields.get(fname)
            && let Some(known_lit) = scalar_from_value_or_bool(value, ty, lc.coeff_domain)
        {
            vec![known_lit]
        } else {
            lc.coord_domains
                .get(name)
                .map(|s| s.iter().cloned().collect())
                .unwrap_or_default()
        };
        prod = prod.saturating_mul(vals.len().max(1));
        if prod > lc.ir.limits.max_enum_points {
            return Ok(Err(TriageEvalUndetermined {
                code: UndeterminedCode::ResourceLimitExceeded,
                missing_slots: BTreeSet::new(),
                detail: format!(
                    "triage finite constraint enumeration exceeds max_enum_points ({})",
                    lc.ir.limits.max_enum_points
                ),
            }));
        }
        per_coord_vals.push(vals);
    }

    let mut tuples: Vec<Vec<ScalarLit>> = vec![Vec::new()];
    for vals in &per_coord_vals {
        let mut next = Vec::with_capacity(tuples.len().saturating_mul(vals.len().max(1)));
        for base in &tuples {
            for v in vals {
                let mut row = base.clone();
                row.push(v.clone());
                next.push(row);
            }
        }
        tuples = next;
    }

    let mut valid_tuples = Vec::new();
    let mut hit_missing = false;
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
            bindings: bindings.clone(),
            overlay: Some(overlay),
        };
        let outcomes = evaluate_invariants(lc.ir, &opts, Some(lc.control))?;
        if let Some(first) = outcomes.first() {
            match &first.status {
                InvariantStatus::Established { .. } => valid_tuples.push(tup),
                InvariantStatus::Refuted { .. } => {}
                InvariantStatus::Undetermined {
                    code,
                    missing_slots: ms,
                    detail,
                    ..
                } => {
                    if *code == UndeterminedCode::UnobservedDependency || !ms.is_empty() {
                        hit_missing = true;
                        record_uncovered_missing_slots(lc, ms, missing_slots);
                        valid_tuples.push(tup);
                    } else {
                        return Ok(Err(TriageEvalUndetermined {
                            code: *code,
                            missing_slots: ms.clone(),
                            detail: detail.clone(),
                        }));
                    }
                }
            }
        }
    }

    Ok(Ok(AllowedTupleEnumResult {
        valid_tuples,
        hit_missing,
    }))
}

struct MissingBranchInput<'a> {
    inv: &'a IrInvariant,
    related_coords: &'a [(String, String, String)],
    bindings: BTreeMap<String, (String, String)>,
    subj_opt: Option<&'a IrSubject>,
    spec_id: String,
}

fn lower_missing_branch(
    lc: &TriageLowerCtx<'_>,
    inp: MissingBranchInput<'_>,
    constraints: &mut Vec<RevisionConstraintSpec>,
    non_scalar_violations: &mut Vec<Finding>,
    missing_slots: &mut BTreeSet<SlotKey>,
) -> archsig_eval::EvalResult<Option<TriageEvalUndetermined>> {
    let MissingBranchInput {
        inv,
        related_coords,
        bindings,
        subj_opt,
        spec_id,
    } = inp;
    let has_candidate = related_coords
        .iter()
        .any(|(_, s, f)| is_coord_in_candidates(lc, s, f));
    if !has_candidate || related_coords.is_empty() {
        if let Err(stop) = eval_and_record_non_scalar_or_missing(
            lc,
            inv,
            bindings,
            subj_opt,
            non_scalar_violations,
            missing_slots,
        )? {
            return Ok(Some(stop));
        }
        return Ok(None);
    }

    let enum_res =
        match enumerate_allowed_tuples(lc, inv, related_coords, &bindings, true, missing_slots)? {
            Ok(r) => r,
            Err(stop) => return Ok(Some(stop)),
        };
    if enum_res.valid_tuples.is_empty() && !enum_res.hit_missing {
        push_non_scalar_violation(lc, inv, subj_opt, non_scalar_violations);
    }
    let support_names: Vec<String> = related_coords.iter().map(|(c, _, _)| c.clone()).collect();
    constraints.push(RevisionConstraintSpec {
        id: spec_id,
        support: support_names.clone(),
        predicate: RevisionPredicate::AllowedTuples {
            coords: support_names,
            tuples: enum_res.valid_tuples,
        },
    });
    Ok(None)
}

pub(crate) fn lower_triage_constraints(
    lc: &TriageLowerCtx<'_>,
) -> archsig_eval::EvalResult<LoweredTriageConstraints> {
    let mut constraints = Vec::new();
    let mut missing_slots = BTreeSet::new();
    let mut non_scalar_violations = Vec::new();

    for inv in lc.selected_invs {
        if !inv.scalar_params.is_empty() {
            return Ok(LoweredTriageConstraints {
                constraints,
                missing_slots,
                non_scalar_violations,
                stop: Some(TriageEvalUndetermined {
                    code: UndeterminedCode::FiniteEnumerationOutOfScope,
                    missing_slots: BTreeSet::new(),
                    detail: format!(
                        "triage target `{}` has free scalar parameters requiring finite bounds",
                        inv.qname
                    ),
                }),
            });
        }

        if inv.entity_params.len() == 1 {
            let param_name = &inv.entity_params[0].0;
            let mut matched_any = false;
            for (subj_id, subj) in &lc.snap.subjects {
                if !subject_matches_inv(subj, inv) {
                    continue;
                }
                matched_any = true;
                let reachable_ids = collect_reachable_subjects(lc.snap, subj_id, None);
                let mut seen_coords = BTreeSet::new();
                let mut subj_related_coords = Vec::new();
                let mut subj_has_uncovered_missing = false;
                for rid in &reachable_ids {
                    let Some(rsubj) = lc.snap.subjects.get(rid) else {
                        continue;
                    };
                    for (fname, fstate) in &rsubj.fields {
                        if !field_matches_inv_support(rsubj, fname, inv) {
                            continue;
                        }
                        let coord = format!("{rid}.{fname}");
                        if matches!(fstate, FieldState::Missing { .. })
                            && !lc.covered_missing_coords.contains(&coord)
                        {
                            subj_has_uncovered_missing = true;
                        }
                        if lc.coord_domains.contains_key(&coord)
                            && seen_coords.insert(coord.clone())
                        {
                            subj_related_coords.push((coord, rid.clone(), fname.clone()));
                        }
                    }
                }
                let bindings = BTreeMap::from([(
                    param_name.clone(),
                    (lc.snap_id.to_owned(), subj_id.clone()),
                )]);

                if subj_has_uncovered_missing {
                    if let Some(stop) = lower_missing_branch(
                        lc,
                        MissingBranchInput {
                            inv,
                            related_coords: &subj_related_coords,
                            bindings,
                            subj_opt: Some(subj),
                            spec_id: format!("inv:{}:{subj_id}", inv.qname),
                        },
                        &mut constraints,
                        &mut non_scalar_violations,
                        &mut missing_slots,
                    )? {
                        return Ok(LoweredTriageConstraints {
                            constraints,
                            missing_slots,
                            non_scalar_violations,
                            stop: Some(stop),
                        });
                    }
                    continue;
                }

                if subj_related_coords.is_empty() {
                    if let Err(stop) = eval_and_record_non_scalar_or_missing(
                        lc,
                        inv,
                        bindings,
                        Some(subj),
                        &mut non_scalar_violations,
                        &mut missing_slots,
                    )? {
                        return Ok(LoweredTriageConstraints {
                            constraints,
                            missing_slots,
                            non_scalar_violations,
                            stop: Some(stop),
                        });
                    }
                    continue;
                }

                if let Some(lin_con) = try_lower_homogeneous_linear_for_subject(lc, inv, subj) {
                    constraints.extend(lin_con);
                    continue;
                }

                let enum_res = match enumerate_allowed_tuples(
                    lc,
                    inv,
                    &subj_related_coords,
                    &bindings,
                    false,
                    &mut missing_slots,
                )? {
                    Ok(r) => r,
                    Err(stop) => {
                        return Ok(LoweredTriageConstraints {
                            constraints,
                            missing_slots,
                            non_scalar_violations,
                            stop: Some(stop),
                        });
                    }
                };
                let support_names: Vec<String> = subj_related_coords
                    .iter()
                    .map(|(c, _, _)| c.clone())
                    .collect();
                constraints.push(RevisionConstraintSpec {
                    id: format!("inv:{}:{subj_id}", inv.qname),
                    support: support_names.clone(),
                    predicate: RevisionPredicate::AllowedTuples {
                        coords: support_names,
                        tuples: enum_res.valid_tuples,
                    },
                });
            }
            if !matched_any
                && let Err(stop) = eval_and_record_non_scalar_or_missing(
                    lc,
                    inv,
                    BTreeMap::new(),
                    None,
                    &mut non_scalar_violations,
                    &mut missing_slots,
                )?
            {
                return Ok(LoweredTriageConstraints {
                    constraints,
                    missing_slots,
                    non_scalar_violations,
                    stop: Some(stop),
                });
            }
            continue;
        }

        let mut related_coords = Vec::new();
        let mut has_inv_missing = false;
        for (subj_id, subj) in &lc.snap.subjects {
            for (fname, fstate) in &subj.fields {
                if !field_matches_inv_support(subj, fname, inv) {
                    continue;
                }
                let coord = format!("{subj_id}.{fname}");
                if matches!(fstate, FieldState::Missing { .. })
                    && !lc.covered_missing_coords.contains(&coord)
                {
                    has_inv_missing = true;
                }
                if lc.coord_domains.contains_key(&coord) {
                    related_coords.push((coord, subj_id.clone(), fname.clone()));
                }
            }
        }
        if has_inv_missing {
            if let Some(stop) = lower_missing_branch(
                lc,
                MissingBranchInput {
                    inv,
                    related_coords: &related_coords,
                    bindings: BTreeMap::new(),
                    subj_opt: None,
                    spec_id: format!("inv:{}", inv.qname),
                },
                &mut constraints,
                &mut non_scalar_violations,
                &mut missing_slots,
            )? {
                return Ok(LoweredTriageConstraints {
                    constraints,
                    missing_slots,
                    non_scalar_violations,
                    stop: Some(stop),
                });
            }
            continue;
        }
        if related_coords.is_empty() {
            if let Err(stop) = eval_and_record_non_scalar_or_missing(
                lc,
                inv,
                BTreeMap::new(),
                None,
                &mut non_scalar_violations,
                &mut missing_slots,
            )? {
                return Ok(LoweredTriageConstraints {
                    constraints,
                    missing_slots,
                    non_scalar_violations,
                    stop: Some(stop),
                });
            }
            continue;
        }

        let enum_res = match enumerate_allowed_tuples(
            lc,
            inv,
            &related_coords,
            &BTreeMap::new(),
            false,
            &mut missing_slots,
        )? {
            Ok(r) => r,
            Err(stop) => {
                return Ok(LoweredTriageConstraints {
                    constraints,
                    missing_slots,
                    non_scalar_violations,
                    stop: Some(stop),
                });
            }
        };
        let support_names: Vec<String> = related_coords.iter().map(|(c, _, _)| c.clone()).collect();
        constraints.push(RevisionConstraintSpec {
            id: format!("inv:{}", inv.qname),
            support: support_names.clone(),
            predicate: RevisionPredicate::AllowedTuples {
                coords: support_names,
                tuples: enum_res.valid_tuples,
            },
        });
    }

    Ok(LoweredTriageConstraints {
        constraints,
        missing_slots,
        non_scalar_violations,
        stop: None,
    })
}

fn try_lower_homogeneous_linear_for_subject(
    lc: &TriageLowerCtx<'_>,
    inv: &IrInvariant,
    subj: &IrSubject,
) -> Option<Vec<RevisionConstraintSpec>> {
    if inv.raw_ast.when_expr.is_some()
        || inv.entity_params.len() != 1
        || inv
            .support_fields
            .iter()
            .any(|(ent, _)| !entity_matches_qname(&subj.type_qname, ent))
    {
        return None;
    }
    let (param_name, _) = &inv.entity_params[0];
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
                id: format!("lin:{}:{}:{idx}", inv.qname, subj.id),
                support,
                predicate: RevisionPredicate::LinearZero { terms },
            });
        }
    }
    Some(out)
}

pub(crate) fn is_scalar_coord_ty(ty: &ResolvedType) -> bool {
    matches!(
        ty,
        ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_) | ResolvedType::Bool
    )
}

pub(crate) fn scalar_from_value_or_bool(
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

pub(crate) fn ir_rat_to_cost_lit(rat: &IrRat, _domain: &CoeffDomain) -> Option<ScalarLit> {
    ScalarLit::rat(rat.num.clone(), rat.den.clone())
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
        (ScalarLit::Q { num, .. }, ResolvedType::Bool) => IrValue::Bool(!num.is_zero()),
        (ScalarLit::Fp { value, .. }, ResolvedType::Bool) => IrValue::Bool(!value.is_zero()),
        (ScalarLit::Z(n), _) => IrValue::Int(n.clone()),
        (ScalarLit::Q { num, den }, _) => IrValue::Rat(IrRat::new(num.clone(), den.clone())),
        (ScalarLit::Fp { value, modulus }, _) => IrValue::Fp {
            value: BigInt::from(value.clone()),
            modulus: modulus.clone(),
        },
    }
}
