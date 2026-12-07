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

#[derive(Default)]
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

#[derive(Default)]
struct InvQuantInfo {
    has_quant: bool,
    quant_ents: BTreeSet<String>,
    ast_fields: BTreeSet<String>,
}

fn push_type_expr_ent(te: &archsig_lang::ast::types::TypeExpr, ents: &mut BTreeSet<String>) {
    use archsig_lang::ast::types::TypeExprKind;
    match &te.kind {
        TypeExprKind::Named(tr)
        | TypeExprKind::Ref(tr)
        | TypeExprKind::Owned { target: tr, .. } => {
            ents.insert(tr.segments.join("."));
        }
        TypeExprKind::Tuple(ts) | TypeExprKind::Fn { params: ts, .. } => {
            for t in ts {
                push_type_expr_ent(t, ents);
            }
        }
        TypeExprKind::List(t) | TypeExprKind::Set(t) | TypeExprKind::Option(t) => {
            push_type_expr_ent(t, ents);
        }
        TypeExprKind::Map(k, v) => {
            push_type_expr_ent(k, ents);
            push_type_expr_ent(v, ents);
        }
        TypeExprKind::Primitive(_) => {}
    }
}

fn visit_expr_quant(
    ir: &UnifiedIr,
    module_name: &str,
    expr: &archsig_lang::ast::expr::Expr,
    visited_views: &mut BTreeSet<String>,
    info: &mut InvQuantInfo,
) {
    use archsig_lang::ast::expr::{ExprKind, QuantDomain};
    match &expr.kind {
        ExprKind::Unit
        | ExprKind::Bool(_)
        | ExprKind::String(_)
        | ExprKind::Int(_)
        | ExprKind::Rat { .. }
        | ExprKind::Fp(_)
        | ExprKind::None
        | ExprKind::Var(_)
        | ExprKind::Ctor(_)
        | ExprKind::QualDecl(_) => {}
        ExprKind::OwnedAll { target, owner } => {
            info.quant_ents.insert(target.segments.join("."));
            visit_expr_quant(ir, module_name, owner, visited_views, info);
        }
        ExprKind::FieldAccess { target, field, .. } => {
            info.ast_fields.insert(field.clone());
            visit_expr_quant(ir, module_name, target, visited_views, info);
        }
        ExprKind::Some(x)
        | ExprKind::Annotated { expr: x, .. }
        | ExprKind::Count(x)
        | ExprKind::Sum(x)
        | ExprKind::Rem { expr: x, .. }
        | ExprKind::TupleIndex { target: x, .. }
        | ExprKind::Pow { base: x, .. }
        | ExprKind::Unary { expr: x, .. } => {
            visit_expr_quant(ir, module_name, x, visited_views, info);
        }
        ExprKind::Tuple(xs) | ExprKind::ListLit(xs) | ExprKind::SetLit(xs) => {
            for x in xs {
                visit_expr_quant(ir, module_name, x, visited_views, info);
            }
        }
        ExprKind::ListComp {
            elem, iter, filter, ..
        }
        | ExprKind::SetComp {
            elem, iter, filter, ..
        } => {
            visit_expr_quant(ir, module_name, elem, visited_views, info);
            visit_expr_quant(ir, module_name, iter, visited_views, info);
            if let Some(f) = filter {
                visit_expr_quant(ir, module_name, f, visited_views, info);
            }
        }
        ExprKind::Call { callee, args } => {
            let mut try_view = |cand: &str| {
                if let Some(v) = ir.visibility_cover.views.get(cand)
                    && visited_views.insert(v.qname.clone())
                {
                    visit_expr_quant(ir, &v.module, &v.raw_ast.body, visited_views, info);
                }
            };
            match &callee.kind {
                ExprKind::Var(name) => {
                    try_view(&format!("{module_name}.{name}"));
                    try_view(name);
                }
                ExprKind::QualDecl(dr) => {
                    try_view(&format!(
                        "{}.{}",
                        dr.module.as_deref().unwrap_or(module_name),
                        dr.name
                    ));
                }
                _ => {}
            }
            visit_expr_quant(ir, module_name, callee, visited_views, info);
            for a in args {
                visit_expr_quant(ir, module_name, a, visited_views, info);
            }
        }
        ExprKind::Index {
            target: a,
            index: b,
        }
        | ExprKind::Binary { lhs: a, rhs: b, .. }
        | ExprKind::Let {
            value: a, body: b, ..
        } => {
            visit_expr_quant(ir, module_name, a, visited_views, info);
            visit_expr_quant(ir, module_name, b, visited_views, info);
        }
        ExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            visit_expr_quant(ir, module_name, cond, visited_views, info);
            visit_expr_quant(ir, module_name, then_branch, visited_views, info);
            visit_expr_quant(ir, module_name, else_branch, visited_views, info);
        }
        ExprKind::Match { scrutinee, arms } => {
            visit_expr_quant(ir, module_name, scrutinee, visited_views, info);
            for arm in arms {
                visit_expr_quant(ir, module_name, &arm.body, visited_views, info);
            }
        }
        ExprKind::Quant { domain, body, .. } => {
            info.has_quant = true;
            match domain {
                QuantDomain::Type(te) => push_type_expr_ent(te, &mut info.quant_ents),
                QuantDomain::Collection(col) => {
                    visit_expr_quant(ir, module_name, col, visited_views, info);
                }
            }
            visit_expr_quant(ir, module_name, body, visited_views, info);
        }
    }
}

fn scan_inv_quant_info(ir: &UnifiedIr, inv: &IrInvariant) -> InvQuantInfo {
    let mut visited = BTreeSet::new();
    let mut info = InvQuantInfo::default();
    visit_expr_quant(ir, &inv.module, &inv.raw_ast.body, &mut visited, &mut info);
    if let Some(w) = &inv.raw_ast.when_expr {
        visit_expr_quant(ir, &inv.module, w, &mut visited, &mut info);
    }
    info
}

pub(crate) fn inv_has_quantifier(ir: &UnifiedIr, inv: &IrInvariant) -> bool {
    scan_inv_quant_info(ir, inv).has_quant
}

pub(crate) fn effective_support_fields(
    ir: &UnifiedIr,
    snap: &IrSnapshot,
    inv: &IrInvariant,
) -> BTreeSet<(String, String)> {
    let mut out = inv.support_fields.clone();
    let info = scan_inv_quant_info(ir, inv);
    if !info.has_quant && info.quant_ents.is_empty() {
        return out;
    }
    for s in snap.subjects.values() {
        if info
            .quant_ents
            .iter()
            .any(|ent| entity_matches_qname(&s.type_qname, ent))
        {
            for fname in s.fields.keys() {
                if info.ast_fields.contains(fname) {
                    out.insert((s.type_qname.clone(), fname.clone()));
                }
            }
        }
    }
    out
}

pub(crate) fn collect_subjects_for_1param_inv(
    ir: &UnifiedIr,
    snap: &IrSnapshot,
    root_id: &str,
    support_fields: &BTreeSet<(String, String)>,
    has_quant: bool,
    overlay: Option<&SnapshotOverlay>,
) -> Vec<String> {
    let _ = ir;
    let mut order = collect_reachable_subjects(snap, root_id, overlay);
    let mut seen: BTreeSet<String> = order.iter().cloned().collect();
    if has_quant {
        for (sid, s) in &snap.subjects {
            if support_fields
                .iter()
                .any(|(ent, _)| entity_matches_qname(&s.type_qname, ent))
                && seen.insert(sid.clone())
            {
                order.push(sid.clone());
            }
        }
        return order;
    }
    let root_tq = snap.subjects.get(root_id).map(|s| s.type_qname.as_str());
    let mut missing_ents = BTreeSet::new();
    for (ent, _) in support_fields {
        if root_tq.is_some_and(|rtq| entity_matches_qname(rtq, ent)) {
            continue;
        }
        let already_reached = order.iter().any(|rid| {
            snap.subjects
                .get(rid)
                .is_some_and(|rs| entity_matches_qname(&rs.type_qname, ent))
        });
        if !already_reached {
            missing_ents.insert(ent.as_str());
        }
    }
    if !missing_ents.is_empty() {
        for (sid, s) in &snap.subjects {
            if missing_ents
                .iter()
                .any(|ent| entity_matches_qname(&s.type_qname, ent))
                && seen.insert(sid.clone())
            {
                order.push(sid.clone());
            }
        }
    }
    order
}

pub(crate) fn field_matches_support_set(
    subj: &IrSubject,
    fname: &str,
    support_fields: &BTreeSet<(String, String)>,
) -> bool {
    support_fields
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

fn push_allowed_tuples(
    constraints: &mut Vec<RevisionConstraintSpec>,
    spec_id: String,
    related_coords: &[(String, String, String)],
    valid_tuples: Vec<Vec<ScalarLit>>,
) {
    let support_names: Vec<String> = related_coords.iter().map(|(c, _, _)| c.clone()).collect();
    constraints.push(RevisionConstraintSpec {
        id: spec_id,
        support: support_names.clone(),
        predicate: RevisionPredicate::AllowedTuples {
            coords: support_names,
            tuples: valid_tuples,
        },
    });
}

struct MissingBranchInput<'a> {
    inv: &'a IrInvariant,
    related_coords: &'a [(String, String, String)],
    bindings: BTreeMap<String, (String, String)>,
    subj_opt: Option<&'a IrSubject>,
    spec_id: String,
    has_uncovered_missing: bool,
}

fn lower_target_constraints(
    lc: &TriageLowerCtx<'_>,
    inp: MissingBranchInput<'_>,
    out: &mut LoweredTriageConstraints,
) -> archsig_eval::EvalResult<Option<TriageEvalUndetermined>> {
    let MissingBranchInput {
        inv,
        related_coords,
        bindings,
        subj_opt,
        spec_id,
        has_uncovered_missing,
    } = inp;
    if has_uncovered_missing {
        let has_cand = related_coords
            .iter()
            .any(|(_, s, f)| is_coord_in_candidates(lc, s, f));
        if !has_cand || related_coords.is_empty() {
            if let Err(stop) = eval_and_record_non_scalar_or_missing(
                lc,
                inv,
                bindings,
                subj_opt,
                &mut out.non_scalar_violations,
                &mut out.missing_slots,
            )? {
                return Ok(Some(stop));
            }
            return Ok(None);
        }
        let enum_res = match enumerate_allowed_tuples(
            lc,
            inv,
            related_coords,
            &bindings,
            true,
            &mut out.missing_slots,
        )? {
            Ok(r) => r,
            Err(stop) => return Ok(Some(stop)),
        };
        if enum_res.valid_tuples.is_empty() && !enum_res.hit_missing {
            push_non_scalar_violation(lc, inv, subj_opt, &mut out.non_scalar_violations);
        }
        push_allowed_tuples(
            &mut out.constraints,
            spec_id,
            related_coords,
            enum_res.valid_tuples,
        );
        return Ok(None);
    }

    if related_coords.is_empty() {
        if let Err(stop) = eval_and_record_non_scalar_or_missing(
            lc,
            inv,
            bindings,
            subj_opt,
            &mut out.non_scalar_violations,
            &mut out.missing_slots,
        )? {
            return Ok(Some(stop));
        }
        return Ok(None);
    }

    if let Some(subj) = subj_opt
        && let Some(lin_con) = try_lower_homogeneous_linear_for_subject(lc, inv, subj)
    {
        out.constraints.extend(lin_con);
        return Ok(None);
    }

    let enum_res = match enumerate_allowed_tuples(
        lc,
        inv,
        related_coords,
        &bindings,
        false,
        &mut out.missing_slots,
    )? {
        Ok(r) => r,
        Err(stop) => return Ok(Some(stop)),
    };
    push_allowed_tuples(
        &mut out.constraints,
        spec_id,
        related_coords,
        enum_res.valid_tuples,
    );
    Ok(None)
}

pub(crate) fn lower_triage_constraints(
    lc: &TriageLowerCtx<'_>,
) -> archsig_eval::EvalResult<LoweredTriageConstraints> {
    let mut out = LoweredTriageConstraints::default();

    for inv in lc.selected_invs {
        if !inv.scalar_params.is_empty() {
            out.stop = Some(TriageEvalUndetermined {
                code: UndeterminedCode::FiniteEnumerationOutOfScope,
                missing_slots: BTreeSet::new(),
                detail: format!(
                    "triage target `{}` has free scalar parameters requiring finite bounds",
                    inv.qname
                ),
            });
            return Ok(out);
        }

        let eff_support = effective_support_fields(lc.ir, lc.snap, inv);
        let has_quant = inv_has_quantifier(lc.ir, inv);
        if inv.entity_params.len() == 1 {
            let param_name = &inv.entity_params[0].0;
            let mut matched_any = false;
            for (subj_id, subj) in &lc.snap.subjects {
                if !subject_matches_inv(subj, inv) {
                    continue;
                }
                matched_any = true;
                let reachable_ids = collect_subjects_for_1param_inv(
                    lc.ir,
                    lc.snap,
                    subj_id,
                    &eff_support,
                    has_quant,
                    None,
                );
                let mut seen_coords = BTreeSet::new();
                let mut subj_related_coords = Vec::new();
                let mut subj_has_uncovered_missing = false;
                for rid in &reachable_ids {
                    let Some(rsubj) = lc.snap.subjects.get(rid) else {
                        continue;
                    };
                    for (fname, fstate) in &rsubj.fields {
                        if !field_matches_support_set(rsubj, fname, &eff_support) {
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
                if let Some(stop) = lower_target_constraints(
                    lc,
                    MissingBranchInput {
                        inv,
                        related_coords: &subj_related_coords,
                        bindings,
                        subj_opt: Some(subj),
                        spec_id: format!("inv:{}:{subj_id}", inv.qname),
                        has_uncovered_missing: subj_has_uncovered_missing,
                    },
                    &mut out,
                )? {
                    out.stop = Some(stop);
                    return Ok(out);
                }
            }
            if !matched_any
                && let Err(stop) = eval_and_record_non_scalar_or_missing(
                    lc,
                    inv,
                    BTreeMap::new(),
                    None,
                    &mut out.non_scalar_violations,
                    &mut out.missing_slots,
                )?
            {
                out.stop = Some(stop);
                return Ok(out);
            }
            continue;
        }

        let mut related_coords = Vec::new();
        let mut has_inv_missing = false;
        for (subj_id, subj) in &lc.snap.subjects {
            for (fname, fstate) in &subj.fields {
                if !field_matches_support_set(subj, fname, &eff_support) {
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
        if let Some(stop) = lower_target_constraints(
            lc,
            MissingBranchInput {
                inv,
                related_coords: &related_coords,
                bindings: BTreeMap::new(),
                subj_opt: None,
                spec_id: format!("inv:{}", inv.qname),
                has_uncovered_missing: has_inv_missing,
            },
            &mut out,
        )? {
            out.stop = Some(stop);
            return Ok(out);
        }
    }

    Ok(out)
}

fn try_lower_homogeneous_linear_for_subject(
    lc: &TriageLowerCtx<'_>,
    inv: &IrInvariant,
    subj: &IrSubject,
) -> Option<Vec<RevisionConstraintSpec>> {
    if inv.raw_ast.when_expr.is_some()
        || inv.entity_params.len() != 1
        || inv_has_quantifier(lc.ir, inv)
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
