//! Stage B-4 `diff` 制約低下・SNF 構築ヘルパ（Finding 5・6 対応）。

use crate::inv_subject_collect::{SubjectCollectCtx, collect_subjects_for_1param_inv};
use crate::inv_support::{
    DepAnalysisMode, InvSupportInfo, analyze_invariant_support, entity_matches_qname,
    field_matches_support_set, subject_matches_inv,
};
use crate::poly_lower::{PolyLowerEnv, formula_to_poly_equations, poly_to_affine_row};
use crate::snapshot_ref_graph::SnapshotRefGraph;
use crate::triage::scalar_to_ir_value;
use archsig_eval::overlay::SnapshotOverlay;
use archsig_eval::{InvariantStatus, SlotKey, VerifyEvalOptions, evaluate_invariants};
use archsig_ir::model::{FieldState, IrSnapshot, IrValue};
use archsig_ir::{IrInvariant, ResourceLimitInfo, UndeterminedCode, UnifiedIr};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::revision::{RevisionConstraintSpec, RevisionPredicate, SnfRevisionSpec};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct SnfBuildInput<'a> {
    pub ir: &'a UnifiedIr,
    pub base_id: &'a str,
    pub after_eval_snap: &'a str,
    pub base_snap: &'a IrSnapshot,
    pub after_snap_opt: Option<&'a IrSnapshot>,
    pub after_overlay_opt: Option<&'a SnapshotOverlay>,
    pub after_has_refuted: bool,
    pub invs: &'a [&'a IrInvariant],
    pub domain: &'a CoeffDomain,
    pub var_names: &'a [String],
    pub coord_domains: &'a BTreeMap<String, BTreeSet<ScalarLit>>,
    pub field_types: &'a BTreeMap<String, ResolvedType>,
    pub force_snf_reuse: bool,
    pub control: &'a archsig_common::control::Control,
    pub dep_mode: DepAnalysisMode,
}

pub(crate) struct BuiltSnf {
    pub shared_constraints: Vec<RevisionConstraintSpec>,
    pub before_extra_constraints: Vec<RevisionConstraintSpec>,
    pub after_extra_constraints: Vec<RevisionConstraintSpec>,
    pub snf_spec: Option<SnfRevisionSpec>,
    pub stop: Option<(
        UndeterminedCode,
        Option<ResourceLimitInfo>,
        BTreeSet<SlotKey>,
        String,
    )>,
}

#[derive(Clone)]
struct LoweredLinearRows {
    rows: Vec<(Vec<ScalarLit>, ScalarLit, String)>,
    fully_linear_invs: BTreeSet<String>,
}

fn lower_linear_rows_for_snap(
    inp: &SnfBuildInput<'_>,
    snap: &IrSnapshot,
    snap_id: &str,
    inv_infos: &BTreeMap<String, InvSupportInfo>,
) -> LoweredLinearRows {
    let mut rows = Vec::new();
    let mut fully_linear_invs = BTreeSet::new();

    for inv in inp.invs {
        let info = inv_infos.get(&inv.qname);
        if inp.dep_mode == DepAnalysisMode::NaiveOracle
            || inv.when_expr.is_some()
            || !inv.scalar_params.is_empty()
            || inv.entity_params.len() != 1
            || info.is_some_and(|i| i.has_quant)
        {
            continue;
        }
        let support_fields = info.map_or(&inv.support_fields, |i| &i.support_fields);
        let (pname, _) = &inv.entity_params[0];
        let mut matched_any = false;
        let mut all_homog_linear = true;

        for subj in snap.subjects.values() {
            if !subject_matches_inv(subj, inv) {
                continue;
            }
            matched_any = true;
            if support_fields
                .iter()
                .any(|(ent, _)| !entity_matches_qname(&subj.type_qname, ent))
            {
                all_homog_linear = false;
                continue;
            }
            let mut field_vars = BTreeMap::new();
            let mut all_fields_in_vars = true;
            for (ent, fname) in support_fields {
                if entity_matches_qname(&subj.type_qname, ent) {
                    let coord = format!("{}.{fname}", subj.id);
                    if inp.var_names.contains(&coord) {
                        field_vars
                            .insert((pname.clone(), fname.clone()), PolyExpr::StateVar(coord));
                    } else {
                        all_fields_in_vars = false;
                    }
                }
            }
            if !all_fields_in_vars {
                all_homog_linear = false;
                continue;
            }
            let mut ep = BTreeSet::new();
            ep.insert(pname.clone());
            let env = PolyLowerEnv {
                ir: inp.ir,
                snapshot_id: Some(snap_id),
                module_name: &inv.module,
                domain: inp.domain.clone(),
                var_polys: BTreeMap::new(),
                entity_params: ep,
                field_vars,
                post_field_vars: BTreeMap::new(),
                arg_vars: BTreeMap::new(),
            };
            match formula_to_poly_equations(&inv.body, &env) {
                Ok(polys) if !polys.is_empty() => {
                    for (idx, poly) in polys.iter().enumerate() {
                        if let Ok((coeffs, rhs)) =
                            poly_to_affine_row(poly, inp.var_names, inp.domain)
                        {
                            if !is_scalar_zero(&rhs) {
                                all_homog_linear = false;
                            }
                            rows.push((coeffs, rhs, format!("{}:{}:{idx}", inv.qname, subj.id)));
                        } else {
                            all_homog_linear = false;
                        }
                    }
                }
                _ => {
                    all_homog_linear = false;
                }
            }
        }
        if matched_any && all_homog_linear {
            fully_linear_invs.insert(inv.qname.clone());
        }
    }
    LoweredLinearRows {
        rows,
        fully_linear_invs,
    }
}

fn rows_to_linear_constraints(
    rows: &[(Vec<ScalarLit>, ScalarLit, String)],
    var_names: &[String],
) -> Vec<RevisionConstraintSpec> {
    let mut out = Vec::new();
    for (coeffs, rhs, id_tag) in rows {
        if is_scalar_zero(rhs) {
            let terms: Vec<(ScalarLit, String)> = coeffs
                .iter()
                .zip(var_names)
                .filter(|(c, _)| !is_scalar_zero(c))
                .map(|(c, v)| (c.clone(), v.clone()))
                .collect();
            let support: Vec<String> = terms.iter().map(|(_, v)| v.clone()).collect();
            if !terms.is_empty() {
                out.push(RevisionConstraintSpec {
                    id: format!("rev_lin:{id_tag}"),
                    support,
                    predicate: RevisionPredicate::LinearZero { terms },
                });
            }
        }
    }
    out
}

type StopTuple = (
    UndeterminedCode,
    Option<ResourceLimitInfo>,
    BTreeSet<SlotKey>,
    String,
);

struct TupleLowerTarget<'a> {
    snap_id: &'a str,
    inv: &'a IrInvariant,
    base_overlay: Option<&'a SnapshotOverlay>,
    bindings: BTreeMap<String, (String, String)>,
    rel_coords: Vec<(String, String, String)>,
    spec_id: String,
    is_before: bool,
}

fn lower_subject_or_snap_tuples(
    inp: &SnfBuildInput<'_>,
    tgt: TupleLowerTarget<'_>,
) -> archsig_eval::EvalResult<Result<Option<RevisionConstraintSpec>, StopTuple>> {
    let TupleLowerTarget {
        snap_id,
        inv,
        base_overlay,
        bindings,
        rel_coords,
        spec_id,
        is_before,
    } = tgt;
    if rel_coords.is_empty() {
        return Ok(Ok(None));
    }
    let sup_names: Vec<String> = rel_coords.iter().map(|(c, _, _)| c.clone()).collect();
    let mut prod = 1usize;
    for name in &sup_names {
        let sz = inp.coord_domains.get(name).map_or(0, BTreeSet::len);
        prod = prod.saturating_mul(sz.max(1));
        if prod > inp.ir.limits.max_enum_points {
            return Ok(Err((
                UndeterminedCode::ResourceLimitExceeded,
                Some(ResourceLimitInfo::new(
                    "max_enum_points",
                    inp.ir.limits.max_enum_points as u64,
                    prod as u64,
                )),
                BTreeSet::new(),
                format!(
                    "diff finite constraint enumeration exceeds max_enum_points ({})",
                    inp.ir.limits.max_enum_points
                ),
            )));
        }
    }
    let mut tuples: Vec<Vec<ScalarLit>> = vec![Vec::new()];
    for name in &sup_names {
        let vals: Vec<ScalarLit> = inp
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
    let mut actual_ov = base_overlay.cloned();
    if let Some(ov) = actual_ov.as_mut() {
        ov.snapshot_id = Some(snap_id.to_owned());
    }
    let actual_opts = VerifyEvalOptions {
        snapshot: Some(snap_id.to_owned()),
        targets: vec![inv.qname.clone()],
        bindings: bindings.clone(),
        overlay: actual_ov,
        excluded_subjects: None,
    };
    if let Some(first) = evaluate_invariants(inp.ir, &actual_opts, Some(inp.control))?
        .into_iter()
        .next()
        && let InvariantStatus::Undetermined {
            code,
            limit_info,
            missing_slots,
            detail,
            ..
        } = first.status
    {
        if is_before || inp.after_has_refuted {
            return Ok(Ok(None));
        }
        return Ok(Err((code, limit_info, missing_slots, detail)));
    }

    let mut valid_tuples = Vec::new();
    for tup in tuples {
        let mut ov = base_overlay.cloned().unwrap_or_default();
        ov.snapshot_id = Some(snap_id.to_owned());
        for ((_, subj_id, fname), lit) in rel_coords.iter().zip(&tup) {
            let coord = format!("{subj_id}.{fname}");
            let ty = inp
                .field_types
                .get(&coord)
                .cloned()
                .unwrap_or(ResolvedType::Z);
            ov.insert_known(
                (subj_id.clone(), fname.clone()),
                scalar_to_ir_value(lit, &ty)?,
            );
        }
        let opts = VerifyEvalOptions {
            snapshot: Some(snap_id.to_owned()),
            targets: vec![inv.qname.clone()],
            bindings: bindings.clone(),
            overlay: Some(ov),
            excluded_subjects: None,
        };
        let outcomes = evaluate_invariants(inp.ir, &opts, Some(inp.control))?;
        if let Some(first) = outcomes.first() {
            match &first.status {
                InvariantStatus::Established { .. } => valid_tuples.push(tup),
                InvariantStatus::Refuted { .. } => {}
                InvariantStatus::Undetermined {
                    code,
                    limit_info,
                    missing_slots,
                    detail,
                    ..
                } => {
                    if *code == UndeterminedCode::UnobservedDependency || !missing_slots.is_empty()
                    {
                        continue;
                    }
                    if is_before || inp.after_has_refuted {
                        return Ok(Ok(None));
                    }
                    return Ok(Err((
                        *code,
                        limit_info.clone(),
                        missing_slots.clone(),
                        detail.clone(),
                    )));
                }
            }
        }
    }
    Ok(Ok(Some(RevisionConstraintSpec {
        id: spec_id,
        support: sup_names.clone(),
        predicate: RevisionPredicate::AllowedTuples {
            coords: sup_names,
            tuples: valid_tuples,
        },
    })))
}

fn collect_rel_coords_for_subj(
    subj_id: &str,
    subj: &archsig_ir::model::IrSubject,
    support_fields: &BTreeSet<(String, String)>,
    coord_domains: &BTreeMap<String, BTreeSet<ScalarLit>>,
    prune_fields: bool,
) -> Vec<(String, String, String)> {
    let mut rel_coords = Vec::new();
    for fname in subj.fields.keys() {
        let coord = format!("{subj_id}.{fname}");
        if (!prune_fields || field_matches_support_set(subj, fname, support_fields))
            && coord_domains.contains_key(&coord)
        {
            rel_coords.push((coord, subj_id.to_owned(), fname.clone()));
        }
    }
    rel_coords
}

struct SnapLowerArgs<'a> {
    snap: &'a IrSnapshot,
    snap_id: &'a str,
    inv: &'a IrInvariant,
    info: &'a InvSupportInfo,
    base_overlay: Option<&'a SnapshotOverlay>,
    varying_coords: &'a BTreeSet<String>,
    is_before: bool,
}

fn lower_allowed_tuples_for_snap(
    inp: &SnfBuildInput<'_>,
    args: SnapLowerArgs<'_>,
) -> archsig_eval::EvalResult<Result<Vec<RevisionConstraintSpec>, StopTuple>> {
    let SnapLowerArgs {
        snap,
        snap_id,
        inv,
        info,
        base_overlay,
        varying_coords,
        is_before,
    } = args;
    if inv.entity_params.len() == 1 {
        let mut ref_graph = SnapshotRefGraph::build(snap, base_overlay);
        let root_types: BTreeSet<String> = snap
            .subjects
            .values()
            .filter(|subj| subject_matches_inv(subj, inv))
            .map(|subj| subj.type_qname.clone())
            .collect();
        ref_graph.precompute_for_root_types(snap, root_types);
        let param_name = &inv.entity_params[0].0;
        let mut out = Vec::new();
        for (subj_id, subj) in &snap.subjects {
            if !subject_matches_inv(subj, inv) {
                continue;
            }
            let reachable_ids = collect_subjects_for_1param_inv(&SubjectCollectCtx {
                ir: inp.ir,
                control: inp.control,
                snap,
                snap_id,
                inv,
                root_id: subj_id,
                info,
                overlay: base_overlay,
                ref_graph: Some(&ref_graph),
                varying_coords,
                coord_domains: inp.coord_domains,
                field_types: inp.field_types,
                dep_mode: inp.dep_mode,
            })?;
            let mut seen_coords = BTreeSet::new();
            let mut rel_coords = Vec::new();
            for rid in &reachable_ids {
                let Some(rsubj) = snap.subjects.get(rid) else {
                    continue;
                };
                for c in collect_rel_coords_for_subj(
                    rid,
                    rsubj,
                    &info.support_fields,
                    inp.coord_domains,
                    inp.dep_mode == DepAnalysisMode::Pruned,
                ) {
                    if seen_coords.insert(c.0.clone()) {
                        rel_coords.push(c);
                    }
                }
            }
            let bindings =
                BTreeMap::from([(param_name.clone(), (snap_id.to_owned(), subj_id.clone()))]);
            match lower_subject_or_snap_tuples(
                inp,
                TupleLowerTarget {
                    snap_id,
                    inv,
                    base_overlay,
                    bindings,
                    rel_coords,
                    spec_id: format!("rev_tup:{}:{subj_id}", inv.qname),
                    is_before,
                },
            )? {
                Ok(Some(spec)) => out.push(spec),
                Ok(None) => {}
                Err(stop) => return Ok(Err(stop)),
            }
        }
        return Ok(Ok(out));
    }

    let mut rel_coords = Vec::new();
    for (subj_id, subj) in &snap.subjects {
        rel_coords.extend(collect_rel_coords_for_subj(
            subj_id,
            subj,
            &info.support_fields,
            inp.coord_domains,
            inp.dep_mode == DepAnalysisMode::Pruned,
        ));
    }
    match lower_subject_or_snap_tuples(
        inp,
        TupleLowerTarget {
            snap_id,
            inv,
            base_overlay,
            bindings: BTreeMap::new(),
            rel_coords,
            spec_id: format!("rev_tup:{}", inv.qname),
            is_before,
        },
    )? {
        Ok(Some(spec)) => Ok(Ok(vec![spec])),
        Ok(None) => Ok(Ok(Vec::new())),
        Err(stop) => Ok(Err(stop)),
    }
}

fn ir_values_eq_mod_snap(a: &IrValue, b: &IrValue) -> bool {
    match (a, b) {
        (IrValue::SubjectRef { subject: s1, .. }, IrValue::SubjectRef { subject: s2, .. }) => {
            s1 == s2
        }
        (IrValue::Some(x), IrValue::Some(y)) => ir_values_eq_mod_snap(x, y),
        (IrValue::Tuple(xs), IrValue::Tuple(ys))
        | (IrValue::List(xs), IrValue::List(ys))
        | (IrValue::Set(xs), IrValue::Set(ys)) => {
            xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys.iter())
                    .all(|(x, y)| ir_values_eq_mod_snap(x, y))
        }
        (IrValue::Map(xs), IrValue::Map(ys)) => {
            xs.len() == ys.len()
                && xs.iter().zip(ys.iter()).all(|((kx, vx), (ky, vy))| {
                    ir_values_eq_mod_snap(kx, ky) && ir_values_eq_mod_snap(vx, vy)
                })
        }
        (IrValue::Ctor { path: p1, args: a1 }, IrValue::Ctor { path: p2, args: a2 }) => {
            p1 == p2
                && a1.len() == a2.len()
                && a1
                    .iter()
                    .zip(a2.iter())
                    .all(|(x, y)| ir_values_eq_mod_snap(x, y))
        }
        _ => a == b,
    }
}

fn build_revision_varying_coords(inp: &SnfBuildInput<'_>) -> BTreeSet<String> {
    let mut varying = BTreeSet::new();
    for (coord, dom) in inp.coord_domains {
        if dom.len() > 1 {
            varying.insert(coord.clone());
        }
    }
    for s in std::iter::once(inp.base_snap).chain(inp.after_snap_opt) {
        for (sid, subj) in &s.subjects {
            for (fname, fstate) in &subj.fields {
                if matches!(fstate, FieldState::Missing { .. }) {
                    varying.insert(format!("{sid}.{fname}"));
                }
            }
        }
    }
    if inp.after_snap_opt.is_some() || inp.after_overlay_opt.is_some() {
        for (sid, base_subj) in &inp.base_snap.subjects {
            for (fname, base_fs) in &base_subj.fields {
                let FieldState::Known { value: v1, .. } = base_fs else {
                    continue;
                };
                if let Some(entry) = inp
                    .after_overlay_opt
                    .and_then(|ov| ov.get_override(sid, fname))
                {
                    if entry
                        .as_known()
                        .is_none_or(|ov_raw| !ir_values_eq_mod_snap(v1, ov_raw))
                    {
                        varying.insert(format!("{sid}.{fname}"));
                    }
                    continue;
                }
                let Some(after_s) = inp.after_snap_opt else {
                    continue;
                };
                match after_s.subjects.get(sid).and_then(|s| s.fields.get(fname)) {
                    Some(FieldState::Known { value: v2, .. }) => {
                        if !ir_values_eq_mod_snap(v1, v2) {
                            varying.insert(format!("{sid}.{fname}"));
                        }
                    }
                    Some(FieldState::Missing { .. }) | None => {
                        varying.insert(format!("{sid}.{fname}"));
                    }
                }
            }
        }
        if let Some(after_s) = inp.after_snap_opt {
            for (sid, after_subj) in &after_s.subjects {
                for fname in after_subj.fields.keys() {
                    let in_base = inp
                        .base_snap
                        .subjects
                        .get(sid)
                        .is_some_and(|s| s.fields.contains_key(fname));
                    if !in_base {
                        varying.insert(format!("{sid}.{fname}"));
                    }
                }
            }
        }
        if let Some(ov) = inp.after_overlay_opt {
            for ((sid, fname), entry) in ov.override_iter() {
                let in_base = inp
                    .base_snap
                    .subjects
                    .get(sid)
                    .is_some_and(|s| s.fields.contains_key(fname));
                if entry.is_missing() || !in_base {
                    varying.insert(format!("{sid}.{fname}"));
                }
            }
        }
    }
    varying
}

pub(crate) fn build_revision_constraints_and_snf(
    inp: &SnfBuildInput<'_>,
) -> archsig_eval::EvalResult<BuiltSnf> {
    let mut shared_constraints = Vec::new();
    let mut before_extra_constraints = Vec::new();
    let mut after_extra_constraints = Vec::new();
    let varying_coords = build_revision_varying_coords(inp);

    let mut inv_infos = BTreeMap::new();
    for inv in inp.invs {
        inv_infos.insert(
            inv.qname.clone(),
            analyze_invariant_support(inp.ir, &inp.base_snap.using_schemas, inv),
        );
    }

    let before_res = lower_linear_rows_for_snap(inp, inp.base_snap, inp.base_id, &inv_infos);
    let before_rows = before_res.rows;
    let fully_linear_before = before_res.fully_linear_invs;
    let after_res = if let Some(after_s) = inp.after_snap_opt {
        lower_linear_rows_for_snap(inp, after_s, inp.after_eval_snap, &inv_infos)
    } else {
        LoweredLinearRows {
            rows: before_rows.clone(),
            fully_linear_invs: fully_linear_before.clone(),
        }
    };
    let after_rows = after_res.rows;
    let fully_linear_after = after_res.fully_linear_invs;

    let before_lin_cons = rows_to_linear_constraints(&before_rows, inp.var_names);
    let after_lin_cons = rows_to_linear_constraints(&after_rows, inp.var_names);
    for c in &before_lin_cons {
        if after_lin_cons.contains(c) {
            shared_constraints.push(c.clone());
        } else {
            before_extra_constraints.push(c.clone());
        }
    }
    for c in after_lin_cons {
        if !shared_constraints.contains(&c) {
            after_extra_constraints.push(c);
        }
    }

    let eval_snap = inp.after_snap_opt.unwrap_or(inp.base_snap);
    let eval_snap_id = inp.after_eval_snap;

    // 非斉次・混合制約・when付き・不等式制約も主体別 AllowedTuples として共有／側別制約へ低下
    for inv in inp.invs {
        if !inv.scalar_params.is_empty()
            || (fully_linear_before.contains(&inv.qname) && fully_linear_after.contains(&inv.qname))
        {
            continue;
        }
        let info = &inv_infos[&inv.qname];
        let before_tup_cons = if fully_linear_before.contains(&inv.qname) {
            Vec::new()
        } else {
            match lower_allowed_tuples_for_snap(
                inp,
                SnapLowerArgs {
                    snap: inp.base_snap,
                    snap_id: inp.base_id,
                    inv,
                    info,
                    base_overlay: None,
                    varying_coords: &varying_coords,
                    is_before: true,
                },
            )? {
                Ok(v) => v,
                Err(stop) => {
                    return Ok(BuiltSnf {
                        shared_constraints,
                        before_extra_constraints,
                        after_extra_constraints,
                        snf_spec: None,
                        stop: Some(stop),
                    });
                }
            }
        };
        let after_tup_cons = if fully_linear_after.contains(&inv.qname) {
            Vec::new()
        } else if inp.after_snap_opt.is_none() && inp.after_overlay_opt.is_none() {
            before_tup_cons.clone()
        } else {
            match lower_allowed_tuples_for_snap(
                inp,
                SnapLowerArgs {
                    snap: eval_snap,
                    snap_id: eval_snap_id,
                    inv,
                    info,
                    base_overlay: inp.after_overlay_opt,
                    varying_coords: &varying_coords,
                    is_before: false,
                },
            )? {
                Ok(v) => v,
                Err(stop) => {
                    return Ok(BuiltSnf {
                        shared_constraints,
                        before_extra_constraints,
                        after_extra_constraints,
                        snf_spec: None,
                        stop: Some(stop),
                    });
                }
            }
        };
        for c in &before_tup_cons {
            if after_tup_cons.contains(c) {
                shared_constraints.push(c.clone());
            } else {
                before_extra_constraints.push(c.clone());
            }
        }
        for c in after_tup_cons {
            if !shared_constraints.contains(&c) {
                after_extra_constraints.push(c);
            }
        }
    }

    let snf_spec = if matches!(inp.domain, CoeffDomain::Z | CoeffDomain::Q)
        && !inp.var_names.is_empty()
        && !before_rows.is_empty()
        && !after_rows.is_empty()
    {
        let num_cols = inp.var_names.len();
        let m_before: Vec<Vec<ScalarLit>> = before_rows.iter().map(|(r, _, _)| r.clone()).collect();
        let rhs_before: Vec<ScalarLit> =
            before_rows.iter().map(|(_, rhs, _)| rhs.clone()).collect();
        let m_after: Vec<Vec<ScalarLit>> = after_rows.iter().map(|(r, _, _)| r.clone()).collect();
        let rhs_after: Vec<ScalarLit> = after_rows.iter().map(|(_, rhs, _)| rhs.clone()).collect();
        let op_unchanged = m_before == m_after;
        Some(SnfRevisionSpec {
            coeff_domain: inp.domain.clone(),
            m_before,
            m_after,
            num_cols,
            rhs_before,
            rhs_after,
            op_in_common_p0: op_unchanged,
            op_uniquely_determined: true,
            force_reuse_existing_snf: inp.force_snf_reuse,
            origin_label_only: false,
        })
    } else {
        None
    };

    Ok(BuiltSnf {
        shared_constraints,
        before_extra_constraints,
        after_extra_constraints,
        snf_spec,
        stop: None,
    })
}

fn is_scalar_zero(lit: &ScalarLit) -> bool {
    match lit {
        ScalarLit::Z(n) => n.is_zero(),
        ScalarLit::Q { num, .. } => num.is_zero(),
        ScalarLit::Fp { value, .. } => value.is_zero(),
    }
}
