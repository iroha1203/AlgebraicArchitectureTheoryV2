//! Stage B-4 `diff` 制約低下・SNF 構築ヘルパ（Finding 5・6 対応）。

use crate::inv_support::{
    DepAnalysisMode, InvSupportInfo, analyze_invariant_support, entity_matches_qname,
    field_matches_support_set, subject_matches_inv,
};
use crate::revision_lowerer::{
    AllowedTupleEvalSpec, MissingTuplePolicy, RevisionConstraintLowerer,
};
use archsig_eval::{InvariantStatus, SlotKey, VerifyEvalOptions, evaluate_invariants};
use archsig_ir::model::{FieldState, IrSnapshot, IrValue};
use archsig_ir::{IrInvariant, ResourceLimitInfo, SnapshotOverlay, UndeterminedCode, UnifiedIr};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::revision::{RevisionConstraintSpec, RevisionPredicate, SnfRevisionSpec};
use archsig_shigure::ir::term::{CoeffDomain, ScalarLit};
use std::collections::{BTreeMap, BTreeSet};

impl<'a> SnfBuildInput<'a> {
    fn revision_lowerer(&self) -> RevisionConstraintLowerer<'a> {
        RevisionConstraintLowerer {
            ir: self.ir,
            domain: self.domain,
            field_types: self.field_types,
            text_codecs: None,
            dep_mode: self.dep_mode,
            control: self.control,
        }
    }
}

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
    let lowerer = inp.revision_lowerer();
    let var_name_set: BTreeSet<&str> = inp.var_names.iter().map(String::as_str).collect();
    let mut rows = Vec::new();
    let mut fully_linear_invs = BTreeSet::new();
    let empty_info = InvSupportInfo::default();

    for inv in inp.invs {
        let info = inv_infos.get(&inv.qname).unwrap_or(&empty_info);
        if inp.dep_mode == DepAnalysisMode::NaiveOracle
            || inv.when_expr.is_some()
            || !inv.scalar_params.is_empty()
            || inv.entity_params.len() != 1
            || info.has_quant
        {
            continue;
        }
        let support_fields = if inv_infos.contains_key(&inv.qname) {
            &info.support_fields
        } else {
            &inv.support_fields
        };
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
            let mut field_to_var = Vec::new();
            let mut all_fields_in_vars = true;
            for (ent, fname) in support_fields {
                if entity_matches_qname(&subj.type_qname, ent) {
                    let coord = format!("{}.{fname}", subj.id);
                    if var_name_set.contains(coord.as_str()) {
                        field_to_var.push((fname.clone(), coord));
                    } else {
                        all_fields_in_vars = false;
                    }
                }
            }
            if !all_fields_in_vars {
                all_homog_linear = false;
                continue;
            }
            match lowerer.try_lower_1param_subject_affine_rows(
                snap_id,
                inv,
                info,
                subj,
                &field_to_var,
                inp.var_names,
            ) {
                Ok(Some(aff_rows)) => {
                    for (idx, (coeffs, rhs)) in aff_rows.into_iter().enumerate() {
                        if !rhs.is_zero() {
                            all_homog_linear = false;
                        }
                        rows.push((coeffs, rhs, format!("{}:{}:{idx}", inv.qname, subj.id)));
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
        if rhs.is_zero() {
            let terms: Vec<(ScalarLit, String)> = coeffs
                .iter()
                .zip(var_names)
                .filter(|(c, _)| !c.is_zero())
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
    let per_coord_vals: Vec<Vec<ScalarLit>> = sup_names
        .iter()
        .map(|name| {
            inp.coord_domains
                .get(name)
                .map(|s| s.iter().cloned().collect())
                .unwrap_or_default()
        })
        .collect();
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

    let lowerer = inp.revision_lowerer();
    let mut unused_missing = BTreeSet::new();
    let valid_tuples = match lowerer.eval_allowed_tuples(
        &AllowedTupleEvalSpec {
            snap_id,
            inv,
            base_overlay,
            insert_as_opt: false,
            bindings: &bindings,
            related_coords: &rel_coords,
            per_coord_vals: &per_coord_vals,
            limit_label: "diff",
            missing_policy: MissingTuplePolicy::SkipMissing,
            suppress_other_undetermined: is_before || inp.after_has_refuted,
        },
        &mut unused_missing,
    )? {
        Ok(Some(res)) => res.valid_tuples,
        Ok(None) => return Ok(Ok(None)),
        Err(stop) => {
            return Ok(Err((
                stop.code,
                stop.limit_info,
                stop.missing_slots,
                stop.detail,
            )));
        }
    };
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
        let lowerer = inp.revision_lowerer();
        let ref_graph = lowerer.precompute_1param_ref_graph(snap, inv, base_overlay);
        let param_name = &inv.entity_params[0].0;
        let mut out = Vec::new();
        for (subj_id, subj) in &snap.subjects {
            if !subject_matches_inv(subj, inv) {
                continue;
            }
            let reachable_ids = lowerer.collect_1param_reachable_ids(
                crate::revision_lowerer::Reachable1ParamQuery {
                    snap,
                    snap_id,
                    inv,
                    root_id: subj_id,
                    info,
                    overlay: base_overlay,
                    ref_graph: &ref_graph,
                    varying_coords,
                    coord_domains: inp.coord_domains,
                },
            )?;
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
        (
            IrValue::SubjectRef { subject: s1, .. } | IrValue::SelfSubjectRef(s1),
            IrValue::SubjectRef { subject: s2, .. } | IrValue::SelfSubjectRef(s2),
        ) => s1 == s2,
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
        inv_infos.insert(inv.qname.clone(), analyze_invariant_support(inp.ir, inv));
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
