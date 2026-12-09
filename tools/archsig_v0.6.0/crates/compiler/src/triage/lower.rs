//! Stage B-4 `triage` 制約低下ヘルパ（Finding 4 対応）。

use crate::inv_subject_collect::{SubjectCollectCtx, collect_subjects_for_1param_inv};
use crate::inv_support::{
    InvSupportInfo, analyze_invariant_support, entity_matches_qname, field_matches_support_set,
    subject_matches_inv,
};
use crate::poly_lower::{
    PolyLowerEnv, PolyLowerError, formula_to_poly_equations, poly_to_affine_row,
    scalar_from_typed_ir_value,
};
use crate::snapshot_ref_graph::SnapshotRefGraph;
use crate::triage::lower_fast::{
    TriageInvVaryingIndex, build_inv_varying_index, build_triage_varying_coords,
    eval_singleton_triage_subject,
};
use crate::triage::push_triage_non_scalar_violation;
use archsig_common::control::Control;
use archsig_eval::overlay::SnapshotOverlay;
use archsig_eval::{EvalError, InvariantStatus, SlotKey, VerifyEvalOptions, evaluate_invariants};
use archsig_ir::model::{FieldState, IrRat, IrSnapshot, IrSubject, IrValue};
use archsig_ir::{Finding, IrInvariant, ResourceLimitInfo, UndeterminedCode, UnifiedIr};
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
    pub dep_mode: crate::inv_support::DepAnalysisMode,
}

pub(crate) struct TriageEvalUndetermined {
    pub code: UndeterminedCode,
    pub limit_info: Option<ResourceLimitInfo>,
    pub missing_slots: BTreeSet<SlotKey>,
    pub detail: String,
}

#[derive(Default)]
pub(crate) struct LoweredTriageConstraints {
    pub constraints: Vec<RevisionConstraintSpec>,
    pub missing_slots: BTreeSet<SlotKey>,
    pub non_scalar_violations: Vec<Finding>,
    pub stop: Option<TriageEvalUndetermined>,
    pub singleton_tautology: Option<(String, String, ScalarLit)>,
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

pub(crate) fn push_non_scalar_violation(
    lc: &TriageLowerCtx<'_>,
    inv: &IrInvariant,
    subj_opt: Option<&IrSubject>,
    non_scalar_violations: &mut Vec<Finding>,
) {
    push_triage_non_scalar_violation(lc.snap, inv, subj_opt, non_scalar_violations);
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
        excluded_subjects: None,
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
            limit_info,
            missing_slots: ms,
            detail,
            ..
        } => {
            if (*code == UndeterminedCode::UnobservedDependency || !ms.is_empty()) && !ms.is_empty()
            {
                missing_slots.extend(ms.iter().cloned());
            } else {
                return Ok(Err(TriageEvalUndetermined {
                    code: *code,
                    limit_info: limit_info.clone(),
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
    extra_coords: Vec<(String, String, String)>,
}

fn collect_expandable_missing_coords(
    lc: &TriageLowerCtx<'_>,
    ms: &BTreeSet<SlotKey>,
    related_set: &BTreeSet<String>,
) -> Vec<(String, String, String)> {
    let mut extras = Vec::new();
    let mut seen = BTreeSet::new();
    for sk in ms {
        if sk.snapshot != lc.snap_id {
            continue;
        }
        let slot_subj = &sk.subject;
        let slot_field = &sk.field;
        let coord = format!("{slot_subj}.{slot_field}");
        if !related_set.contains(&coord)
            && lc.coord_domains.contains_key(&coord)
            && seen.insert(coord.clone())
        {
            extras.push((coord, slot_subj.clone(), slot_field.clone()));
        }
    }
    extras
}

fn enumerate_allowed_tuples(
    lc: &TriageLowerCtx<'_>,
    inv: &IrInvariant,
    related_coords: &[(String, String, String)],
    bindings: &BTreeMap<String, (String, String)>,
    pin_non_candidate_known: bool,
    missing_slots: &mut BTreeSet<SlotKey>,
) -> archsig_eval::EvalResult<Result<AllowedTupleEnumResult, TriageEvalUndetermined>> {
    let related_set: BTreeSet<String> = related_coords.iter().map(|(c, _, _)| c.clone()).collect();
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
                limit_info: Some(ResourceLimitInfo::new(
                    "max_enum_points",
                    lc.ir.limits.max_enum_points as u64,
                    prod as u64,
                )),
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
                Some(scalar_to_ir_value(lit, &ty)?),
            );
        }
        let mut overlay = SnapshotOverlay::for_snapshot(lc.snap_id);
        for (k, v) in overrides {
            overlay.insert_opt(k, v);
        }
        let opts = VerifyEvalOptions {
            snapshot: Some(lc.snap_id.to_owned()),
            targets: vec![inv.qname.clone()],
            bindings: bindings.clone(),
            overlay: Some(overlay),
            excluded_subjects: None,
        };
        let outcomes = evaluate_invariants(lc.ir, &opts, Some(lc.control))?;
        if let Some(first) = outcomes.first() {
            match &first.status {
                InvariantStatus::Established { .. } => valid_tuples.push(tup),
                InvariantStatus::Refuted { .. } => {}
                InvariantStatus::Undetermined {
                    code,
                    limit_info,
                    missing_slots: ms,
                    detail,
                    ..
                } => {
                    if *code == UndeterminedCode::UnobservedDependency || !ms.is_empty() {
                        let extras = collect_expandable_missing_coords(lc, ms, &related_set);
                        if !extras.is_empty() {
                            return Ok(Ok(AllowedTupleEnumResult {
                                valid_tuples: Vec::new(),
                                hit_missing: false,
                                extra_coords: extras,
                            }));
                        }
                        if ms.is_empty() {
                            return Ok(Err(TriageEvalUndetermined {
                                code: *code,
                                limit_info: limit_info.clone(),
                                missing_slots: BTreeSet::new(),
                                detail: detail.clone(),
                            }));
                        }
                        hit_missing = true;
                        missing_slots.extend(ms.iter().cloned());
                        valid_tuples.push(tup);
                    } else {
                        return Ok(Err(TriageEvalUndetermined {
                            code: *code,
                            limit_info: limit_info.clone(),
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
        extra_coords: Vec::new(),
    }))
}

fn enumerate_with_expansion(
    lc: &TriageLowerCtx<'_>,
    inv: &IrInvariant,
    active_coords: &mut Vec<(String, String, String)>,
    bindings: &BTreeMap<String, (String, String)>,
    pin_non_candidate_known: bool,
    missing_slots: &mut BTreeSet<SlotKey>,
) -> archsig_eval::EvalResult<Result<AllowedTupleEnumResult, TriageEvalUndetermined>> {
    const MAX_EXPAND_ROUNDS: usize = 16;
    let mut seen: BTreeSet<String> = active_coords.iter().map(|(c, _, _)| c.clone()).collect();
    for _ in 0..MAX_EXPAND_ROUNDS {
        let mut round_missing = BTreeSet::new();
        match enumerate_allowed_tuples(
            lc,
            inv,
            active_coords,
            bindings,
            pin_non_candidate_known,
            &mut round_missing,
        )? {
            Ok(res) if res.extra_coords.is_empty() => {
                missing_slots.extend(round_missing);
                return Ok(Ok(res));
            }
            Ok(res) => {
                let mut added = false;
                for extra in res.extra_coords {
                    if seen.insert(extra.0.clone()) {
                        active_coords.push(extra);
                        added = true;
                    }
                }
                if !added {
                    return Ok(Err(TriageEvalUndetermined {
                        code: UndeterminedCode::UnobservedDependency,
                        limit_info: None,
                        missing_slots: BTreeSet::new(),
                        detail: "unable to expand missing dependency coordinates".to_owned(),
                    }));
                }
            }
            Err(stop) => return Ok(Err(stop)),
        }
    }
    Ok(Err(TriageEvalUndetermined {
        code: UndeterminedCode::ResourceLimitExceeded,
        limit_info: Some(ResourceLimitInfo::new(
            "max_expand_rounds",
            MAX_EXPAND_ROUNDS as u64,
            (MAX_EXPAND_ROUNDS + 1) as u64,
        )),
        missing_slots: BTreeSet::new(),
        detail: "triage dynamic coordinate expansion exceeded iteration cap".to_owned(),
    }))
}

pub(crate) fn push_allowed_tuples(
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
    inv_info: &'a InvSupportInfo,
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
        inv_info,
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
        let mut active_coords = related_coords.to_vec();
        let enum_res = match enumerate_with_expansion(
            lc,
            inv,
            &mut active_coords,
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
            &active_coords,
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
        && let Some(lin_con) = try_lower_homogeneous_linear_for_subject(
            lc,
            inv,
            subj,
            inv_info,
            &mut out.missing_slots,
        )?
    {
        out.constraints.extend(lin_con);
        return Ok(None);
    }

    let mut active_coords = related_coords.to_vec();
    let enum_res = match enumerate_with_expansion(
        lc,
        inv,
        &mut active_coords,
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
        &active_coords,
        enum_res.valid_tuples,
    );
    Ok(None)
}

pub(crate) struct TriageInvEnv<'a> {
    pub inv: &'a IrInvariant,
    pub inv_info: &'a InvSupportInfo,
    pub ref_graph: &'a SnapshotRefGraph,
    pub varying_coords: &'a BTreeSet<String>,
    pub varying_idx: &'a TriageInvVaryingIndex,
    pub param_name: &'a str,
}

fn lower_single_triage_subject(
    lc: &TriageLowerCtx<'_>,
    env: &TriageInvEnv<'_>,
    subj_id: &str,
    subj: &IrSubject,
) -> archsig_eval::EvalResult<LoweredTriageConstraints> {
    let mut sub_out = LoweredTriageConstraints::default();
    let reachable_ids = collect_subjects_for_1param_inv(&SubjectCollectCtx {
        ir: lc.ir,
        control: lc.control,
        snap: lc.snap,
        snap_id: lc.snap_id,
        inv: env.inv,
        root_id: subj_id,
        info: env.inv_info,
        overlay: None,
        ref_graph: Some(env.ref_graph),
        varying_coords: env.varying_coords,
        coord_domains: lc.coord_domains,
        field_types: lc.field_types,
        dep_mode: lc.dep_mode,
    })?;
    let mut seen_coords = BTreeSet::new();
    let mut subj_related_coords = Vec::new();
    let mut subj_has_uncovered_missing = false;
    for rid in &reachable_ids {
        if env.varying_idx.uncovered_missing_subjects.contains(rid) {
            subj_has_uncovered_missing = true;
        }
        if let Some(entries) = env.varying_idx.varying_by_subject.get(rid) {
            for (coord, sid, fname) in entries {
                if seen_coords.insert(coord.as_str()) {
                    subj_related_coords.push((coord.clone(), sid.clone(), fname.clone()));
                }
            }
        }
    }
    if subj_related_coords.is_empty() && !subj_has_uncovered_missing {
        eval_singleton_triage_subject(lc, env, subj, &reachable_ids, &mut sub_out)?;
        return Ok(sub_out);
    }
    let bindings = BTreeMap::from([(
        env.param_name.to_owned(),
        (lc.snap_id.to_owned(), subj_id.to_owned()),
    )]);
    let spec_id = format!("inv:{}:{subj_id}", env.inv.qname);
    if let Some(stop) = lower_target_constraints(
        lc,
        MissingBranchInput {
            inv: env.inv,
            inv_info: env.inv_info,
            related_coords: &subj_related_coords,
            bindings,
            subj_opt: Some(subj),
            spec_id,
            has_uncovered_missing: subj_has_uncovered_missing,
        },
        &mut sub_out,
    )? {
        sub_out.stop = Some(stop);
    }
    Ok(sub_out)
}

fn merge_triage_sub(out: &mut LoweredTriageConstraints, sub_out: LoweredTriageConstraints) -> bool {
    out.constraints.extend(sub_out.constraints);
    out.missing_slots.extend(sub_out.missing_slots);
    out.non_scalar_violations
        .extend(sub_out.non_scalar_violations);
    if out.singleton_tautology.is_none() {
        out.singleton_tautology = sub_out.singleton_tautology;
    }
    if sub_out.stop.is_some() {
        out.stop = sub_out.stop;
        true
    } else {
        false
    }
}

#[allow(dead_code)]
pub(crate) fn lower_triage_constraints(
    lc: &TriageLowerCtx<'_>,
) -> archsig_eval::EvalResult<LoweredTriageConstraints> {
    lower_triage_constraints_with_jobs(lc, 1)
}

pub(crate) fn lower_triage_constraints_with_jobs(
    lc: &TriageLowerCtx<'_>,
    jobs: usize,
) -> archsig_eval::EvalResult<LoweredTriageConstraints> {
    let mut out = LoweredTriageConstraints::default();
    let varying_coords = build_triage_varying_coords(lc);
    let mut ref_graph = SnapshotRefGraph::build(lc.snap, None);
    let root_types: BTreeSet<String> = lc
        .selected_invs
        .iter()
        .filter(|inv| inv.scalar_params.is_empty() && inv.entity_params.len() == 1)
        .flat_map(|inv| {
            lc.snap
                .subjects
                .values()
                .filter(|subj| subject_matches_inv(subj, inv))
                .map(|subj| subj.type_qname.clone())
                .collect::<Vec<_>>()
        })
        .collect();
    ref_graph.precompute_for_root_types(lc.snap, root_types);

    for inv in lc.selected_invs {
        if !inv.scalar_params.is_empty() {
            out.stop = Some(TriageEvalUndetermined {
                code: UndeterminedCode::FiniteEnumerationOutOfScope,
                limit_info: None,
                missing_slots: BTreeSet::new(),
                detail: format!(
                    "triage target `{}` has free scalar parameters requiring finite bounds",
                    inv.qname
                ),
            });
            return Ok(out);
        }

        let inv_info = analyze_invariant_support(lc.ir, &lc.snap.using_schemas, inv);
        if inv.entity_params.len() == 1 {
            let param_name = &inv.entity_params[0].0;
            let varying_idx = build_inv_varying_index(lc, &inv_info, &varying_coords);
            let inv_env = TriageInvEnv {
                inv,
                inv_info: &inv_info,
                ref_graph: &ref_graph,
                varying_coords: &varying_coords,
                varying_idx: &varying_idx,
                param_name,
            };
            let matching_subjs: Vec<(&String, &IrSubject)> = lc
                .snap
                .subjects
                .iter()
                .filter(|(_, s)| subject_matches_inv(s, inv))
                .collect();
            let matched_any = !matching_subjs.is_empty();

            if jobs > 1 && matching_subjs.len() > 1 {
                let worker_count = jobs.min(matching_subjs.len());
                let shared_ctrl = lc.control.shared();
                let next_idx = std::sync::atomic::AtomicUsize::new(0);
                let results_buf: Vec<
                    std::sync::Mutex<Option<archsig_eval::EvalResult<LoweredTriageConstraints>>>,
                > = (0..matching_subjs.len())
                    .map(|_| std::sync::Mutex::new(None))
                    .collect();
                let ir_ref = lc.ir;
                let snap_id_ref = lc.snap_id;
                let snap_ref = lc.snap;
                let selected_invs_ref = lc.selected_invs;
                let coeff_domain_ref = lc.coeff_domain;
                let coord_domains_ref = lc.coord_domains;
                let field_types_ref = lc.field_types;
                let covered_ref = lc.covered_missing_coords;
                let dep_mode_val = lc.dep_mode;
                let env_ref = &inv_env;
                std::thread::scope(|scope| {
                    for _ in 0..worker_count {
                        let worker_shared = shared_ctrl.clone();
                        let next_ref = &next_idx;
                        let subjs_ref = &matching_subjs;
                        let out_ref = &results_buf;
                        scope.spawn(move || {
                            let worker_ctrl = worker_shared.into_control();
                            let worker_lc = TriageLowerCtx {
                                ir: ir_ref,
                                snap_id: snap_id_ref,
                                snap: snap_ref,
                                selected_invs: selected_invs_ref,
                                coeff_domain: coeff_domain_ref,
                                coord_domains: coord_domains_ref,
                                field_types: field_types_ref,
                                covered_missing_coords: covered_ref,
                                control: &worker_ctrl,
                                dep_mode: dep_mode_val,
                            };
                            loop {
                                let idx =
                                    next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                                let Some(&(subj_id, subj)) = subjs_ref.get(idx) else {
                                    break;
                                };
                                let res =
                                    lower_single_triage_subject(&worker_lc, env_ref, subj_id, subj);
                                if let Ok(mut slot) = out_ref[idx].lock() {
                                    *slot = Some(res);
                                }
                            }
                        });
                    }
                });
                for cell in results_buf {
                    let sub_out = cell.into_inner().ok().flatten().unwrap_or_else(|| {
                        Err(archsig_eval::EvalError::Ir(
                            "triage worker panicked".to_owned(),
                        ))
                    })?;
                    if merge_triage_sub(&mut out, sub_out) {
                        return Ok(out);
                    }
                }
            } else {
                for (subj_id, subj) in matching_subjs {
                    let sub_out = lower_single_triage_subject(lc, &inv_env, subj_id, subj)?;
                    if merge_triage_sub(&mut out, sub_out) {
                        return Ok(out);
                    }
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
                if lc.dep_mode == crate::inv_support::DepAnalysisMode::Pruned
                    && !field_matches_support_set(subj, fname, &inv_info.support_fields)
                {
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
                inv_info: &inv_info,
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

    if out.constraints.is_empty()
        && out.stop.is_none()
        && let Some((id, coord, val)) = out.singleton_tautology.take()
    {
        push_allowed_tuples(
            &mut out.constraints,
            id,
            &[(coord, String::new(), String::new())],
            vec![vec![val]],
        );
    }

    Ok(out)
}

fn triage_poly_lower_err(
    snap_id: &str,
    err: PolyLowerError,
    missing_slots: &mut BTreeSet<SlotKey>,
) -> archsig_eval::EvalResult<()> {
    match err {
        PolyLowerError::Cancelled { signal, detail } => Err(EvalError::interrupted(signal, detail)),
        PolyLowerError::ResourceLimitExceeded { info, detail } => {
            Err(EvalError::resource_limit(info, detail))
        }
        PolyLowerError::UnsupportedCoeffDomain(msg) => {
            Err(EvalError::undetermined(UndeterminedCode::UnsupportedCoeffRing, msg))
        }
        PolyLowerError::Unobserved(raw) => {
            for s in raw {
                if let Some((sid, fld)) = s.split_once('.') {
                    missing_slots.insert(SlotKey::new(snap_id, sid, fld));
                }
            }
            Ok(())
        }
        PolyLowerError::NonPolynomial(_)
        | PolyLowerError::EqualityExpected(_)
        | PolyLowerError::Nonlinear(_) => Ok(()),
    }
}

fn try_lower_homogeneous_linear_for_subject(
    lc: &TriageLowerCtx<'_>,
    inv: &IrInvariant,
    subj: &IrSubject,
    inv_info: &InvSupportInfo,
    missing_slots: &mut BTreeSet<SlotKey>,
) -> archsig_eval::EvalResult<Option<Vec<RevisionConstraintSpec>>> {
    if lc.dep_mode == crate::inv_support::DepAnalysisMode::NaiveOracle
        || inv.when_expr.is_some()
        || inv.entity_params.len() != 1
        || inv_info.has_quant
        || inv_info
            .support_fields
            .iter()
            .any(|(ent, _)| !entity_matches_qname(&subj.type_qname, ent))
    {
        return Ok(None);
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
    let eqs = match formula_to_poly_equations(&inv.body, &env) {
        Ok(eqs) => eqs,
        Err(e) => {
            triage_poly_lower_err(lc.snap_id, e, missing_slots)?;
            return Ok(None);
        }
    };
    let mut out = Vec::with_capacity(eqs.len());
    for (idx, poly) in eqs.iter().enumerate() {
        let (coeffs, rhs) = match poly_to_affine_row(poly, &var_names, lc.coeff_domain) {
            Ok(pair) => pair,
            Err(e) => {
                triage_poly_lower_err(lc.snap_id, e, missing_slots)?;
                return Ok(None);
            }
        };
        if !scalar_is_zero(&rhs) {
            return Ok(None);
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
    Ok(Some(out))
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
    ScalarLit::rat(rat.num().clone(), rat.den().clone())
}

fn scalar_is_zero(lit: &ScalarLit) -> bool {
    match lit {
        ScalarLit::Z(n) => n.is_zero(),
        ScalarLit::Q { num, .. } => num.is_zero(),
        ScalarLit::Fp { value, .. } => value.is_zero(),
    }
}

pub(crate) fn scalar_to_ir_value(lit: &ScalarLit, ty: &ResolvedType) -> Result<IrValue, EvalError> {
    match (lit, ty) {
        (ScalarLit::Z(n), ResolvedType::Bool) => Ok(IrValue::Bool(!n.is_zero())),
        (ScalarLit::Q { num, .. }, ResolvedType::Bool) => Ok(IrValue::Bool(!num.is_zero())),
        (ScalarLit::Fp { value, .. }, ResolvedType::Bool) => Ok(IrValue::Bool(!value.is_zero())),
        (ScalarLit::Z(n), _) => Ok(IrValue::Int(n.clone())),
        (ScalarLit::Q { num, den }, _) => {
            let r = IrRat::try_new(num.clone(), den.clone())
                .ok_or_else(|| EvalError::Invalid("zero denominator in rational".to_owned()))?;
            Ok(IrValue::Rat(r))
        }
        (ScalarLit::Fp { value, modulus }, _) => Ok(IrValue::Fp {
            value: BigInt::from(value.clone()),
            modulus: modulus.clone(),
        }),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use archsig_lang::check::check_bundle;
    use archsig_lang::parser::{
        archmap::parse_archmap_file, law::parse_law_file, schema::parse_schema_file,
        workspace::parse_workspace_file,
    };
    use archsig_lang::span::SourceFile;

    #[test]
    fn enumerate_with_expansion_discards_intermediate_round_missing() -> Result<(), String> {
        let ws = "workspace U {\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n}\n".to_owned();
        let sch = "schema S version 1 {\n  entity Item \"it\" {\n    a: Z \"a\";\n    b: Z \"b\";\n    c: Z \"c\";\n  }\n}\n".to_owned();
        let law = "law L using S {\n  invariant required ok(it: Item) {\n    if it.c == 5 then (it.a <= 10) else (it.b <= 10)\n  }\n}\n".to_owned();
        let map = "archmap M using S {\n  origin o1 observed via runtime_observation @ \"u.rs:1\";\n  origin o2 proposed via llm_candidate @ \"u.rs:2\";\n  snapshot s1 by o1 {\n    subject it1: Item { a = 3; }\n    candidate it1.c = 5 by o2;\n  }\n}\n".to_owned();
        let f0 = SourceFile::new(0, "archsig.workspace".to_owned(), ws);
        let f1 = SourceFile::new(1, "a.atoms".to_owned(), sch);
        let f2 = SourceFile::new(2, "a.law".to_owned(), law);
        let f3 = SourceFile::new(3, "a.archmap".to_owned(), map);
        let pw = parse_workspace_file(&f0).map_err(|e| format!("{e:?}"))?;
        let ps = parse_schema_file(&f1).map_err(|e| format!("{e:?}"))?;
        let pl = parse_law_file(&f2).map_err(|e| format!("{e:?}"))?;
        let pm = parse_archmap_file(&f3).map_err(|e| format!("{e:?}"))?;
        let checked = check_bundle(vec![f0, f1, f2, f3], &pw, &[ps], &[pl], &[pm], None)
            .map_err(|e| format!("{e:?}"))?;
        let ir = archsig_ir::lower_bundle(&checked, None).map_err(|e| format!("{e:?}"))?;
        let snap = ir
            .object_model
            .snapshots
            .get("s1")
            .ok_or_else(|| "missing s1".to_owned())?;
        let inv = ir
            .constraint_system
            .invariants
            .get("L.ok")
            .ok_or_else(|| "missing L.ok".to_owned())?;
        let field_types = BTreeMap::from([
            ("it1.a".to_owned(), ResolvedType::Z),
            ("it1.c".to_owned(), ResolvedType::Z),
        ]);
        let covered = BTreeSet::from(["it1.c".to_owned()]);
        let ctrl = Control::unlimited();

        let coord_domains_ok = BTreeMap::from([
            ("it1.a".to_owned(), BTreeSet::from([ScalarLit::Z(3.into())])),
            ("it1.c".to_owned(), BTreeSet::from([ScalarLit::Z(5.into())])),
        ]);
        let lc_ok = TriageLowerCtx {
            ir: &ir,
            snap_id: "s1",
            snap,
            selected_invs: &[inv],
            coeff_domain: &CoeffDomain::Z,
            coord_domains: &coord_domains_ok,
            field_types: &field_types,
            covered_missing_coords: &covered,
            control: &ctrl,
            dep_mode: crate::inv_support::DepAnalysisMode::Pruned,
        };
        let bindings = BTreeMap::from([("it".to_owned(), ("s1".to_owned(), "it1".to_owned()))]);
        let mut active_ok = vec![("it1.a".to_owned(), "it1".to_owned(), "a".to_owned())];
        let mut miss_ok = BTreeSet::new();
        let res_ok =
            enumerate_with_expansion(&lc_ok, inv, &mut active_ok, &bindings, true, &mut miss_ok)
                .map_err(|e| format!("{e:?}"))?
                .map_err(|e| e.detail)?;
        if !active_ok.iter().any(|(c, _, _)| c == "it1.c") {
            return Err(format!("expected it1.c expansion, got {active_ok:?}"));
        }
        if res_ok.valid_tuples.is_empty() || !miss_ok.is_empty() {
            return Err(format!(
                "expected clean convergence without stale round_missing: {miss_ok:?}"
            ));
        }

        let coord_domains_miss = BTreeMap::from([
            ("it1.a".to_owned(), BTreeSet::from([ScalarLit::Z(3.into())])),
            (
                "it1.c".to_owned(),
                BTreeSet::from([ScalarLit::Z(99.into())]),
            ),
        ]);
        let lc_miss = TriageLowerCtx {
            coord_domains: &coord_domains_miss,
            ..lc_ok
        };
        let mut active_miss = vec![("it1.a".to_owned(), "it1".to_owned(), "a".to_owned())];
        let mut miss_fail = BTreeSet::new();
        let _ = enumerate_with_expansion(
            &lc_miss,
            inv,
            &mut active_miss,
            &bindings,
            true,
            &mut miss_fail,
        )
        .map_err(|e| format!("{e:?}"))?;
        if !miss_fail.contains(&SlotKey::new("s1", "it1", "b")) {
            return Err(format!(
                "expected it1.b retained fail-closed: {miss_fail:?}"
            ));
        }
        Ok(())
    }
}
