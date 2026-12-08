//! Stage B-4 `triage` 制約低下の変動座標索引・singleton 射影高速化ヘルパ。

use crate::inv_subject_collect::{SubjectCollectCtx, collect_subjects_for_1param_inv};
use crate::inv_support::{DepAnalysisMode, InvSupportInfo, field_matches_support_set};
use crate::snapshot_ref_graph::SnapshotRefGraph;
use crate::triage::lower::{
    LoweredTriageConstraints, TriageEvalUndetermined, TriageInvEnv, TriageLowerCtx,
    push_allowed_tuples, push_non_scalar_violation,
};
use archsig_eval::{InvariantStatus, VerifyEvalOptions, evaluate_invariants};
use archsig_ir::UndeterminedCode;
use archsig_ir::model::{FieldState, IrSubject};
use archsig_shigure::ir::term::ScalarLit;
use std::collections::{BTreeMap, BTreeSet};

/// 1 不変条件の変動座標・未観測スロット・到達可能 subject 集合を保持する索引。
pub(crate) struct TriageInvVaryingIndex {
    pub varying_by_subject: BTreeMap<String, Vec<(String, String, String)>>,
    pub uncovered_missing_subjects: BTreeSet<String>,
    pub varying_rev_reachable: BTreeSet<String>,
}

/// 候補・複数値ドメイン・欠測を持つ座標集合を収集する。
pub(crate) fn build_triage_varying_coords(lc: &TriageLowerCtx<'_>) -> BTreeSet<String> {
    let mut varying = BTreeSet::new();
    for (coord, dom) in lc.coord_domains {
        if dom.len() > 1 {
            varying.insert(coord.clone());
        }
    }
    for coord in lc.covered_missing_coords {
        varying.insert(coord.clone());
    }
    if let Some(cands) = lc
        .ir
        .candidate_family
        .candidates_by_snapshot
        .get(lc.snap_id)
    {
        for c in cands {
            varying.insert(format!("{}.{}", c.subject, c.field));
        }
    }
    for (sid, subj) in &lc.snap.subjects {
        for (fname, fstate) in &subj.fields {
            if matches!(fstate, FieldState::Missing { .. }) {
                varying.insert(format!("{sid}.{fname}"));
            }
        }
    }
    varying
}

/// 不変条件の support に一致する変動座標・未観測スロットを subject ごとに事前索引化する。
pub(crate) fn build_inv_varying_index(
    lc: &TriageLowerCtx<'_>,
    inv_info: &InvSupportInfo,
    varying_coords: &BTreeSet<String>,
    ref_graph: &SnapshotRefGraph,
) -> TriageInvVaryingIndex {
    let mut varying_by_subject: BTreeMap<String, Vec<(String, String, String)>> = BTreeMap::new();
    let mut uncovered_missing_subjects: BTreeSet<String> = BTreeSet::new();
    let mut varying_subjects: BTreeSet<String> = BTreeSet::new();
    for (sid, s) in &lc.snap.subjects {
        for (fname, fstate) in &s.fields {
            if lc.dep_mode == DepAnalysisMode::Pruned
                && !field_matches_support_set(s, fname, &inv_info.support_fields)
            {
                continue;
            }
            let coord = format!("{sid}.{fname}");
            if matches!(fstate, FieldState::Missing { .. })
                && !lc.covered_missing_coords.contains(&coord)
            {
                uncovered_missing_subjects.insert(sid.clone());
                varying_subjects.insert(sid.clone());
            }
            if varying_coords.contains(&coord) && lc.coord_domains.contains_key(&coord) {
                varying_subjects.insert(sid.clone());
                varying_by_subject.entry(sid.clone()).or_default().push((
                    coord,
                    sid.clone(),
                    fname.clone(),
                ));
            }
        }
    }
    let varying_rev_reachable = ref_graph.backward_reachable(lc.snap, &varying_subjects);
    TriageInvVaryingIndex {
        varying_by_subject,
        uncovered_missing_subjects,
        varying_rev_reachable,
    }
}

fn find_first_singleton_coord(
    lc: &TriageLowerCtx<'_>,
    reachable_ids: &[String],
    support_fields: &BTreeSet<(String, String)>,
) -> Option<(String, ScalarLit)> {
    for rid in reachable_ids {
        let Some(rsubj) = lc.snap.subjects.get(rid) else {
            continue;
        };
        for fname in rsubj.fields.keys() {
            if lc.dep_mode == DepAnalysisMode::Pruned
                && !field_matches_support_set(rsubj, fname, support_fields)
            {
                continue;
            }
            let coord = format!("{rid}.{fname}");
            if let Some(lit) = lc.coord_domains.get(&coord).and_then(|d| d.iter().next()) {
                return Some((coord, lit.clone()));
            }
        }
    }
    None
}

/// 変動座標も未カバー欠測もない subject を 1 回評価で確定させる（巨大 `AllowedTuples` 回避）。
pub(crate) fn eval_singleton_triage_subject(
    lc: &TriageLowerCtx<'_>,
    env: &TriageInvEnv<'_>,
    subj: &IrSubject,
    reachable_ids: &[String],
    sub_out: &mut LoweredTriageConstraints,
) -> archsig_eval::EvalResult<()> {
    let bindings = BTreeMap::from([(
        env.param_name.to_owned(),
        (lc.snap_id.to_owned(), subj.id.clone()),
    )]);
    let spec_id = format!("inv:{}:{}", env.inv.qname, subj.id);
    let mut unsat_coord = None;
    if let Some((coord, val)) =
        find_first_singleton_coord(lc, reachable_ids, &env.inv_info.support_fields)
    {
        sub_out.singleton_tautology = Some((spec_id.clone(), coord.clone(), val));
        unsat_coord = Some(coord);
    }
    let opts = VerifyEvalOptions {
        snapshot: Some(lc.snap_id.to_owned()),
        targets: vec![env.inv.qname.clone()],
        bindings,
        overlay: None,
        excluded_subjects: None,
    };
    if let Some(first) = evaluate_invariants(lc.ir, &opts, Some(lc.control))?
        .into_iter()
        .next()
    {
        match first.status {
            InvariantStatus::Established { .. } => {}
            InvariantStatus::Refuted { .. } => {
                if unsat_coord.is_none() {
                    let full_ids = collect_subjects_for_1param_inv(&SubjectCollectCtx {
                        ir: lc.ir,
                        control: lc.control,
                        snap: lc.snap,
                        snap_id: lc.snap_id,
                        inv: env.inv,
                        root_id: &subj.id,
                        info: env.inv_info,
                        overlay: None,
                        ref_graph: Some(env.ref_graph),
                        varying_coords: env.varying_coords,
                        varying_rev_reachable: None,
                        coord_domains: lc.coord_domains,
                        field_types: lc.field_types,
                        dep_mode: lc.dep_mode,
                    })?;
                    unsat_coord =
                        find_first_singleton_coord(lc, &full_ids, &env.inv_info.support_fields)
                            .map(|(coord, _)| coord);
                }
                if let Some(coord) = unsat_coord {
                    push_allowed_tuples(
                        &mut sub_out.constraints,
                        spec_id,
                        &[(coord, String::new(), String::new())],
                        Vec::new(),
                    );
                } else {
                    push_non_scalar_violation(
                        lc,
                        env.inv,
                        Some(subj),
                        &mut sub_out.non_scalar_violations,
                    );
                }
            }
            InvariantStatus::Undetermined {
                code,
                missing_slots,
                detail,
                ..
            } => {
                if (code == UndeterminedCode::UnobservedDependency || !missing_slots.is_empty())
                    && !missing_slots.is_empty()
                {
                    sub_out.missing_slots.extend(missing_slots);
                } else {
                    sub_out.stop = Some(TriageEvalUndetermined {
                        code,
                        missing_slots,
                        detail,
                    });
                }
            }
        }
    }
    Ok(())
}
