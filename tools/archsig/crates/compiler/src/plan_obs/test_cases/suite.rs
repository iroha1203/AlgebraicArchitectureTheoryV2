//! 統一 Law からのテストスイート導出・不変条件評価・操作遷移シミュレーション（Group B7・B8・B9 共通核）。

use super::boundary::{
    BoundaryExtractAcc, BoundaryExtractCtx, extract_boundary_candidates_from_expr,
};
use super::{
    DerivedTestCase, DerivedTestSuite, ExtractedPoint, OmittedTestCase,
    collect_observed_slots_for_inv, collect_subject_anchors, format_post_state_summary,
    snapshot_subject_display, subject_eval_env,
};
use crate::plan_obs::goal::type_qname_matches;
use crate::plan_obs::interp_lower::resolve_entity_type_name;
use crate::shigure_bridge::CompileCtx;
use archsig_common::control::Checkpoint;
use archsig_eval::expr::{EvalCtx, eval_expr};
use archsig_eval::value_ops::{EvalTrace, format_ir_value};
use archsig_eval::verify_eval::{InvariantStatus, VerifyEvalOptions, evaluate_invariants};
use archsig_eval::{EvalVal, SlotKey};
use archsig_ir::model::{IrInvariant, IrOperation, IrSnapshot, IrValue};
use archsig_ir::overlay::SnapshotOverlay;
use archsig_lang::check::schema::ResolvedType;
use archsig_lang::typed::{TypedExpr, TypedExprKind};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

type CandidatePoolEntry = ((String, String), IrValue, &'static str);

#[derive(Clone, Copy)]
struct SuiteCtx<'a> {
    ctx: &'a CompileCtx<'a>,
    snap_id: &'a str,
    snap: &'a IrSnapshot,
    oracle_invs: &'a [&'a IrInvariant],
}

struct SuiteAcc {
    cases: Vec<DerivedTestCase>,
    omitted: Vec<OmittedTestCase>,
    missing_slots: BTreeSet<SlotKey>,
    resource_limit_hit: Option<(archsig_ir::ResourceLimitInfo, String)>,
    next_id_num: usize,
    next_cov_id_num: usize,
    per_inv_candidates: BTreeMap<String, Vec<CandidatePoolEntry>>,
}

impl SuiteAcc {
    fn new() -> Self {
        Self {
            cases: Vec::new(),
            omitted: Vec::new(),
            missing_slots: BTreeSet::new(),
            resource_limit_hit: None,
            next_id_num: 1,
            next_cov_id_num: 1,
            per_inv_candidates: BTreeMap::new(),
        }
    }
}

fn alloc_case_id(is_primary: bool, next_id_num: &mut usize, next_cov_id_num: &mut usize) -> String {
    if is_primary {
        let id = format!("TC-{:02}", *next_id_num);
        *next_id_num += 1;
        id
    } else {
        let id = format!("COV-{:02}", *next_cov_id_num);
        *next_cov_id_num += 1;
        id
    }
}

/// ガード付き不変条件／操作に対し、同一スナップショット内で `when` ガードを満たす最初の個体を
/// 優先選択する（該当個体がない場合は先頭個体 `0` へフォールバック）。
fn pick_primary_subject_index(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    matching: &[(&String, &archsig_ir::model::IrSubject)],
    pname: &str,
    when_expr: Option<&TypedExpr>,
) -> archsig_eval::EvalResult<usize> {
    let Some(w) = when_expr else {
        return Ok(0);
    };
    let empty_ov = SnapshotOverlay::for_snapshot(snap_id);
    for (idx, (sid, _)) in matching.iter().enumerate() {
        if matches!(
            eval_operation_guard(ctx, snap_id, sid, pname, w, &empty_ov)?,
            GuardEval::True
        ) {
            return Ok(idx);
        }
    }
    Ok(0)
}

pub(crate) fn derive_law_test_suite(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    snap: &IrSnapshot,
    target_invs: &[&IrInvariant],
    oracle_invs: &[&IrInvariant],
    target_ops: &[&IrOperation],
    all_subjects: bool,
) -> archsig_eval::EvalResult<DerivedTestSuite> {
    let sctx = SuiteCtx {
        ctx,
        snap_id,
        snap,
        oracle_invs,
    };
    let mut acc = SuiteAcc::new();
    // 1. B7: 不変条件からの境界値（on-point / off-point）・同値分割（data enum / Bool）
    derive_invariant_boundary_and_partition_cases(&sctx, target_invs, all_subjects, &mut acc)?;
    // 2. B8: 各 `invariant required` をちょうど 1 つだけ破る最小ネガティブケース
    derive_exclusive_negative_cases(&sctx, target_invs, &mut acc)?;
    // 3. B7 & B8: Operation `when` ガード通過／拒否＋最小遷移列
    derive_operation_guard_and_step_cases(&sctx, target_ops, all_subjects, &mut acc)?;
    // 4. B8: 操作列 BFS による最小到達遷移列（最大 3 ステップ、状態上限 64）
    derive_minimal_transition_sequences(&sctx, target_ops, &mut acc)?;
    Ok(DerivedTestSuite {
        cases: acc.cases,
        omitted: acc.omitted,
        missing_slots: acc.missing_slots,
        resource_limit_hit: acc.resource_limit_hit,
    })
}

fn derive_invariant_boundary_and_partition_cases(
    sctx: &SuiteCtx<'_>,
    target_invs: &[&IrInvariant],
    all_subjects: bool,
    acc: &mut SuiteAcc,
) -> archsig_eval::EvalResult<()> {
    let SuiteCtx {
        ctx,
        snap_id,
        snap,
        oracle_invs,
    } = *sctx;
    let SuiteAcc {
        cases,
        omitted,
        missing_slots,
        resource_limit_hit,
        next_id_num,
        next_cov_id_num,
        per_inv_candidates,
    } = acc;
    for inv in target_invs {
        ctx.control
            .checkpoint(Checkpoint::FiniteIteration)
            .map_err(|s| archsig_eval::EvalError::interrupted(s, "test-cases derivation"))?;
        if inv.entity_params.len() != 1 || !inv.scalar_params.is_empty() {
            omitted.push(OmittedTestCase {
                law_decl: inv.qname.clone(),
                category: "boundary_and_partition".to_owned(),
                reason_code: "multi_or_scalar_param_invariant".to_owned(),
                detail: format!(
                    "invariant `{}` takes {} entity param(s) and {} scalar param(s); single-entity boundary derivation skipped",
                    inv.qname,
                    inv.entity_params.len(),
                    inv.scalar_params.len()
                ),
            });
            continue;
        }
        let (pname, pty) = &inv.entity_params[0];
        let Some(ent_tq) = resolve_entity_type_name(pty) else {
            continue;
        };
        let matching_subjects: Vec<(&String, &archsig_ir::model::IrSubject)> = snap
            .subjects
            .iter()
            .filter(|(_, s)| type_qname_matches(&s.type_qname, ent_tq))
            .map(|(k, s)| (k, s.as_ref()))
            .collect();
        if matching_subjects.is_empty() {
            omitted.push(OmittedTestCase {
                law_decl: inv.qname.clone(),
                category: "boundary_and_partition".to_owned(),
                reason_code: "no_matching_subject".to_owned(),
                detail: format!(
                    "no subject of type `{ent_tq}` found in snapshot `{snap_id}` for `{}`",
                    inv.qname
                ),
            });
            continue;
        }
        let same_entity_invs = collect_relevant_invs_for_type(oracle_invs, ent_tq);
        let primary_idx = pick_primary_subject_index(
            ctx,
            snap_id,
            &matching_subjects,
            pname,
            inv.when_expr.as_ref(),
        )?;
        let first_base_sid = matching_subjects[primary_idx].0;
        let subjects_to_process: Vec<(&String, &archsig_ir::model::IrSubject)> = if all_subjects {
            let mut ordered = Vec::with_capacity(matching_subjects.len());
            ordered.push(matching_subjects[primary_idx]);
            for (i, pair) in matching_subjects.iter().enumerate() {
                if i != primary_idx {
                    ordered.push(*pair);
                }
            }
            ordered
        } else {
            vec![matching_subjects[primary_idx]]
        };

        for (base_sid, base_subj) in subjects_to_process {
            let anchors = collect_subject_anchors(ctx, base_subj);

            let mut extracted: Vec<ExtractedPoint> = Vec::new();
            let mut had_unbounded = false;
            let mut local_missing: BTreeSet<SlotKey> = BTreeSet::new();

            let init_env = subject_eval_env(snap_id, base_sid, pname);
            let init_let_deps = BTreeMap::new();
            let bctx = BoundaryExtractCtx {
                ctx,
                snap_id,
                sid: base_sid,
                subj: base_subj,
                pname,
            };
            let mut bacc = BoundaryExtractAcc {
                out: &mut extracted,
                had_unbounded: &mut had_unbounded,
                missing_slots: &mut local_missing,
            };
            extract_boundary_candidates_from_expr(
                &bctx,
                &init_env,
                &init_let_deps,
                &inv.body,
                &mut bacc,
            )?;
            if let Some(w) = &inv.when_expr {
                extract_boundary_candidates_from_expr(
                    &bctx,
                    &init_env,
                    &init_let_deps,
                    w,
                    &mut bacc,
                )?;
            }
            missing_slots.extend(local_missing.iter().cloned());

            if extracted.is_empty() {
                let reason_code = if !local_missing.is_empty() {
                    "unobserved_dependency"
                } else if had_unbounded {
                    "unbounded_or_nonlinear_predicate"
                } else {
                    "no_derivable_boundary"
                };
                omitted.push(OmittedTestCase {
                    law_decl: inv.qname.clone(),
                    category: "boundary_and_partition".to_owned(),
                    reason_code: reason_code.to_owned(),
                    detail: format!(
                        "could not uniquely derive concrete boundary points for `{}` on `{base_sid}` ({reason_code})",
                        inv.qname
                    ),
                });
                continue;
            } else if had_unbounded {
                omitted.push(OmittedTestCase {
                    law_decl: inv.qname.clone(),
                    category: "boundary_and_partition".to_owned(),
                    reason_code: "partial_unbounded_or_nonlinear_predicate".to_owned(),
                    detail: format!(
                        "invariant `{}` on `{base_sid}` contains additional unbounded/nonlinear sub-predicates whose boundary points were omitted without fabrication",
                        inv.qname
                    ),
                });
            }

            // 重複排除（(target_sid, field, val) 単位）
            let mut dedup: Vec<ExtractedPoint> = Vec::new();
            let mut seen: BTreeSet<(String, String, String)> = BTreeSet::new();
            for (tsid, fld, val, cat) in extracted {
                let key = (tsid.clone(), fld.clone(), format_ir_value(&val));
                if seen.insert(key) {
                    dedup.push((tsid, fld, val, cat));
                }
            }

            let inv_pool = per_inv_candidates.entry(inv.qname.clone()).or_default();
            for (target_sid, fld, val, cat) in dedup {
                if base_sid == first_base_sid {
                    inv_pool.push(((target_sid.clone(), fld.clone()), val.clone(), cat));
                }
                let mut ov = SnapshotOverlay::for_snapshot(snap_id);
                ov.insert_known((target_sid.clone(), fld.clone()), val.clone());

                let eval_out = evaluate_invariants_for_overlay(
                    ctx,
                    snap_id,
                    snap,
                    base_sid,
                    &same_entity_invs,
                    oracle_invs,
                    &ov,
                )?;
                let checked_inv_count = eval_out
                    .iter()
                    .map(|r| r.qname.as_str())
                    .collect::<BTreeSet<_>>()
                    .len();

                let mut undet_reason: Option<(&'static str, String)> = None;
                let mut violated_set = BTreeSet::new();
                for rec in &eval_out {
                    match &rec.status {
                        InvariantStatus::Refuted { .. } => {
                            violated_set.insert(rec.qname.clone());
                        }
                        InvariantStatus::Undetermined {
                            code,
                            limit_info,
                            detail,
                            missing_slots: ms,
                            ..
                        } => {
                            missing_slots.extend(ms.iter().cloned());
                            if *code == archsig_ir::UndeterminedCode::ResourceLimitExceeded
                                && let Some(info) = limit_info
                                && resource_limit_hit.is_none()
                            {
                                *resource_limit_hit = Some((info.clone(), detail.clone()));
                            }
                            if undet_reason.is_none() {
                                undet_reason = Some((code.as_str(), detail.clone()));
                            }
                        }
                        InvariantStatus::Established { .. } => {}
                    }
                }
                if let Some((rcode, rdetail)) = undet_reason {
                    omitted.push(OmittedTestCase {
                        law_decl: inv.qname.clone(),
                        category: cat.to_owned(),
                        reason_code: rcode.to_owned(),
                        detail: format!(
                            "candidate `{target_sid}.{fld}={}` could not be evaluated ({rcode}): {rdetail}",
                            format_ir_value(&val)
                        ),
                    });
                    continue;
                }

                let violated: Vec<String> = violated_set.into_iter().collect();
                let expected_verdict = if violated.is_empty() {
                    "established"
                } else {
                    "refuted"
                };
                let mut given = snapshot_subject_display(snap, base_sid, Some(&ov));
                if target_sid != *base_sid {
                    given.insert(format!("{target_sid}.{fld}"), format_ir_value(&val));
                }
                let mut given_ov = BTreeMap::new();
                given_ov.insert((target_sid.clone(), fld.clone()), val.clone());
                let mut obs_set: BTreeSet<String> = if target_sid == *base_sid {
                    collect_observed_slots_for_inv(snap, base_sid, inv, &fld)
                        .into_iter()
                        .collect()
                } else {
                    let mut s = BTreeSet::new();
                    s.insert(format!("{target_sid}.{fld}"));
                    for (tq, f) in &inv.support_fields {
                        if type_qname_matches(tq, &base_subj.type_qname) {
                            s.insert(format!("{base_sid}.{f}"));
                        }
                    }
                    s
                };
                obs_set.insert(format!("{target_sid}.{fld}"));
                let observed_slots: Vec<String> = obs_set.into_iter().collect();

                let id = alloc_case_id(base_sid == first_base_sid, next_id_num, next_cov_id_num);
                cases.push(DerivedTestCase {
                    id,
                    category: cat.to_owned(),
                    law_decl: inv.qname.clone(),
                    subject_id: Some(base_sid.clone()),
                    given,
                    given_overlay: given_ov,
                    when: format!("set {target_sid}.{fld} = {}", format_ir_value(&val)),
                    then_expected_verdict: expected_verdict.to_owned(),
                    then_detail: if violated.is_empty() {
                        format!("all {checked_inv_count} checked invariant(s) on `{base_sid}` hold")
                    } else {
                        format!("violates: {}", violated.join(", "))
                    },
                    violated_invariants: violated,
                    observed_slots,
                    source_anchors: anchors.clone(),
                    evaluator_verified: true,
                });
            }
        }
    }
    Ok(())
}

fn derive_exclusive_negative_cases(
    sctx: &SuiteCtx<'_>,
    target_invs: &[&IrInvariant],
    acc: &mut SuiteAcc,
) -> archsig_eval::EvalResult<()> {
    let SuiteCtx {
        ctx,
        snap_id,
        snap,
        oracle_invs,
    } = *sctx;
    let SuiteAcc {
        cases,
        omitted,
        next_id_num,
        per_inv_candidates,
        ..
    } = acc;
    for inv in target_invs {
        ctx.control
            .checkpoint(Checkpoint::FiniteIteration)
            .map_err(|s| archsig_eval::EvalError::interrupted(s, "minimal negative derivation"))?;
        if inv.entity_params.len() != 1 || !inv.scalar_params.is_empty() {
            continue;
        }
        let (pname, pty) = &inv.entity_params[0];
        let Some(ent_tq) = resolve_entity_type_name(pty) else {
            continue;
        };
        let matching_subjects: Vec<(&String, &archsig_ir::model::IrSubject)> = snap
            .subjects
            .iter()
            .filter(|(_, s)| type_qname_matches(&s.type_qname, ent_tq))
            .map(|(k, s)| (k, s.as_ref()))
            .collect();
        if matching_subjects.is_empty() {
            continue;
        }
        let primary_idx = pick_primary_subject_index(
            ctx,
            snap_id,
            &matching_subjects,
            pname,
            inv.when_expr.as_ref(),
        )?;
        let (base_sid, base_subj) = matching_subjects[primary_idx];
        let anchors = collect_subject_anchors(ctx, base_subj);
        let same_entity_invs = collect_relevant_invs_for_type(oracle_invs, ent_tq);

        let pool = per_inv_candidates
            .get(&inv.qname)
            .cloned()
            .unwrap_or_default();

        // 1-slot minimal negative search first
        let mut found_neg: Option<BTreeMap<(String, String), IrValue>> = None;
        for ((s, f), val, _) in &pool {
            let mut ov = SnapshotOverlay::for_snapshot(snap_id);
            ov.insert_known((s.clone(), f.clone()), val.clone());
            if check_exclusive_violation(sctx, base_sid, &same_entity_invs, &inv.qname, &ov)? {
                let mut m = BTreeMap::new();
                m.insert((s.clone(), f.clone()), val.clone());
                found_neg = Some(m);
                break;
            }
        }
        // 2-slot minimal negative fallback (bounded over pool pairs on distinct fields)
        if found_neg.is_none() && pool.len() >= 2 {
            let cap = pool.len().min(16);
            'outer: for i in 0..cap {
                for j in (i + 1)..cap {
                    if pool[i].0 == pool[j].0 {
                        continue;
                    }
                    let mut ov = SnapshotOverlay::for_snapshot(snap_id);
                    ov.insert_known(pool[i].0.clone(), pool[i].1.clone());
                    ov.insert_known(pool[j].0.clone(), pool[j].1.clone());
                    if check_exclusive_violation(
                        sctx,
                        base_sid,
                        &same_entity_invs,
                        &inv.qname,
                        &ov,
                    )? {
                        let mut m = BTreeMap::new();
                        m.insert(pool[i].0.clone(), pool[i].1.clone());
                        m.insert(pool[j].0.clone(), pool[j].1.clone());
                        found_neg = Some(m);
                        break 'outer;
                    }
                }
            }
        }

        if let Some(neg_assigns) = found_neg {
            let mut ov = SnapshotOverlay::for_snapshot(snap_id);
            let mut when_parts = Vec::new();
            let mut obs_slots = BTreeSet::new();
            for ((s, f), v) in &neg_assigns {
                ov.insert_known((s.clone(), f.clone()), v.clone());
                when_parts.push(format!("{s}.{f} = {}", format_ir_value(v)));
                obs_slots.insert(format!("{s}.{f}"));
            }
            for (tq, fld) in &inv.support_fields {
                if type_qname_matches(tq, &base_subj.type_qname) {
                    obs_slots.insert(format!("{base_sid}.{fld}"));
                }
            }
            let mut given = snapshot_subject_display(snap, base_sid, Some(&ov));
            for ((s, f), v) in &neg_assigns {
                if s != base_sid {
                    given.insert(format!("{s}.{f}"), format_ir_value(v));
                }
            }
            let id = format!("TC-{:02}", *next_id_num);
            *next_id_num += 1;
            cases.push(DerivedTestCase {
                id,
                category: "minimal_negative".to_owned(),
                law_decl: inv.qname.clone(),
                subject_id: Some(base_sid.clone()),
                given,
                given_overlay: neg_assigns,
                when: format!("mutate {}", when_parts.join(", ")),
                then_expected_verdict: "refuted".to_owned(),
                then_detail: format!(
                    "exclusively violates `{}` on `{base_sid}` while all other checked invariants remain established",
                    inv.qname
                ),
                violated_invariants: vec![inv.qname.clone()],
                observed_slots: obs_slots.into_iter().collect(),
                source_anchors: anchors,
                evaluator_verified: true,
            });
        } else if !pool.is_empty() {
            omitted.push(OmittedTestCase {
                law_decl: inv.qname.clone(),
                category: "minimal_negative".to_owned(),
                reason_code: "no_exclusive_single_violation".to_owned(),
                detail: format!(
                    "could not isolate a single-invariant violation exclusively for `{}` within derived boundary pool",
                    inv.qname
                ),
            });
        }
    }
    Ok(())
}

fn derive_operation_guard_and_step_cases(
    sctx: &SuiteCtx<'_>,
    target_ops: &[&IrOperation],
    all_subjects: bool,
    acc: &mut SuiteAcc,
) -> archsig_eval::EvalResult<()> {
    let SuiteCtx {
        ctx,
        snap_id,
        snap,
        oracle_invs,
    } = *sctx;
    let SuiteAcc {
        cases,
        omitted,
        missing_slots,
        next_id_num,
        next_cov_id_num,
        ..
    } = acc;
    for op in target_ops {
        ctx.control
            .checkpoint(Checkpoint::FiniteIteration)
            .map_err(|s| archsig_eval::EvalError::interrupted(s, "operation guard derivation"))?;
        let ent_params: Vec<(&String, &str)> = op
            .params
            .iter()
            .filter_map(|(pn, pt)| resolve_entity_type_name(pt).map(|tq| (pn, tq)))
            .collect();
        let has_scalar = op.params.len() != ent_params.len();
        if ent_params.len() != 1 || has_scalar {
            omitted.push(OmittedTestCase {
                law_decl: op.qname.clone(),
                category: "operation_guard_and_transition".to_owned(),
                reason_code: "multi_or_scalar_param_operation".to_owned(),
                detail: format!(
                    "operation `{}` takes {} total param(s) ({} entity); single-entity operation derivation skipped",
                    op.qname,
                    op.params.len(),
                    ent_params.len()
                ),
            });
            continue;
        }
        let (op_pname, op_ent_tq) = ent_params[0];
        let matching_op_subjects: Vec<(&String, &archsig_ir::model::IrSubject)> = snap
            .subjects
            .iter()
            .filter(|(_, s)| type_qname_matches(&s.type_qname, op_ent_tq))
            .map(|(k, s)| (k, s.as_ref()))
            .collect();
        if matching_op_subjects.is_empty() {
            omitted.push(OmittedTestCase {
                law_decl: op.qname.clone(),
                category: "operation_guard_and_transition".to_owned(),
                reason_code: "no_matching_subject".to_owned(),
                detail: format!(
                    "no subject of type `{op_ent_tq}` found in snapshot `{snap_id}` for operation `{}`",
                    op.qname
                ),
            });
            continue;
        }
        let same_entity_invs = collect_relevant_invs_for_type(oracle_invs, op_ent_tq);
        let primary_op_idx = pick_primary_subject_index(
            ctx,
            snap_id,
            &matching_op_subjects,
            op_pname,
            op.when_expr.as_ref(),
        )?;
        let primary_op_sid = matching_op_subjects[primary_op_idx].0;
        let op_subjects: Vec<(&String, &archsig_ir::model::IrSubject)> = if all_subjects {
            let mut ordered = Vec::with_capacity(matching_op_subjects.len());
            ordered.push(matching_op_subjects[primary_op_idx]);
            for (i, pair) in matching_op_subjects.iter().enumerate() {
                if i != primary_op_idx {
                    ordered.push(*pair);
                }
            }
            ordered
        } else {
            vec![matching_op_subjects[primary_op_idx]]
        };

        for (base_sid, base_subj) in op_subjects {
            let is_primary_op = base_sid == primary_op_sid;
            let anchors = collect_subject_anchors(ctx, base_subj);

            let Some(when_expr) = &op.when_expr else {
                // ガードなし操作: スナップショット上で実行して事後状態を検算
                if let Some((post_ov, post_violated)) = simulate_operation_step(
                    sctx,
                    base_sid,
                    op,
                    op_pname,
                    None,
                    &same_entity_invs,
                    missing_slots,
                )? {
                    let expected = if post_violated.is_empty() {
                        "established"
                    } else {
                        "refuted"
                    };
                    let given = snapshot_subject_display(snap, base_sid, None);
                    let post_summary = format_post_state_summary(&post_ov);
                    let obs_slots: Vec<String> = op
                        .mutated_fields
                        .iter()
                        .chain(op.read_fields.iter())
                        .filter(|(tq, _)| type_qname_matches(tq, &base_subj.type_qname))
                        .map(|(_, f)| format!("{base_sid}.{f}"))
                        .collect::<BTreeSet<_>>()
                        .into_iter()
                        .collect();
                    let id = alloc_case_id(is_primary_op, next_id_num, next_cov_id_num);
                    cases.push(DerivedTestCase {
                        id,
                        category: "transition_sequence".to_owned(),
                        law_decl: op.qname.clone(),
                        subject_id: Some(base_sid.clone()),
                        given,
                        given_overlay: BTreeMap::new(),
                        when: format!("execute {}({base_sid})", op.name),
                        then_expected_verdict: expected.to_owned(),
                        then_detail: if post_violated.is_empty() {
                            format!(
                                "post-state ({post_summary}) after `{}` satisfies all checked invariants on `{base_sid}`",
                                op.qname
                            )
                        } else {
                            format!(
                                "post-state ({post_summary}) after `{}` violates: {}",
                                op.qname,
                                post_violated.join(", ")
                            )
                        },
                        violated_invariants: post_violated,
                        observed_slots: obs_slots,
                        source_anchors: anchors,
                        evaluator_verified: true,
                    });
                } else {
                    omitted.push(OmittedTestCase {
                        law_decl: op.qname.clone(),
                        category: "transition_sequence".to_owned(),
                        reason_code: "operation_step_undetermined".to_owned(),
                        detail: format!(
                            "unguarded operation `{}` could not be evaluated on `{snap_id}` due to unobserved or undetermined post-state",
                            op.qname
                        ),
                    });
                }
                continue;
            };

            // ガード付き操作: `when` 式から全関与スロットの境界点を抽出して guard_pass / guard_reject を導出
            let mut guard_cands: Vec<ExtractedPoint> = Vec::new();
            let mut had_unbounded = false;
            let mut local_missing = BTreeSet::new();
            let op_init_env = subject_eval_env(snap_id, base_sid, op_pname);
            let op_init_let_deps = BTreeMap::new();
            let op_bctx = BoundaryExtractCtx {
                ctx,
                snap_id,
                sid: base_sid,
                subj: base_subj,
                pname: op_pname,
            };
            let mut op_bacc = BoundaryExtractAcc {
                out: &mut guard_cands,
                had_unbounded: &mut had_unbounded,
                missing_slots: &mut local_missing,
            };
            extract_boundary_candidates_from_expr(
                &op_bctx,
                &op_init_env,
                &op_init_let_deps,
                when_expr,
                &mut op_bacc,
            )?;
            missing_slots.extend(local_missing.iter().cloned());

            // 関与スロット単位で guard_pass / guard_reject を追跡（複数条件ガードの残りフィールド欠落を防止）
            let mut guard_slots: BTreeSet<(String, String)> = BTreeSet::new();
            let mut pass_slots: BTreeSet<(String, String)> = BTreeSet::new();
            let mut reject_slots: BTreeSet<(String, String)> = BTreeSet::new();
            let mut any_pass_emitted = false;
            let mut any_reject_emitted = false;
            let mut had_undetermined_probe = false;

            // 導出した全重複排除済み境界・同値類候補を評価し、末尾のベーススナップショット自体は未到達時のフォールバックのみに使用する
            type GuardProbeOverlay = (Option<(String, String, IrValue)>, SnapshotOverlay);
            let mut probe_overlays: Vec<GuardProbeOverlay> = Vec::new();
            let mut seen_gc: BTreeSet<(String, String, String)> = BTreeSet::new();
            for (tsid, fld, val, _) in guard_cands {
                guard_slots.insert((tsid.clone(), fld.clone()));
                if seen_gc.insert((tsid.clone(), fld.clone(), format_ir_value(&val))) {
                    let mut ov = SnapshotOverlay::for_snapshot(snap_id);
                    ov.insert_known((tsid.clone(), fld.clone()), val.clone());
                    probe_overlays.push((Some((tsid, fld, val)), ov));
                }
            }
            probe_overlays.push((None, SnapshotOverlay::for_snapshot(snap_id)));

            for (mut_info, ov) in probe_overlays {
                let slot_key = mut_info.as_ref().map(|(ts, f, _)| (ts.clone(), f.clone()));
                let want_pass = match &slot_key {
                    Some(_) => true,
                    None => !any_pass_emitted,
                };
                let want_reject = match &slot_key {
                    Some(_) => true,
                    None => !any_reject_emitted,
                };
                if !want_pass && !want_reject {
                    continue;
                }

                let guard_res =
                    eval_operation_guard(ctx, snap_id, base_sid, op_pname, when_expr, &ov)?;
                match guard_res {
                    GuardEval::True if want_pass => {
                        if let Some((_post_ov, post_violated)) = simulate_operation_step(
                            sctx,
                            base_sid,
                            op,
                            op_pname,
                            Some(&ov),
                            &same_entity_invs,
                            &mut local_missing,
                        )? {
                            any_pass_emitted = true;
                            if let Some(k) = slot_key {
                                pass_slots.insert(k);
                            }
                            let mut given = snapshot_subject_display(snap, base_sid, Some(&ov));
                            let mut given_ov = BTreeMap::new();
                            let mut when_str = format!("execute {}({base_sid})", op.name);
                            let mut obs_set: BTreeSet<String> = op
                                .read_fields
                                .iter()
                                .chain(op.mutated_fields.iter())
                                .filter(|(tq, _)| type_qname_matches(tq, &base_subj.type_qname))
                                .map(|(_, f)| format!("{base_sid}.{f}"))
                                .collect();
                            if let Some((tsid, fld, val)) = mut_info {
                                if tsid != *base_sid {
                                    given.insert(format!("{tsid}.{fld}"), format_ir_value(&val));
                                }
                                obs_set.insert(format!("{tsid}.{fld}"));
                                when_str = format!(
                                    "set {tsid}.{fld} = {}; execute {}({base_sid})",
                                    format_ir_value(&val),
                                    op.name
                                );
                                given_ov.insert((tsid, fld), val);
                            }
                            let expected = if post_violated.is_empty() {
                                "established"
                            } else {
                                "refuted"
                            };
                            let id = alloc_case_id(is_primary_op, next_id_num, next_cov_id_num);
                            cases.push(DerivedTestCase {
                                id,
                                category: "guard_pass".to_owned(),
                                law_decl: op.qname.clone(),
                                subject_id: Some(base_sid.clone()),
                                given,
                                given_overlay: given_ov,
                                when: when_str,
                                then_expected_verdict: expected.to_owned(),
                                then_detail: if post_violated.is_empty() {
                                    format!(
                                        "`{}` guard passes and post-state preserves all checked invariants on `{base_sid}`",
                                        op.qname
                                    )
                                } else {
                                    format!(
                                        "`{}` guard passes but post-state violates: {}",
                                        op.qname,
                                        post_violated.join(", ")
                                    )
                                },
                                violated_invariants: post_violated,
                                observed_slots: obs_set.into_iter().collect(),
                                source_anchors: anchors.clone(),
                                evaluator_verified: true,
                            });
                        } else {
                            had_undetermined_probe = true;
                        }
                    }
                    GuardEval::False if want_reject => {
                        any_reject_emitted = true;
                        if let Some(k) = slot_key {
                            reject_slots.insert(k);
                        }
                        let mut given = snapshot_subject_display(snap, base_sid, Some(&ov));
                        let mut given_ov = BTreeMap::new();
                        let mut when_str = format!("attempt {}({base_sid})", op.name);
                        let mut obs_set: BTreeSet<String> = op
                            .read_fields
                            .iter()
                            .filter(|(tq, _)| type_qname_matches(tq, &base_subj.type_qname))
                            .map(|(_, f)| format!("{base_sid}.{f}"))
                            .collect();
                        if let Some((tsid, fld, val)) = mut_info {
                            if tsid != *base_sid {
                                given.insert(format!("{tsid}.{fld}"), format_ir_value(&val));
                            }
                            obs_set.insert(format!("{tsid}.{fld}"));
                            when_str = format!(
                                "set {tsid}.{fld} = {}; attempt {}({base_sid})",
                                format_ir_value(&val),
                                op.name
                            );
                            given_ov.insert((tsid, fld), val);
                        }
                        let id = alloc_case_id(is_primary_op, next_id_num, next_cov_id_num);
                        cases.push(DerivedTestCase {
                            id,
                            category: "guard_reject".to_owned(),
                            law_decl: op.qname.clone(),
                            subject_id: Some(base_sid.clone()),
                            given,
                            given_overlay: given_ov,
                            when: when_str,
                            then_expected_verdict: "guard_rejected".to_owned(),
                            then_detail: format!(
                                "`{}` `when` guard evaluates to false; operation must be rejected",
                                op.qname
                            ),
                            violated_invariants: Vec::new(),
                            observed_slots: obs_set.into_iter().collect(),
                            source_anchors: anchors.clone(),
                            evaluator_verified: true,
                        });
                    }
                    GuardEval::Missing(ms) => {
                        had_undetermined_probe = true;
                        local_missing.extend(ms);
                    }
                    _ => {}
                }
            }
            missing_slots.extend(local_missing.iter().cloned());

            let unreached_guard_slots: Vec<String> = guard_slots
                .iter()
                .filter(|k| !pass_slots.contains(*k) || !reject_slots.contains(*k))
                .map(|(s, f)| format!("{s}.{f}"))
                .collect();
            if !any_pass_emitted
                || !any_reject_emitted
                || !unreached_guard_slots.is_empty()
                || had_unbounded
                || had_undetermined_probe
            {
                let missing_kind = match (any_pass_emitted, any_reject_emitted) {
                    (false, false) => "guard_pass_and_reject",
                    (false, true) => "guard_pass",
                    (true, false) => "guard_reject",
                    (true, true) if !unreached_guard_slots.is_empty() => {
                        "guard_partial_field_coverage"
                    }
                    (true, true) if had_undetermined_probe => "guard_partial_undetermined_probe",
                    (true, true) => "guard_partial_unbounded_predicate",
                };
                let reason_code = if !local_missing.is_empty() {
                    "unobserved_dependency"
                } else if had_undetermined_probe {
                    "operation_step_undetermined"
                } else if had_unbounded
                    && any_pass_emitted
                    && any_reject_emitted
                    && unreached_guard_slots.is_empty()
                {
                    "partial_unbounded_or_nonlinear_predicate"
                } else if had_unbounded {
                    "unbounded_or_nonlinear_predicate"
                } else {
                    "guard_branch_not_reached"
                };
                let slot_note = if unreached_guard_slots.is_empty() {
                    String::new()
                } else {
                    format!(" [slots: {}]", unreached_guard_slots.join(", "))
                };
                omitted.push(OmittedTestCase {
                    law_decl: op.qname.clone(),
                    category: missing_kind.to_owned(),
                    reason_code: reason_code.to_owned(),
                    detail: format!(
                        "could not derive `{missing_kind}` case for guarded operation `{}` on `{base_sid}` ({reason_code}){slot_note}",
                        op.qname
                    ),
                });
            }
        }
    }
    Ok(())
}

pub(crate) enum GuardEval {
    True,
    False,
    Missing(BTreeSet<SlotKey>),
}

fn collect_relevant_invs_for_type<'a>(
    oracle_invs: &[&'a IrInvariant],
    ent_tq: &str,
) -> Vec<&'a IrInvariant> {
    oracle_invs
        .iter()
        .copied()
        .filter(|inv| {
            inv.entity_params.is_empty()
                || inv.entity_params.iter().any(|(_, ty)| {
                    resolve_entity_type_name(ty).is_some_and(|tq| type_qname_matches(tq, ent_tq))
                })
                || inv
                    .support_fields
                    .iter()
                    .any(|(tq, _)| type_qname_matches(tq, ent_tq))
        })
        .collect()
}

pub(crate) fn evaluate_entity_invariants_for_subject(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    sid: &str,
    invs: &[&IrInvariant],
    overlay: Option<&SnapshotOverlay>,
) -> archsig_eval::EvalResult<Vec<archsig_eval::verify_eval::InvariantEvalOutcome>> {
    let subj_type = ctx
        .ir
        .object_model
        .snapshots
        .get(snap_id)
        .and_then(|s| s.subjects.get(sid))
        .map(|s| s.type_qname.as_str())
        .unwrap_or("");
    let mut out = Vec::with_capacity(invs.len());
    for inv in invs {
        let matching_params: Vec<&str> = inv
            .entity_params
            .iter()
            .filter_map(|(pn, ty)| {
                resolve_entity_type_name(ty)
                    .filter(|tq| type_qname_matches(tq, subj_type))
                    .map(|_| pn.as_str())
            })
            .collect();
        if matching_params.is_empty() {
            // `Ref<T>` 経由の他エンティティ不変条件または 0 引数全称不変条件
            let recs = evaluate_invariants(
                ctx.ir,
                &VerifyEvalOptions {
                    snapshot: Some(snap_id.to_owned()),
                    targets: vec![inv.qname.clone()],
                    bindings: BTreeMap::new(),
                    overlay: overlay.cloned(),
                    excluded_subjects: None,
                },
                Some(ctx.control),
            )?;
            out.extend(recs);
        } else if matching_params.len() == 1 {
            // 単一エンティティ不変条件（完全束縛）または複数エンティティ不変条件（対象引数のみ部分束縛）
            let mut bindings = BTreeMap::new();
            bindings.insert(
                matching_params[0].to_owned(),
                (snap_id.to_owned(), sid.to_owned()),
            );
            let recs = evaluate_invariants(
                ctx.ir,
                &VerifyEvalOptions {
                    snapshot: Some(snap_id.to_owned()),
                    targets: vec![inv.qname.clone()],
                    bindings,
                    overlay: overlay.cloned(),
                    excluded_subjects: None,
                },
                Some(ctx.control),
            )?;
            out.extend(recs);
        } else {
            // 同一エンティティ型の引数を複数持つ不変条件（例: `(a: Account, b: Account)`）:
            // 各引数位置へ `sid` を部分束縛した結果を Refuted > Undetermined > Established で統合する。
            let mut merged: Option<archsig_eval::verify_eval::InvariantEvalOutcome> = None;
            let mut merged_missing: BTreeSet<SlotKey> = BTreeSet::new();
            for pname in matching_params {
                let mut bindings = BTreeMap::new();
                bindings.insert(pname.to_owned(), (snap_id.to_owned(), sid.to_owned()));
                let recs = evaluate_invariants(
                    ctx.ir,
                    &VerifyEvalOptions {
                        snapshot: Some(snap_id.to_owned()),
                        targets: vec![inv.qname.clone()],
                        bindings,
                        overlay: overlay.cloned(),
                        excluded_subjects: None,
                    },
                    Some(ctx.control),
                )?;
                for rec in recs {
                    if let InvariantStatus::Undetermined {
                        missing_slots: ms, ..
                    } = &rec.status
                    {
                        merged_missing.extend(ms.iter().cloned());
                    }
                    let replace = match (&merged, &rec.status) {
                        (None, _) => true,
                        (Some(cur), InvariantStatus::Refuted { .. }) => {
                            !matches!(cur.status, InvariantStatus::Refuted { .. })
                        }
                        (Some(cur), InvariantStatus::Undetermined { .. }) => {
                            matches!(cur.status, InvariantStatus::Established { .. })
                        }
                        (Some(_), InvariantStatus::Established { .. }) => false,
                    };
                    if replace {
                        merged = Some(rec);
                    }
                }
            }
            if let Some(mut final_rec) = merged {
                if let InvariantStatus::Undetermined {
                    ref mut missing_slots,
                    ..
                } = final_rec.status
                {
                    missing_slots.extend(merged_missing);
                }
                out.push(final_rec);
            }
        }
    }
    Ok(out)
}

pub(crate) fn eval_operation_guard(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    sid: &str,
    pname: &str,
    when_expr: &TypedExpr,
    overlay: &SnapshotOverlay,
) -> archsig_eval::EvalResult<GuardEval> {
    let ev_ctx = EvalCtx {
        ir: ctx.ir,
        snapshot_id: snap_id,
        overlay: Some(overlay),
        post_overlay: None,
        control: Some(ctx.control),
        excluded_subjects: None,
    };
    let env = subject_eval_env(snap_id, sid, pname);
    let mut trace = EvalTrace::default();
    match eval_expr(&ev_ctx, when_expr, &env, &mut trace, 0)? {
        EvalVal::Known(IrValue::Bool(true)) => Ok(GuardEval::True),
        EvalVal::Known(IrValue::Bool(false)) => Ok(GuardEval::False),
        EvalVal::Unknown { missing_slots } => Ok(GuardEval::Missing(missing_slots)),
        EvalVal::Known(other) => Err(archsig_eval::EvalError::invalid(format!(
            "operation `when` guard evaluated to non-Bool value `{}`",
            format_ir_value(&other)
        ))),
    }
}

type SlotAssignMap = BTreeMap<(String, String), IrValue>;
type OpSimOutcome = (SlotAssignMap, Vec<String>);

fn type_contains_ref_or_entity(ty: &ResolvedType) -> bool {
    match ty {
        ResolvedType::Ref(_) | ResolvedType::Entity(_) | ResolvedType::Owned { .. } => true,
        ResolvedType::Tuple(items) => items.iter().any(type_contains_ref_or_entity),
        ResolvedType::List(inner) | ResolvedType::Set(inner) | ResolvedType::Option(inner) => {
            type_contains_ref_or_entity(inner)
        }
        ResolvedType::Map(k, v) => type_contains_ref_or_entity(k) || type_contains_ref_or_entity(v),
        ResolvedType::Fn { params, ret } => {
            params.iter().any(type_contains_ref_or_entity) || type_contains_ref_or_entity(ret)
        }
        ResolvedType::Unit
        | ResolvedType::Bool
        | ResolvedType::Text
        | ResolvedType::Z
        | ResolvedType::Q
        | ResolvedType::Fp(_)
        | ResolvedType::Data(_)
        | ResolvedType::Arrow(_) => false,
    }
}

fn expr_may_reference_other_subjects(ctx: &CompileCtx<'_>, expr: &TypedExpr, depth: usize) -> bool {
    if depth >= 8 {
        return true;
    }
    match &expr.kind {
        TypedExprKind::Quant { .. } | TypedExprKind::OwnedAll { .. } => true,
        TypedExprKind::FnCall { .. } => true,
        TypedExprKind::ViewCall { view_qname, args } => {
            if args
                .iter()
                .any(|a| expr_may_reference_other_subjects(ctx, a, depth + 1))
            {
                return true;
            }
            match ctx.ir.visibility_cover.views.get(view_qname) {
                Some(v) => expr_may_reference_other_subjects(ctx, &v.body, depth + 1),
                None => true,
            }
        }
        TypedExprKind::FieldAccess { target, .. } => {
            type_contains_ref_or_entity(&expr.ty)
                || expr_may_reference_other_subjects(ctx, target, depth + 1)
        }
        TypedExprKind::Some(inner)
        | TypedExprKind::Count(inner)
        | TypedExprKind::Sum(inner)
        | TypedExprKind::Rem { expr: inner, .. }
        | TypedExprKind::TupleIndex { target: inner, .. }
        | TypedExprKind::Pow { base: inner, .. }
        | TypedExprKind::Unary { expr: inner, .. } => {
            expr_may_reference_other_subjects(ctx, inner, depth + 1)
        }
        TypedExprKind::Ctor { args, .. }
        | TypedExprKind::Tuple(args)
        | TypedExprKind::ListLit(args)
        | TypedExprKind::SetLit(args) => args
            .iter()
            .any(|a| expr_may_reference_other_subjects(ctx, a, depth + 1)),
        TypedExprKind::ListComp {
            elem, iter, filter, ..
        }
        | TypedExprKind::SetComp {
            elem, iter, filter, ..
        } => {
            expr_may_reference_other_subjects(ctx, elem, depth + 1)
                || expr_may_reference_other_subjects(ctx, iter, depth + 1)
                || filter
                    .as_ref()
                    .is_some_and(|f| expr_may_reference_other_subjects(ctx, f, depth + 1))
        }
        TypedExprKind::Index { target, index } => {
            expr_may_reference_other_subjects(ctx, target, depth + 1)
                || expr_may_reference_other_subjects(ctx, index, depth + 1)
        }
        TypedExprKind::Binary { lhs, rhs, .. } => {
            expr_may_reference_other_subjects(ctx, lhs, depth + 1)
                || expr_may_reference_other_subjects(ctx, rhs, depth + 1)
        }
        TypedExprKind::Let { value, body, .. } => {
            expr_may_reference_other_subjects(ctx, value, depth + 1)
                || expr_may_reference_other_subjects(ctx, body, depth + 1)
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_may_reference_other_subjects(ctx, cond, depth + 1)
                || expr_may_reference_other_subjects(ctx, then_branch, depth + 1)
                || expr_may_reference_other_subjects(ctx, else_branch, depth + 1)
        }
        TypedExprKind::Match { scrutinee, arms } => {
            expr_may_reference_other_subjects(ctx, scrutinee, depth + 1)
                || arms
                    .iter()
                    .any(|arm| expr_may_reference_other_subjects(ctx, &arm.body, depth + 1))
        }
        TypedExprKind::Unit
        | TypedExprKind::Bool(_)
        | TypedExprKind::String(_)
        | TypedExprKind::Int(_)
        | TypedExprKind::Rat { .. }
        | TypedExprKind::Fp { .. }
        | TypedExprKind::None
        | TypedExprKind::Var(_) => false,
    }
}

fn invariant_may_reference_other_subjects(ctx: &CompileCtx<'_>, inv: &IrInvariant) -> bool {
    if inv.entity_params.len() != 1 {
        return true;
    }
    for (sup_tq, sup_fld) in &inv.support_fields {
        let is_ref_field = ctx
            .ir
            .object_model
            .entities
            .iter()
            .find(|(k, _)| type_qname_matches(k, sup_tq))
            .and_then(|(_, ent)| ent.fields.iter().find(|f| f.name == *sup_fld))
            .is_some_and(|f| type_contains_ref_or_entity(&f.ty));
        if is_ref_field {
            return true;
        }
    }
    expr_may_reference_other_subjects(ctx, &inv.body, 0)
        || inv
            .when_expr
            .as_ref()
            .is_some_and(|w| expr_may_reference_other_subjects(ctx, w, 0))
}

fn evaluate_invariants_for_overlay(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    snap: &IrSnapshot,
    base_sid: &str,
    same_entity_invs: &[&IrInvariant],
    oracle_invs: &[&IrInvariant],
    ov: &SnapshotOverlay,
) -> archsig_eval::EvalResult<Vec<archsig_eval::verify_eval::InvariantEvalOutcome>> {
    let mut eval_out = Vec::new();
    let mut global_evaluated: BTreeSet<&str> = BTreeSet::new();
    let mut local_base: Vec<&IrInvariant> = Vec::new();

    for &inv in same_entity_invs {
        if invariant_may_reference_other_subjects(ctx, inv) {
            if global_evaluated.insert(inv.qname.as_str()) {
                let recs = evaluate_invariants(
                    ctx.ir,
                    &VerifyEvalOptions {
                        snapshot: Some(snap_id.to_owned()),
                        targets: vec![inv.qname.clone()],
                        bindings: BTreeMap::new(),
                        overlay: Some(ov.clone()),
                        excluded_subjects: None,
                    },
                    Some(ctx.control),
                )?;
                eval_out.extend(recs);
            }
        } else {
            local_base.push(inv);
        }
    }
    if !local_base.is_empty() {
        let base_out =
            evaluate_entity_invariants_for_subject(ctx, snap_id, base_sid, &local_base, Some(ov))?;
        eval_out.extend(base_out);
    }

    let mut other_sids: BTreeSet<&str> = BTreeSet::new();
    for (tsid, _) in ov.override_keys() {
        if tsid != base_sid {
            other_sids.insert(tsid.as_str());
        }
    }
    for tsid in other_sids {
        if let Some(ref_subj) = snap.subjects.get(tsid) {
            let ref_invs = collect_relevant_invs_for_type(oracle_invs, &ref_subj.type_qname);
            let mut local_ref: Vec<&IrInvariant> = Vec::new();
            for inv in ref_invs {
                if invariant_may_reference_other_subjects(ctx, inv) {
                    if global_evaluated.insert(inv.qname.as_str()) {
                        let recs = evaluate_invariants(
                            ctx.ir,
                            &VerifyEvalOptions {
                                snapshot: Some(snap_id.to_owned()),
                                targets: vec![inv.qname.clone()],
                                bindings: BTreeMap::new(),
                                overlay: Some(ov.clone()),
                                excluded_subjects: None,
                            },
                            Some(ctx.control),
                        )?;
                        eval_out.extend(recs);
                    }
                } else {
                    local_ref.push(inv);
                }
            }
            if !local_ref.is_empty() {
                let ref_out = evaluate_entity_invariants_for_subject(
                    ctx,
                    snap_id,
                    tsid,
                    &local_ref,
                    Some(ov),
                )?;
                eval_out.extend(ref_out);
            }
        }
    }
    Ok(eval_out)
}

fn simulate_operation_step(
    sctx: &SuiteCtx<'_>,
    sid: &str,
    op: &IrOperation,
    pname: &str,
    pre_overlay: Option<&SnapshotOverlay>,
    same_entity_invs: &[&IrInvariant],
    missing_slots: &mut BTreeSet<SlotKey>,
) -> archsig_eval::EvalResult<Option<OpSimOutcome>> {
    let SuiteCtx {
        ctx,
        snap_id,
        snap,
        oracle_invs,
    } = *sctx;
    let ev_ctx = EvalCtx {
        ir: ctx.ir,
        snapshot_id: snap_id,
        overlay: pre_overlay,
        post_overlay: None,
        control: Some(ctx.control),
        excluded_subjects: None,
    };
    let env = subject_eval_env(snap_id, sid, pname);
    let mut post_ov = pre_overlay
        .cloned()
        .unwrap_or_else(|| SnapshotOverlay::for_snapshot(snap_id));
    let mut post_map = BTreeMap::new();
    for pa in &op.post_assigns {
        let mut trace = EvalTrace::default();
        match eval_expr(&ev_ctx, &pa.value, &env, &mut trace, 0)? {
            EvalVal::Known(val) => {
                post_ov.insert_known((sid.to_owned(), pa.field.clone()), val.clone());
                post_map.insert((sid.to_owned(), pa.field.clone()), val);
            }
            EvalVal::Unknown { missing_slots: ms } => {
                missing_slots.extend(ms);
                return Ok(None);
            }
        }
    }
    let eval_out = evaluate_invariants_for_overlay(
        ctx,
        snap_id,
        snap,
        sid,
        same_entity_invs,
        oracle_invs,
        &post_ov,
    )?;
    let mut violated_set = BTreeSet::new();
    for rec in &eval_out {
        match &rec.status {
            InvariantStatus::Refuted { .. } => {
                violated_set.insert(rec.qname.clone());
            }
            InvariantStatus::Undetermined {
                missing_slots: ms, ..
            } => {
                missing_slots.extend(ms.iter().cloned());
                return Ok(None);
            }
            InvariantStatus::Established { .. } => {}
        }
    }
    Ok(Some((post_map, violated_set.into_iter().collect())))
}

fn derive_minimal_transition_sequences(
    sctx: &SuiteCtx<'_>,
    target_ops: &[&IrOperation],
    acc: &mut SuiteAcc,
) -> archsig_eval::EvalResult<()> {
    let SuiteCtx {
        ctx,
        snap_id,
        snap,
        oracle_invs: target_invs,
    } = *sctx;
    let SuiteAcc {
        cases,
        missing_slots,
        next_id_num,
        ..
    } = acc;
    // 同一エンティティ上の単一エンティティ操作群で 2 ステップ以上の到達遷移列（またはガード遷移到達）を探索
    let mut ops_by_ent: BTreeMap<String, Vec<(&IrOperation, &str)>> = BTreeMap::new();
    for op in target_ops {
        if op.params.len() == 1
            && let Some(tq) = resolve_entity_type_name(&op.params[0].1)
        {
            ops_by_ent
                .entry(tq.to_owned())
                .or_default()
                .push((op, op.params[0].0.as_str()));
        }
    }
    for (ent_tq, ops) in ops_by_ent {
        if ops.len() < 2 {
            continue;
        }
        let Some((base_sid, base_subj)) = snap
            .subjects
            .iter()
            .find(|(_, s)| type_qname_matches(&s.type_qname, &ent_tq))
        else {
            continue;
        };
        let anchors = collect_subject_anchors(ctx, base_subj);
        let same_entity_invs = collect_relevant_invs_for_type(target_invs, &ent_tq);
        let init_ov = SnapshotOverlay::for_snapshot(snap_id);
        let mut queue: VecDeque<(SnapshotOverlay, Vec<String>, SlotAssignMap)> = VecDeque::new();
        let mut visited: BTreeSet<String> = BTreeSet::new();
        let init_key = overlay_state_key(snap, base_sid, &init_ov);
        visited.insert(init_key);
        queue.push_back((init_ov, Vec::new(), BTreeMap::new()));

        let mut covered_multi_step = false;
        let max_states = 64usize;
        let max_depth = 3usize;
        while let Some((cur_ov, path, acc_post)) = queue.pop_front() {
            ctx.control
                .checkpoint(Checkpoint::FiniteIteration)
                .map_err(|s| {
                    archsig_eval::EvalError::interrupted(s, "transition sequence derivation")
                })?;
            if path.len() >= max_depth || visited.len() >= max_states || covered_multi_step {
                break;
            }
            for &(op, pname) in &ops {
                if let Some(w) = &op.when_expr {
                    match eval_operation_guard(ctx, snap_id, base_sid, pname, w, &cur_ov)? {
                        GuardEval::True => {}
                        GuardEval::False => continue,
                        GuardEval::Missing(ms) => {
                            missing_slots.extend(ms);
                            continue;
                        }
                    }
                }
                let Some((post_map, post_violated)) = simulate_operation_step(
                    sctx,
                    base_sid,
                    op,
                    pname,
                    Some(&cur_ov),
                    &same_entity_invs,
                    missing_slots,
                )?
                else {
                    continue;
                };
                let mut next_ov = cur_ov.clone();
                let mut next_acc_post = acc_post.clone();
                for ((s, f), v) in &post_map {
                    next_ov.insert_known((s.clone(), f.clone()), v.clone());
                    next_acc_post.insert((s.clone(), f.clone()), v.clone());
                }
                let mut next_path = path.clone();
                next_path.push(op.name.clone());
                let skey = overlay_state_key(snap, base_sid, &next_ov);
                if next_path.len() >= 2 && !covered_multi_step {
                    covered_multi_step = true;
                    let given = snapshot_subject_display(snap, base_sid, None);
                    let post_summary = format_post_state_summary(&next_acc_post);
                    let expected = if post_violated.is_empty() {
                        "established"
                    } else {
                        "refuted"
                    };
                    let obs_slots: Vec<String> = next_acc_post
                        .keys()
                        .map(|(s, f)| format!("{s}.{f}"))
                        .collect();
                    let id = format!("TC-{:02}", *next_id_num);
                    *next_id_num += 1;
                    cases.push(DerivedTestCase {
                        id,
                        category: "transition_sequence".to_owned(),
                        law_decl: op.qname.clone(),
                        subject_id: Some(base_sid.clone()),
                        given,
                        given_overlay: BTreeMap::new(),
                        when: format!("sequence [{}] on {base_sid}", next_path.join(" -> ")),
                        then_expected_verdict: expected.to_owned(),
                        then_detail: if post_violated.is_empty() {
                            format!(
                                "multi-step sequence [{}] (post: {post_summary}) final post-state satisfies all checked invariants on `{base_sid}`",
                                next_path.join(" -> ")
                            )
                        } else {
                            format!(
                                "multi-step sequence [{}] (post: {post_summary}) violates: {}",
                                next_path.join(" -> "),
                                post_violated.join(", ")
                            )
                        },
                        violated_invariants: post_violated,
                        observed_slots: obs_slots,
                        source_anchors: anchors.clone(),
                        evaluator_verified: true,
                    });
                    break;
                }
                if visited.insert(skey) && visited.len() < max_states {
                    queue.push_back((next_ov, next_path, next_acc_post));
                }
            }
        }
    }
    Ok(())
}

fn overlay_state_key(snap: &IrSnapshot, sid: &str, ov: &SnapshotOverlay) -> String {
    let disp = snapshot_subject_display(snap, sid, Some(ov));
    disp.into_iter()
        .map(|(k, v)| format!("{k}={v}"))
        .collect::<Vec<_>>()
        .join(";")
}

fn check_exclusive_violation(
    sctx: &SuiteCtx<'_>,
    sid: &str,
    same_entity_invs: &[&IrInvariant],
    target_inv_qname: &str,
    ov: &SnapshotOverlay,
) -> archsig_eval::EvalResult<bool> {
    let eval_out = evaluate_invariants_for_overlay(
        sctx.ctx,
        sctx.snap_id,
        sctx.snap,
        sid,
        same_entity_invs,
        sctx.oracle_invs,
        ov,
    )?;
    let mut target_refuted = false;
    for rec in &eval_out {
        if rec.qname == target_inv_qname {
            if matches!(rec.status, InvariantStatus::Refuted { .. }) {
                target_refuted = true;
            } else {
                return Ok(false);
            }
        } else if !matches!(rec.status, InvariantStatus::Established { .. }) {
            return Ok(false);
        }
    }
    Ok(target_refuted)
}
