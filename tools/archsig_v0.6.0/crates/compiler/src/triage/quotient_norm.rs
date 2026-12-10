//! `triage --aliases` 用：ガード付き単項操作の全域化商区間（構成 9.19・定理 9.5/9.20）と
//! 保存切断・冪等正規化・端点観測核 $K_Y$（定理 9.8/9.21/15.4/15.12）を統合評価する。

use crate::inv_support::{collect_direct_param_fields, entity_matches_qname};
use crate::plan_obs::interp_lower::resolve_entity_type_name;
use crate::shigure_bridge::{
    CompileCtx, eval_err_to_ir, run_shigure_guarded, slot_keys_to_missing_slots,
};
use archsig_eval::expr::{EvalCtx, eval_expr};
use archsig_eval::value_ops::EvalTrace;
use archsig_eval::{EvalError, EvalVal, SlotKey, format_ir_value};
use archsig_ir::model::{FieldState, IrAliasCandidate, IrExpose, IrOperation, IrSnapshot, IrValue};
use archsig_ir::{
    CandidateEntry, Finding, FindingCode, FindingKind, IrExposeClause, IrResult, MissingSlot,
    ResourceLimitInfo, Severity, SnapshotOverlay, SourceLocation, TypedExpr, UndeterminedCode,
    Verdict, WireJson, provenance_to_location,
};
use archsig_shigure::algebra::poly::AlgebraError;
use archsig_shigure::algebra::quotient_norm::{
    PartialConflictReason, PartialOpSystem, PartialUnaryOp, analyze_normalization_section,
    analyze_totalized_quotient,
};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

pub(crate) enum QuotientAugmentOutcome {
    Ok,
    Interrupted(archsig_common::control::Signal, String),
    Undetermined {
        code: UndeterminedCode,
        limit_info: Option<ResourceLimitInfo>,
        detail: String,
        missing_slots: Vec<MissingSlot>,
    },
}

pub(crate) type CompoundExposeRead<'a> = (&'a IrExpose, usize, &'a TypedExpr, &'a str, &'a str);

pub(crate) struct QuotientAugmentArgs<'a> {
    pub(crate) snap: &'a IrSnapshot,
    pub(crate) snap_id: &'a str,
    pub(crate) aliases: &'a [IrAliasCandidate],
    pub(crate) filter_fields: &'a BTreeSet<(String, String)>,
    pub(crate) compound_expose_reads: &'a [CompoundExposeRead<'a>],
    pub(crate) has_explicit_filter: bool,
}

pub(crate) struct QuotientAugmentOut<'a> {
    pub(crate) verdict: &'a mut Verdict,
    pub(crate) findings: &'a mut Vec<Finding>,
    pub(crate) candidates: &'a mut Vec<CandidateEntry>,
    pub(crate) certificates: &'a mut BTreeMap<String, WireJson>,
    pub(crate) reeval_ok: &'a mut bool,
}

pub(crate) fn augment_triage_aliases_with_quotient_norm(
    ctx: &CompileCtx<'_>,
    args: QuotientAugmentArgs<'_>,
    out: QuotientAugmentOut<'_>,
) -> IrResult<QuotientAugmentOutcome> {
    let QuotientAugmentArgs {
        snap,
        snap_id,
        aliases,
        filter_fields,
        compound_expose_reads,
        has_explicit_filter,
    } = args;
    let QuotientAugmentOut {
        verdict,
        findings,
        candidates,
        certificates,
        reeval_ok,
    } = out;
    let mut unary_ops_by_sort: BTreeMap<String, Vec<&IrOperation>> = BTreeMap::new();
    for sort in snap.subjects_by_type.keys() {
        let mut ops: Vec<&IrOperation> = ctx
            .ir
            .operation_system
            .operations
            .values()
            .filter(|op| {
                op.params.len() == 1
                    && resolve_entity_type_name(&op.params[0].1)
                        .is_some_and(|tq| entity_matches_qname(sort, tq))
            })
            .collect();
        ops.sort_by(|a, b| a.qname.cmp(&b.qname));
        if !ops.is_empty() {
            unary_ops_by_sort.insert(sort.clone(), ops);
        }
    }
    if unary_ops_by_sort.is_empty() {
        return Ok(QuotientAugmentOutcome::Ok);
    }

    let limits = ctx.ir.limits.clone();
    let mut q_reports_json = BTreeMap::new();
    let mut n_reports_json = BTreeMap::new();
    let mut missing_keys: BTreeSet<SlotKey> = BTreeSet::new();

    for (sort, ops) in unary_ops_by_sort {
        let Some(subj_ids) = snap.subjects_by_type.get(&sort) else {
            continue;
        };
        if subj_ids.is_empty() {
            continue;
        }
        let anchor_id = &subj_ids[0];
        let Some(obs_spec) = determine_obs_spec(
            ctx,
            &ObsSpecQuery {
                snap,
                sort: &sort,
                subj_ids,
                ops: &ops,
                filter_fields,
                compound_expose_reads,
                has_explicit_filter,
            },
        ) else {
            // Explicit filter selected no observations on this sort: do not leak unrequested exposes.
            continue;
        };
        let relevant_fields = collect_relevant_fields(&ops, &obs_spec);

        let sys_res = match build_partial_op_system_for_sort(
            ctx,
            &PartialSortBuildArgs {
                snap,
                snap_id,
                sort: &sort,
                subj_ids,
                anchor_id,
                ops: &ops,
                aliases,
                obs_spec: &obs_spec,
                relevant_fields: &relevant_fields,
            },
            &mut missing_keys,
        ) {
            Ok(res) => res,
            Err(EvalError::Interrupted { signal, detail }) => {
                return Ok(QuotientAugmentOutcome::Interrupted(signal, detail));
            }
            Err(EvalError::Undetermined {
                code,
                limit_info,
                detail,
                missing_slots: ms,
                ..
            }) => {
                let missing_slots = if ms.is_empty() {
                    Vec::new()
                } else {
                    slot_keys_to_missing_slots(ctx.ir, snap_id, &ms)
                };
                return Ok(QuotientAugmentOutcome::Undetermined {
                    code,
                    limit_info,
                    detail,
                    missing_slots,
                });
            }
            Err(e) => return Err(eval_err_to_ir(e)),
        };
        let Some(sys) = sys_res else {
            if !missing_keys.is_empty() {
                let missing_slots = slot_keys_to_missing_slots(ctx.ir, snap_id, &missing_keys);
                return Ok(QuotientAugmentOutcome::Undetermined {
                    code: UndeterminedCode::UnobservedDependency,
                    limit_info: None,
                    detail: format!(
                        "guarded unary operation on sort `{sort}` depends on unobserved slot(s)"
                    ),
                    missing_slots,
                });
            }
            return Ok(QuotientAugmentOutcome::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: format!("could not build finite partial operation system on sort `{sort}`"),
                missing_slots: Vec::new(),
            });
        };
        let mut sort_locs: Vec<SourceLocation> = Vec::new();
        for a in aliases {
            if let Some(loc) = provenance_to_location(&a.provenance) {
                sort_locs.push(loc);
            }
        }
        for sid in subj_ids {
            if let Some(subj) = snap.subjects.get(sid)
                && let Some(loc) = provenance_to_location(&subj.provenance)
            {
                sort_locs.push(loc);
            }
        }

        let q_report = match run_shigure_guarded(ctx.ir, ctx.control, || {
            analyze_totalized_quotient(&sys, &limits)
        }) {
            Ok(Ok(r)) => r,
            Ok(Err(AlgebraError::Cancelled { signal, detail })) => {
                return Ok(QuotientAugmentOutcome::Interrupted(signal, detail));
            }
            Ok(Err(AlgebraError::ResourceLimitExceeded {
                limit_name,
                limit,
                observed,
                detail,
            })) => {
                return Ok(QuotientAugmentOutcome::Undetermined {
                    code: UndeterminedCode::ResourceLimitExceeded,
                    limit_info: Some(ResourceLimitInfo::new(limit_name, limit, observed)),
                    detail,
                    missing_slots: Vec::new(),
                });
            }
            Ok(Err(e)) => {
                return Ok(QuotientAugmentOutcome::Undetermined {
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    limit_info: None,
                    detail: e.to_string(),
                    missing_slots: Vec::new(),
                });
            }
            Err(EvalError::Interrupted { signal, detail }) => {
                return Ok(QuotientAugmentOutcome::Interrupted(signal, detail));
            }
            Err(e) => return Err(eval_err_to_ir(e)),
        };
        if !q_report.quotient_verified {
            return Ok(QuotientAugmentOutcome::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: format!(
                    "totalized quotient reevaluation verification failed on sort `{sort}`"
                ),
                missing_slots: Vec::new(),
            });
        }
        *reeval_ok = *reeval_ok && q_report.quotient_verified;
        q_reports_json.insert(sort.clone(), q_report.to_json(&sys.states));

        if !q_report.interval_nonempty {
            if let Some(conflict) = &q_report.conflict {
                *verdict = Verdict::Refuted;
                let reason_str = match conflict.reason {
                    PartialConflictReason::GuardDomainMismatch => "guard_domain_mismatch",
                    PartialConflictReason::ObservationMismatch => "observation_mismatch",
                };
                findings.push(Finding {
                    id: format!("triage.quotient.conflict.{sort}"),
                    kind: FindingKind::Obstruction,
                    severity: Severity::Blocking,
                    code: FindingCode::Domain(
                        archsig_ir::DomainFindingCode::GuardedOpDomainConflict,
                    ),
                    title: format!(
                        "alias quotient conflict on `{sort}` between `{}` and `{}`",
                        conflict.lhs_state, conflict.rhs_state
                    ),
                    detail: WireJson::obj([
                        ("lhs_state", WireJson::Str(conflict.lhs_state.clone())),
                        ("rhs_state", WireJson::Str(conflict.rhs_state.clone())),
                        ("reason", WireJson::Str(reason_str.to_owned())),
                        (
                            "word",
                            WireJson::Arr(
                                conflict.word.iter().cloned().map(WireJson::Str).collect(),
                            ),
                        ),
                        ("lhs_defined", WireJson::Bool(conflict.lhs_defined)),
                        ("rhs_defined", WireJson::Bool(conflict.rhs_defined)),
                        ("verified", WireJson::Bool(q_report.quotient_verified)),
                    ]),
                    locations: sort_locs.clone(),
                });
            }
            continue;
        }

        let target_classes = if sys.requests.is_empty() {
            &q_report.obs_equiv_classes
        } else {
            &q_report.req_congruence_classes
        };
        if target_classes.iter().all(|g| g.len() <= 1) {
            continue;
        }

        let n_report = match run_shigure_guarded(ctx.ir, ctx.control, || {
            analyze_normalization_section(&sys, target_classes, None, &limits)
        }) {
            Ok(Ok(r)) => r,
            Ok(Err(AlgebraError::Cancelled { signal, detail })) => {
                return Ok(QuotientAugmentOutcome::Interrupted(signal, detail));
            }
            Ok(Err(AlgebraError::ResourceLimitExceeded {
                limit_name,
                limit,
                observed,
                detail,
            })) => {
                return Ok(QuotientAugmentOutcome::Undetermined {
                    code: UndeterminedCode::ResourceLimitExceeded,
                    limit_info: Some(ResourceLimitInfo::new(limit_name, limit, observed)),
                    detail,
                    missing_slots: Vec::new(),
                });
            }
            Ok(Err(e)) => {
                return Ok(QuotientAugmentOutcome::Undetermined {
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    limit_info: None,
                    detail: e.to_string(),
                    missing_slots: Vec::new(),
                });
            }
            Err(EvalError::Interrupted { signal, detail }) => {
                return Ok(QuotientAugmentOutcome::Interrupted(signal, detail));
            }
            Err(e) => return Err(eval_err_to_ir(e)),
        };
        if !n_report.verified {
            return Ok(QuotientAugmentOutcome::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: format!(
                    "normalization section idempotent reevaluation failed on sort `{sort}`"
                ),
                missing_slots: Vec::new(),
            });
        }
        *reeval_ok = *reeval_ok && n_report.verified;
        n_reports_json.insert(sort.clone(), n_report.to_json());

        if !n_report.section_exists {
            if let Some(obs_w) = &n_report.section_obstruction {
                findings.push(Finding {
                    id: format!("triage.normalization.missing.{sort}"),
                    kind: FindingKind::Obstruction,
                    severity: Severity::Warning,
                    code: FindingCode::Domain(
                        archsig_ir::DomainFindingCode::NormalizationSectionMissing,
                    ),
                    title: format!("quotient on `{sort}` lacks a preserving normalization section"),
                    detail: WireJson::obj([
                        ("class_index", WireJson::Nat(obs_w.class_index as u64)),
                        (
                            "candidate_states",
                            WireJson::Arr(
                                obs_w
                                    .candidate_states
                                    .iter()
                                    .cloned()
                                    .map(WireJson::Str)
                                    .collect(),
                            ),
                        ),
                        ("op_name", WireJson::Str(obs_w.op_name.clone())),
                        ("detail", WireJson::Str(obs_w.detail.clone())),
                        ("verified", WireJson::Bool(n_report.verified)),
                    ]),
                    locations: sort_locs.clone(),
                });
            }
        } else {
            candidates.push(CandidateEntry {
                index: candidates.len(),
                kind: "normalization_representatives".to_owned(),
                label: format!(
                    "{sort} ({} canonical representative(s))",
                    n_report.representatives.len()
                ),
                cost: None,
                payload: n_report.to_json(),
            });
            if n_report.endpoint_obs_kernel_size > 1
                && let Some(il) = &n_report.info_loss_witness
            {
                findings.push(Finding {
                    id: format!("triage.normalization.info_loss.{sort}"),
                    kind: FindingKind::Counterexample,
                    severity: Severity::Warning,
                    code: FindingCode::Domain(archsig_ir::DomainFindingCode::NormalizationInfoLoss),
                    title: format!(
                        "normalization on `{sort}` has non-trivial observation kernel (|K_Y| = {})",
                        n_report.endpoint_obs_kernel_size
                    ),
                    detail: WireJson::obj([
                        (
                            "fiber_class_index",
                            WireJson::Nat(il.fiber_class_index as u64),
                        ),
                        ("fixed_rep", WireJson::Str(il.fixed_rep.clone())),
                        (
                            "kernel_size",
                            WireJson::Nat(n_report.endpoint_obs_kernel_size as u64),
                        ),
                        ("detail", WireJson::Str(il.detail.clone())),
                        ("verified", WireJson::Bool(n_report.verified)),
                    ]),
                    locations: sort_locs.clone(),
                });
            }
        }
    }

    if !q_reports_json.is_empty() {
        let cert = if q_reports_json.len() == 1 {
            q_reports_json
                .into_values()
                .next()
                .unwrap_or(WireJson::Null)
        } else {
            WireJson::Obj(q_reports_json.into())
        };
        certificates.insert("totalized_quotient".to_owned(), cert);
    }
    if !n_reports_json.is_empty() {
        let cert = if n_reports_json.len() == 1 {
            n_reports_json
                .into_values()
                .next()
                .unwrap_or(WireJson::Null)
        } else {
            WireJson::Obj(n_reports_json.into())
        };
        certificates.insert("normalization_section".to_owned(), cert);
    }
    Ok(QuotientAugmentOutcome::Ok)
}

struct ObsSpec<'a> {
    direct_fields: Vec<String>,
    compound_exprs: Vec<(&'a IrExpose, usize, &'a TypedExpr, &'a str)>,
}

struct ObsSpecQuery<'a> {
    snap: &'a IrSnapshot,
    sort: &'a str,
    subj_ids: &'a [String],
    ops: &'a [&'a IrOperation],
    filter_fields: &'a BTreeSet<(String, String)>,
    compound_expose_reads: &'a [CompoundExposeRead<'a>],
    has_explicit_filter: bool,
}

fn determine_obs_spec<'a>(ctx: &'a CompileCtx<'_>, q: &ObsSpecQuery<'a>) -> Option<ObsSpec<'a>> {
    let ObsSpecQuery {
        snap,
        sort,
        subj_ids,
        ops,
        filter_fields,
        compound_expose_reads,
        has_explicit_filter,
    } = *q;
    if has_explicit_filter {
        let direct_fields: Vec<String> = filter_fields
            .iter()
            .filter(|(t, _)| entity_matches_qname(sort, t))
            .map(|(_, f)| f.clone())
            .collect();
        let compound_exprs: Vec<(&IrExpose, usize, &TypedExpr, &str)> = compound_expose_reads
            .iter()
            .filter(|(_, _, _, _, tq)| entity_matches_qname(sort, tq))
            .map(|(e, idx, expr, p, _)| (*e, *idx, *expr, *p))
            .collect();
        if direct_fields.is_empty() && compound_exprs.is_empty() {
            return None;
        }
        return Some(ObsSpec {
            direct_fields,
            compound_exprs,
        });
    }
    let mut exposed = BTreeSet::new();
    for exp in ctx.ir.visibility_cover.exposes.values() {
        if exp.params.len() == 1
            && resolve_entity_type_name(&exp.params[0].1)
                .is_some_and(|tq| entity_matches_qname(sort, tq))
        {
            let p_name = &exp.params[0].0;
            for cl in &exp.clauses {
                let exprs: Vec<&TypedExpr> = match cl {
                    IrExposeClause::Reads(es) => es.iter().collect(),
                    IrExposeClause::OptionalReads { expr, .. }
                    | IrExposeClause::ObserveCost { expr, .. } => vec![expr],
                };
                for e in exprs {
                    let mut refs = Vec::new();
                    collect_direct_param_fields(e, p_name, &mut refs);
                    exposed.extend(refs);
                }
            }
        }
    }
    if !exposed.is_empty() {
        return Some(ObsSpec {
            direct_fields: exposed.into_iter().collect(),
            compound_exprs: Vec::new(),
        });
    }
    let mut mutated = BTreeSet::new();
    for op in ops {
        for pa in &op.post_assigns {
            mutated.insert(pa.field.clone());
        }
    }
    let mut all_fields = BTreeSet::new();
    for sid in subj_ids {
        if let Some(s) = snap.subjects.get(sid) {
            all_fields.extend(s.fields.keys().cloned());
        }
    }
    let unmutated: Vec<String> = all_fields
        .iter()
        .filter(|f| !mutated.contains(*f))
        .cloned()
        .collect();
    let direct_fields = if !unmutated.is_empty() {
        unmutated
    } else {
        all_fields.into_iter().collect()
    };
    Some(ObsSpec {
        direct_fields,
        compound_exprs: Vec::new(),
    })
}

fn collect_relevant_fields(ops: &[&IrOperation], obs_spec: &ObsSpec<'_>) -> BTreeSet<String> {
    let mut rel: BTreeSet<String> = obs_spec.direct_fields.iter().cloned().collect();
    for &(_, _, expr, p_name) in &obs_spec.compound_exprs {
        let mut refs = Vec::new();
        crate::inv_support::collect_direct_param_fields(expr, p_name, &mut refs);
        rel.extend(refs);
    }
    for op in ops {
        let p_name = &op.params[0].0;
        let mut refs = Vec::new();
        if let Some(w) = &op.when_expr {
            collect_direct_param_fields(w, p_name, &mut refs);
        }
        for pa in &op.post_assigns {
            rel.insert(pa.field.clone());
            collect_direct_param_fields(&pa.value, p_name, &mut refs);
        }
        rel.extend(refs);
    }
    rel
}

type StateTuple = BTreeMap<String, IrValue>;

struct PartialSortBuildArgs<'a> {
    snap: &'a IrSnapshot,
    snap_id: &'a str,
    sort: &'a str,
    subj_ids: &'a [String],
    anchor_id: &'a str,
    ops: &'a [&'a IrOperation],
    aliases: &'a [IrAliasCandidate],
    obs_spec: &'a ObsSpec<'a>,
    relevant_fields: &'a BTreeSet<String>,
}

fn build_partial_op_system_for_sort(
    ctx: &CompileCtx<'_>,
    args: &PartialSortBuildArgs<'_>,
    missing_keys: &mut BTreeSet<SlotKey>,
) -> Result<Option<PartialOpSystem>, EvalError> {
    let PartialSortBuildArgs {
        snap,
        snap_id,
        sort,
        subj_ids,
        anchor_id,
        ops,
        aliases,
        obs_spec,
        relevant_fields,
    } = *args;
    let max_pts = ctx.ir.limits.max_enum_points;
    let mut state_map: BTreeMap<StateTuple, usize> = BTreeMap::new();
    let mut state_tuples: Vec<StateTuple> = Vec::new();
    let mut state_names: Vec<String> = Vec::new();
    let mut obs_vec: Vec<String> = Vec::new();
    let mut subj_to_state: BTreeMap<String, usize> = BTreeMap::new();
    let mut queue: VecDeque<usize> = VecDeque::new();

    for sid in subj_ids {
        let Some(subj) = snap.subjects.get(sid) else {
            continue;
        };
        let mut tuple = StateTuple::new();
        for (fname, fstate) in &subj.fields {
            if !relevant_fields.contains(fname) && !obs_spec.direct_fields.contains(fname) {
                if let FieldState::Known { value: v, .. } = fstate {
                    tuple.insert(fname.clone(), v.resolve_self_snap(snap_id).into_owned());
                }
                continue;
            }
            match fstate {
                FieldState::Known { value: v, .. } => {
                    tuple.insert(fname.clone(), v.resolve_self_snap(snap_id).into_owned());
                }
                FieldState::Missing { .. } => {
                    missing_keys.insert(SlotKey::new(
                        snap_id.to_owned(),
                        sid.clone(),
                        fname.clone(),
                    ));
                    return Ok(None);
                }
            }
        }
        let idx = match state_map.get(&tuple) {
            Some(&existing) => existing,
            None => {
                if state_tuples.len() >= max_pts {
                    return Err(EvalError::resource_limit(
                        ResourceLimitInfo::new(
                            "max_enum_points",
                            max_pts as u64,
                            (state_tuples.len() + 1) as u64,
                        ),
                        format!(
                            "reachable states on `{sort}` exceeded max_enum_points ({max_pts})"
                        ),
                    ));
                }
                let Some(obs_sig) = eval_obs_signature(
                    ctx,
                    snap,
                    snap_id,
                    anchor_id,
                    &tuple,
                    obs_spec,
                    missing_keys,
                )?
                else {
                    return Ok(None);
                };
                let idx = state_tuples.len();
                state_map.insert(tuple.clone(), idx);
                state_tuples.push(tuple.clone());
                state_names.push(sid.clone());
                obs_vec.push(obs_sig);
                queue.push_back(idx);
                idx
            }
        };
        subj_to_state.insert(sid.clone(), idx);
    }

    let mut op_edges: Vec<BTreeMap<usize, Option<usize>>> = vec![BTreeMap::new(); ops.len()];
    while let Some(s_idx) = queue.pop_front() {
        let cur_tuple = state_tuples[s_idx].clone();
        for (oi, op) in ops.iter().enumerate() {
            let ov = overlay_for_tuple(snap, snap_id, anchor_id, &cur_tuple);
            let next_res =
                eval_single_unary_op(ctx, snap, snap_id, anchor_id, op, &ov, &cur_tuple)?;
            let next_opt = match next_res {
                OpStepResult::Defined(next_tuple) => {
                    let next_idx = match state_map.get(&next_tuple) {
                        Some(&existing) => existing,
                        None => {
                            if state_tuples.len() >= max_pts {
                                return Err(EvalError::resource_limit(
                                    ResourceLimitInfo::new(
                                        "max_enum_points",
                                        max_pts as u64,
                                        (state_tuples.len() + 1) as u64,
                                    ),
                                    format!(
                                        "reachable states on `{sort}` exceeded max_enum_points ({max_pts})"
                                    ),
                                ));
                            }
                            let label = format_state_label(&next_tuple);
                            let Some(obs_s) = eval_obs_signature(
                                ctx,
                                snap,
                                snap_id,
                                anchor_id,
                                &next_tuple,
                                obs_spec,
                                missing_keys,
                            )?
                            else {
                                return Ok(None);
                            };
                            let ni = state_tuples.len();
                            state_map.insert(next_tuple.clone(), ni);
                            state_tuples.push(next_tuple);
                            state_names.push(label);
                            obs_vec.push(obs_s);
                            queue.push_back(ni);
                            ni
                        }
                    };
                    Some(next_idx)
                }
                OpStepResult::GuardFalse => None,
                OpStepResult::Unobserved(slots) => {
                    missing_keys.extend(slots);
                    return Ok(None);
                }
            };
            op_edges[oi].insert(s_idx, next_opt);
        }
    }

    let total_n = state_tuples.len();
    let partial_ops: Vec<PartialUnaryOp> = ops
        .iter()
        .enumerate()
        .map(|(oi, op)| PartialUnaryOp {
            name: op.name.clone(),
            transitions: (0..total_n)
                .map(|si| op_edges[oi].get(&si).copied().flatten())
                .collect(),
        })
        .collect();

    let mut requests = Vec::new();
    for a in aliases {
        if let (Some(&li), Some(&ri)) = (subj_to_state.get(&a.lhs), subj_to_state.get(&a.rhs)) {
            requests.push((li, ri));
        }
    }

    Ok(Some(PartialOpSystem {
        states: state_names,
        obs: obs_vec,
        ops: partial_ops,
        requests,
    }))
}

enum OpStepResult {
    Defined(StateTuple),
    GuardFalse,
    Unobserved(BTreeSet<SlotKey>),
}

fn eval_single_unary_op(
    ctx: &CompileCtx<'_>,
    _snap: &IrSnapshot,
    snap_id: &str,
    anchor_id: &str,
    op: &IrOperation,
    ov: &SnapshotOverlay,
    cur_tuple: &StateTuple,
) -> Result<OpStepResult, EvalError> {
    let ep = &op.params[0].0;
    let ectx = EvalCtx {
        ir: ctx.ir,
        snapshot_id: snap_id,
        overlay: Some(ov),
        post_overlay: None,
        control: Some(ctx.control),
        excluded_subjects: None,
    };
    let env = BTreeMap::from([(
        ep.clone(),
        EvalVal::Known(IrValue::SubjectRef {
            snapshot: snap_id.to_owned(),
            subject: anchor_id.to_owned(),
        }),
    )]);
    let mut tr = EvalTrace::default();
    if let Some(w) = &op.when_expr {
        match eval_expr(&ectx, w, &env, &mut tr, 0)? {
            EvalVal::Known(IrValue::Bool(true)) => {}
            EvalVal::Known(IrValue::Bool(false)) => return Ok(OpStepResult::GuardFalse),
            EvalVal::Unknown { missing_slots } => {
                return Ok(OpStepResult::Unobserved(missing_slots));
            }
            _ => {
                return Err(EvalError::invalid(format!(
                    "guard on `{}` did not evaluate to bool",
                    op.qname
                )));
            }
        }
    }
    let mut next_tuple = cur_tuple.clone();
    for pa in &op.post_assigns {
        match eval_expr(&ectx, &pa.value, &env, &mut tr, 0)? {
            EvalVal::Unknown { missing_slots } => {
                return Ok(OpStepResult::Unobserved(missing_slots));
            }
            other => {
                let Some(v) = other.into_ir_value() else {
                    return Ok(OpStepResult::Unobserved(BTreeSet::new()));
                };
                next_tuple.insert(pa.field.clone(), v);
            }
        }
    }
    Ok(OpStepResult::Defined(next_tuple))
}

fn overlay_for_tuple(
    snap: &IrSnapshot,
    snap_id: &str,
    anchor_id: &str,
    tuple: &StateTuple,
) -> SnapshotOverlay {
    let mut ov = SnapshotOverlay::for_snapshot(snap_id);
    for (k, v) in tuple {
        ov.insert_known((anchor_id.to_owned(), k.clone()), v.clone());
    }
    if let Some(anchor_subj) = snap.subjects.get(anchor_id) {
        for fname in anchor_subj.fields.keys() {
            if !tuple.contains_key(fname) {
                ov.insert_missing((anchor_id.to_owned(), fname.clone()));
            }
        }
    }
    ov
}

fn eval_obs_signature(
    ctx: &CompileCtx<'_>,
    snap: &IrSnapshot,
    snap_id: &str,
    anchor_id: &str,
    tuple: &StateTuple,
    obs_spec: &ObsSpec<'_>,
    missing_keys: &mut BTreeSet<SlotKey>,
) -> Result<Option<String>, EvalError> {
    let mut parts: Vec<String> = obs_spec
        .direct_fields
        .iter()
        .map(|f| {
            let v = tuple
                .get(f)
                .map_or_else(|| "<missing>".to_owned(), format_ir_value);
            format!("{f}={v}")
        })
        .collect();
    if !obs_spec.compound_exprs.is_empty() {
        let ov = overlay_for_tuple(snap, snap_id, anchor_id, tuple);
        for &(exp, idx, expr, p_name) in &obs_spec.compound_exprs {
            let ectx = EvalCtx {
                ir: ctx.ir,
                snapshot_id: snap_id,
                overlay: Some(&ov),
                post_overlay: None,
                control: Some(ctx.control),
                excluded_subjects: None,
            };
            let env = BTreeMap::from([(
                p_name.to_owned(),
                EvalVal::Known(IrValue::SubjectRef {
                    snapshot: snap_id.to_owned(),
                    subject: anchor_id.to_owned(),
                }),
            )]);
            let mut tr = EvalTrace::default();
            match eval_expr(&ectx, expr, &env, &mut tr, 0)? {
                EvalVal::Unknown { missing_slots } => {
                    missing_keys.extend(missing_slots);
                    return Ok(None);
                }
                other => {
                    let Some(v) = other.into_ir_value() else {
                        return Ok(None);
                    };
                    parts.push(format!("{}#{idx}={}", exp.name, format_ir_value(&v)));
                }
            }
        }
    }
    Ok(Some(parts.join(";")))
}

fn format_state_label(tuple: &StateTuple) -> String {
    tuple
        .iter()
        .map(|(k, v)| format!("{k}={}", format_ir_value(v)))
        .collect::<Vec<_>>()
        .join(",")
}
