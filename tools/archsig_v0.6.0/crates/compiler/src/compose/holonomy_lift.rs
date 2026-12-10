//! `compose` 用：可逆プロトコル・可視対称変換に対する holonomy 群・垂直変更群 $K$・
//! $H^2(H, K)$ 群切断リフト検証（AAT 第9章 定理 9.12・系 9.13・命題 9.14/9.15・定理 9.23）。

use crate::compose::{
    ComposeRequest, ComposeUndetArgs, finalize_compose_undet, resolve_correspondence_ir,
};
use crate::inv_support::entity_matches_qname;
use crate::plan_obs::interp_lower::resolve_entity_type_name;
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, UndeterminedOutcomeArgs, eval_err_to_ir,
    finalize_compute_outcome, finalize_interrupted, finalize_undetermined_outcome,
    run_shigure_guarded, slot_keys_to_missing_slots, try_load_cached_compute,
};
use crate::triage::quotient_norm::collect_direct_param_fields;
use archsig_eval::expr::{EvalCtx, eval_expr};
use archsig_eval::value_ops::EvalTrace;
use archsig_eval::{EvalError, EvalVal, SlotKey, SnapshotOverlay, format_ir_value};
use archsig_ir::model::{FieldState, IrOperation, IrSnapshot, IrValue};
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    ApplicabilityCheck, BackendKind, CandidateEntry, EvidenceDoc, Finding, FindingCode,
    FindingKind, IrCorrClause, IrCorrespondence, IrResult, MissingSlot, NextAction, ProofScopeKind,
    ResourceLimitInfo, ResponseEnvelope, Severity, SourceLocation, UndeterminedCode, Verdict,
    WireJson, provenance_to_location,
};
use archsig_shigure::algebra::holonomy_h2::{
    GroupSectionStatus, HolonomyH2Report, ProtocolEdgeSpec, ReversibleProtocolSpec,
    VisibleSymGenSpec, analyze_holonomy_and_h2,
};
use archsig_shigure::algebra::poly::AlgebraError;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

pub(crate) enum HolonomyCheckOutcome {
    None,
    Interrupted(archsig_common::control::Signal, String),
    ResourceLimitExceeded(Option<archsig_ir::ResourceLimitInfo>, String),
    Undetermined {
        code: UndeterminedCode,
        detail: String,
        missing_slots: Vec<MissingSlot>,
    },
    Report {
        report: Box<HolonomyH2Report>,
        finding: Option<Finding>,
    },
}

pub(crate) fn has_symmetry_correspondences(
    ctx: &CompileCtx<'_>,
    corr_names: &[String],
) -> IrResult<bool> {
    for name in corr_names {
        let c = resolve_correspondence_ir(ctx.ir, name)?;
        if c.clauses
            .iter()
            .any(|cl| matches!(cl, IrCorrClause::Symmetry { .. }))
        {
            return Ok(true);
        }
    }
    Ok(false)
}

pub(crate) fn run_compose_holonomy_symmetry(
    ctx: &CompileCtx<'_>,
    canon: &str,
    cache_key: Option<&CommandCacheKey>,
    req: &ComposeRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let inputs_doc = WireJson::obj([
        ("mode", WireJson::Str(req.mode.as_str().to_owned())),
        (
            "snapshots",
            WireJson::Arr(req.snapshots.iter().cloned().map(WireJson::Str).collect()),
        ),
        (
            "correspondences",
            WireJson::Arr(
                req.correspondences
                    .iter()
                    .cloned()
                    .map(WireJson::Str)
                    .collect(),
            ),
        ),
    ]);
    if let Some(ck) = cache_key
        && let Some(hit) = try_load_cached_compute(ctx, ck)?
    {
        return Ok(hit);
    }

    let backends = vec![BackendKind::Diagnostics];
    match check_compose_holonomy_symmetry(ctx, &req.correspondences, &req.snapshots)? {
        HolonomyCheckOutcome::None => finalize_compose_undet(
            ctx,
            ComposeUndetArgs {
                canon,
                cache_key,
                backends,
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: "no reversible symmetry protocol could be extracted".to_owned(),
                locations: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
            },
        ),
        HolonomyCheckOutcome::Interrupted(sig, detail) => {
            finalize_interrupted(ctx, "compose", canon, sig, detail, backends, inputs_doc)
        }
        HolonomyCheckOutcome::ResourceLimitExceeded(limit_info, detail) => {
            crate::compose::finalize_compose_undet_with_limit(
                ctx,
                ComposeUndetArgs {
                    canon,
                    cache_key,
                    backends,
                    scope_kind: ProofScopeKind::BoundedModelCheck,
                    code: UndeterminedCode::ResourceLimitExceeded,
                    detail,
                    locations: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                },
                limit_info,
            )
        }
        HolonomyCheckOutcome::Undetermined {
            code,
            detail,
            missing_slots,
        } => finalize_undetermined_outcome(
            ctx,
            cache_key,
            UndeterminedOutcomeArgs {
                command: "compose",
                canonical_args: canon,
                code,
                detail,
                backends_used: backends,
                scope_kind: ProofScopeKind::PartialEvaluation,
                vacuously_true_empty_fiber: false,
                missing_slots,
                next_actions: Vec::new(),
                inputs_doc,
                limit_info: None,
            },
        ),
        HolonomyCheckOutcome::Report { report, finding } => {
            let mut certs = BTreeMap::new();
            certs.insert("holonomy_h2".to_owned(), report.to_json());
            let mut findings = Vec::new();
            let mut candidates = Vec::new();
            let mut next_actions = Vec::new();
            let verdict = if let Some(f) = finding {
                findings.push(f);
                next_actions.push(NextAction::RunCommand {
                    command: "archsig compose --merge".to_owned(),
                    reason: "resolve holonomy or H^2 cocycle obstruction across symmetry lifts"
                        .to_owned(),
                });
                Verdict::Refuted
            } else {
                candidates.push(CandidateEntry {
                    index: 0,
                    kind: "symmetry_group_section".to_owned(),
                    label: format!(
                        "H={} / K={} consistent symmetry lift",
                        report.visible_group_order, report.vertical_group_order
                    ),
                    cost: None,
                    payload: report.to_json(),
                });
                Verdict::Established
            };
            let checks = vec![
                ApplicabilityCheck {
                    name: "holonomy_all_elements_liftable".to_owned(),
                    passed: report.all_elements_liftable,
                    detail: format!("|H|={}", report.visible_group_order),
                },
                ApplicabilityCheck {
                    name: "symmetry_section_verified".to_owned(),
                    passed: report.verified,
                    detail: format!("|K|={}", report.vertical_group_order),
                },
            ];
            let summary = if verdict == Verdict::Established {
                format!(
                    "consistent symmetry lift verified (|H|={}, |K|={})",
                    report.visible_group_order, report.vertical_group_order
                )
            } else {
                format!(
                    "symmetry lift obstructed (|H|={}, |K|={})",
                    report.visible_group_order, report.vertical_group_order
                )
            };
            finalize_compute_outcome(
                ctx,
                cache_key,
                ComputeOutcomeArgs {
                    command: "compose",
                    canonical_args: canon,
                    verdict,
                    interrupt_kind: None,
                    summary,
                    findings,
                    candidates,
                    missing_slots: Vec::new(),
                    next_actions,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    backends_used: backends,
                    applicability_satisfied: true,
                    bounded: false,
                    vacuously_true_empty_fiber: false,
                    reevaluation_verified: report.verified,
                    caveat:
                        "exact finite holonomy and H^2 group section check over reversible protocol"
                            .to_owned(),
                    applicability_checks: checks,
                    certificates: certs,
                    reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(report.verified))]),
                    inputs_doc,
                },
            )
        }
    }
}

pub(crate) fn check_compose_holonomy_symmetry(
    ctx: &CompileCtx<'_>,
    corr_names: &[String],
    snapshot_ids: &[String],
) -> IrResult<HolonomyCheckOutcome> {
    if corr_names.is_empty() {
        return Ok(HolonomyCheckOutcome::None);
    }
    let mut corrs = Vec::with_capacity(corr_names.len());
    for name in corr_names {
        corrs.push(resolve_correspondence_ir(ctx.ir, name)?);
    }
    let sym_count: usize = corrs
        .iter()
        .flat_map(|c| &c.clauses)
        .filter(|cl| matches!(cl, IrCorrClause::Symmetry { .. }))
        .count();
    if sym_count == 0 {
        return Ok(HolonomyCheckOutcome::None);
    }

    let (spec, locations) = match extract_reversible_protocol_from_corrs(ctx, &corrs, snapshot_ids)
    {
        Ok(Ok(s)) => s,
        Ok(Err(outcome)) => return Ok(outcome),
        Err(EvalError::Interrupted { signal, detail }) => {
            return Ok(HolonomyCheckOutcome::Interrupted(signal, detail));
        }
        Err(EvalError::Undetermined {
            code: UndeterminedCode::ResourceLimitExceeded,
            limit_info,
            detail,
            ..
        }) => {
            return Ok(HolonomyCheckOutcome::ResourceLimitExceeded(
                limit_info, detail,
            ));
        }
        Err(EvalError::Undetermined {
            code,
            detail,
            missing_slots,
            ..
        }) => {
            let snap_ref = missing_slots
                .iter()
                .next()
                .map_or("", |k| k.snapshot.as_str());
            return Ok(HolonomyCheckOutcome::Undetermined {
                code,
                detail,
                missing_slots: slot_keys_to_missing_slots(ctx.ir, snap_ref, &missing_slots),
            });
        }
        Err(e) => return Err(eval_err_to_ir(e)),
    };

    let limits = ctx.ir.limits.clone();
    match run_shigure_guarded(ctx.ir, ctx.control, || {
        analyze_holonomy_and_h2(&spec, &limits)
    }) {
        Ok(Ok(report)) => {
            if !report.verified {
                return Ok(HolonomyCheckOutcome::Undetermined {
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail: "holonomy lift self-verification failed".to_owned(),
                    missing_slots: Vec::new(),
                });
            }
            if let GroupSectionStatus::Undetermined { detail } = &report.section_status {
                return Ok(HolonomyCheckOutcome::Undetermined {
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail: detail.clone(),
                    missing_slots: Vec::new(),
                });
            }
            let finding = holonomy_report_to_finding(&report, locations);
            Ok(HolonomyCheckOutcome::Report {
                report: Box::new(report),
                finding,
            })
        }
        Ok(Err(AlgebraError::Cancelled { signal, detail })) => {
            Ok(HolonomyCheckOutcome::Interrupted(signal, detail))
        }
        Ok(Err(AlgebraError::ResourceLimitExceeded {
            limit_name,
            limit,
            observed,
            detail,
        })) => Ok(HolonomyCheckOutcome::ResourceLimitExceeded(
            Some(archsig_ir::ResourceLimitInfo::new(
                limit_name, limit, observed,
            )),
            detail,
        )),
        Ok(Err(e)) => Ok(HolonomyCheckOutcome::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            detail: e.to_string(),
            missing_slots: Vec::new(),
        }),
        Err(EvalError::Interrupted { signal, detail }) => {
            Ok(HolonomyCheckOutcome::Interrupted(signal, detail))
        }
        Err(e) => Err(eval_err_to_ir(e)),
    }
}

fn holonomy_report_to_finding(
    report: &HolonomyH2Report,
    locations: Vec<SourceLocation>,
) -> Option<Finding> {
    match &report.section_status {
        GroupSectionStatus::SplitExists { .. } | GroupSectionStatus::Undetermined { .. } => None,
        GroupSectionStatus::IndividualLiftFailed {
            failing_element,
            detail,
            ..
        } => Some(Finding {
            id: "compose.holonomy.individual_lift_failed".to_owned(),
            kind: FindingKind::Obstruction,
            severity: Severity::Blocking,
            code: FindingCode::Domain(archsig_ir::DomainFindingCode::SymmetryLiftH2Obstruction),
            title: format!("visible symmetry `{failing_element}` cannot lift across holonomy"),
            detail: WireJson::obj([
                ("kind", WireJson::Str("individual_lift_failed".to_owned())),
                (
                    "failing_pair",
                    WireJson::Arr(vec![WireJson::Str(failing_element.clone())]),
                ),
                (
                    "failing_word",
                    WireJson::Arr(vec![WireJson::Str(failing_element.clone())]),
                ),
                (
                    "vertical_group_order",
                    WireJson::Nat(report.vertical_group_order as u64),
                ),
                (
                    "vertical_group_abelian",
                    WireJson::Bool(report.vertical_group_abelian),
                ),
                ("detail", WireJson::Str(detail.clone())),
                ("verified", WireJson::Bool(report.verified)),
            ]),
            locations,
        }),
        GroupSectionStatus::H2Obstruction {
            failing_pair,
            failing_word,
            detail,
            ..
        } => Some(Finding {
            id: "compose.holonomy.h2_obstruction".to_owned(),
            kind: FindingKind::Obstruction,
            severity: Severity::Blocking,
            code: FindingCode::Domain(archsig_ir::DomainFindingCode::SymmetryLiftH2Obstruction),
            title: format!(
                "symmetry group lift fails H^2(H, K) section check on `{}` * `{}`",
                failing_pair.0, failing_pair.1
            ),
            detail: WireJson::obj([
                ("kind", WireJson::Str("h2_cocycle_obstruction".to_owned())),
                (
                    "failing_pair",
                    WireJson::Arr(vec![
                        WireJson::Str(failing_pair.0.clone()),
                        WireJson::Str(failing_pair.1.clone()),
                    ]),
                ),
                (
                    "failing_word",
                    WireJson::Arr(failing_word.iter().cloned().map(WireJson::Str).collect()),
                ),
                (
                    "vertical_group_order",
                    WireJson::Nat(report.vertical_group_order as u64),
                ),
                (
                    "vertical_group_abelian",
                    WireJson::Bool(report.vertical_group_abelian),
                ),
                ("detail", WireJson::Str(detail.clone())),
                ("verified", WireJson::Bool(report.verified)),
            ]),
            locations,
        }),
    }
}

fn extract_reversible_protocol_from_corrs(
    ctx: &CompileCtx<'_>,
    corrs: &[&IrCorrespondence],
    snapshot_ids: &[String],
) -> Result<Result<(ReversibleProtocolSpec, Vec<SourceLocation>), HolonomyCheckOutcome>, EvalError>
{
    let mut allowed: Option<BTreeSet<String>> = None;
    let mut sym_clauses: Vec<(&str, &str, &[archsig_ir::IrSymRule])> = Vec::new();
    for c in corrs {
        for cl in &c.clauses {
            match cl {
                IrCorrClause::AllowSymmetry { names } => {
                    allowed
                        .get_or_insert_with(BTreeSet::new)
                        .extend(names.iter().cloned());
                }
                IrCorrClause::Symmetry { name, rules } => {
                    sym_clauses.push((&c.module, name, rules.as_slice()));
                }
                _ => {}
            }
        }
    }
    if let Some(allow_set) = &allowed {
        sym_clauses.retain(|(_, name, _)| allow_set.contains(*name));
    }
    if sym_clauses.is_empty() {
        return Ok(Err(HolonomyCheckOutcome::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            detail: "symmetry clauses filtered out by allow_symmetry".to_owned(),
            missing_slots: Vec::new(),
        }));
    }

    let mut vertex_set = BTreeSet::new();
    let mut op_map: BTreeMap<String, &IrOperation> = BTreeMap::new();
    let mut sym_edge_rules: Vec<Vec<(String, String)>> = Vec::new();
    let mut sym_vertex_rules: Vec<(String, Vec<(String, String)>)> = Vec::new();

    for (module, sym_name, rules) in &sym_clauses {
        let mut e_rules = Vec::new();
        let mut v_rules = Vec::new();
        for r in *rules {
            let l_op = resolve_unary_op(ctx, module, &r.lhs);
            let r_op = resolve_unary_op(ctx, module, &r.rhs);
            match (l_op, r_op) {
                (Some(lo), Some(ro)) => {
                    op_map.insert(r.lhs.clone(), lo);
                    op_map.insert(r.rhs.clone(), ro);
                    e_rules.push((r.lhs.clone(), r.rhs.clone()));
                }
                (None, None) => {
                    vertex_set.insert(r.lhs.clone());
                    vertex_set.insert(r.rhs.clone());
                    v_rules.push((r.lhs.clone(), r.rhs.clone()));
                }
                _ => {
                    return Ok(Err(HolonomyCheckOutcome::Undetermined {
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        detail: format!(
                            "symmetry `{sym_name}` mixes operation `{}` and vertex `{}`",
                            r.lhs, r.rhs
                        ),
                        missing_slots: Vec::new(),
                    }));
                }
            }
        }
        sym_edge_rules.push(e_rules);
        sym_vertex_rules.push(((*sym_name).to_owned(), v_rules));
    }

    let vertices: Vec<String> = vertex_set.into_iter().collect();
    let edge_names: Vec<String> = op_map.keys().cloned().collect();
    if vertices.is_empty() || edge_names.is_empty() {
        return Ok(Err(HolonomyCheckOutcome::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            detail: "symmetry rules must cover both protocol vertices and edge operations"
                .to_owned(),
            missing_slots: Vec::new(),
        }));
    }

    let target_snaps = collect_target_snapshots(ctx, snapshot_ids);
    if target_snaps.is_empty() {
        return Ok(Err(HolonomyCheckOutcome::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            detail: "no snapshot available for symmetry protocol extraction".to_owned(),
            missing_slots: Vec::new(),
        }));
    }

    let edge_ops: Vec<&IrOperation> = edge_names.iter().map(|n| op_map[n]).collect();
    let Some(param_tq) = resolve_entity_type_name(&edge_ops[0].params[0].1) else {
        return Ok(Err(HolonomyCheckOutcome::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            detail: "protocol operation must take an entity parameter".to_owned(),
            missing_slots: Vec::new(),
        }));
    };
    for op in &edge_ops[1..] {
        let same_ty = resolve_entity_type_name(&op.params[0].1)
            .is_some_and(|tq| entity_matches_qname(param_tq, tq));
        if !same_ty {
            return Ok(Err(HolonomyCheckOutcome::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: format!(
                    "protocol operation `{}` parameter type does not match `{param_tq}`",
                    op.qname
                ),
                missing_slots: Vec::new(),
            }));
        }
    }

    let relevant = collect_op_relevant_fields(&edge_ops);
    let mut missing_keys = BTreeSet::new();
    let mut v_field_opt: Option<String> = None;

    for snap in &target_snaps {
        if let Some(vf) = detect_vertex_field(snap, param_tq, &vertices) {
            v_field_opt = Some(vf);
            break;
        }
    }
    let Some(v_field) = v_field_opt else {
        return Ok(Err(HolonomyCheckOutcome::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            detail: format!(
                "could not identify vertex field matching [{}] on `{param_tq}` subjects",
                vertices.join(", ")
            ),
            missing_slots: Vec::new(),
        }));
    };

    let mut locations: Vec<SourceLocation> = Vec::new();
    let mut fiber_seed_list: Vec<(usize, BTreeMap<String, IrValue>)> = Vec::new();
    let mut anchor: Option<(String, String, Vec<String>)> = None;
    for snap in &target_snaps {
        if let Some(loc) = provenance_to_location(&snap.provenance) {
            locations.push(loc);
        }
        let Some(sids) = snap.subjects_by_type.get(param_tq) else {
            continue;
        };
        for sid in sids {
            let Some(subj) = snap.subjects.get(sid) else {
                continue;
            };
            if let Some(loc) = provenance_to_location(&subj.provenance) {
                locations.push(loc);
            }
            if anchor.is_none() {
                anchor = Some((snap.id.clone(), sid.clone(), snap.using_schemas.clone()));
            }
            let mut full = BTreeMap::new();
            let mut missing_snap_id = snap.id.as_str();
            for (fk, fs) in &subj.fields {
                match fs {
                    FieldState::Known { value: v, .. } => {
                        full.insert(fk.clone(), v.clone());
                    }
                    FieldState::Missing { .. } => {
                        if fk == &v_field || relevant.contains(fk) {
                            missing_snap_id = &snap.id;
                            missing_keys.insert(SlotKey::new(&snap.id, sid, fk));
                        }
                    }
                }
            }
            if !missing_keys.is_empty() {
                let ms = slot_keys_to_missing_slots(ctx.ir, missing_snap_id, &missing_keys);
                return Ok(Err(HolonomyCheckOutcome::Undetermined {
                    code: UndeterminedCode::UnobservedDependency,
                    detail: "protocol extraction depends on unobserved slot(s)".to_owned(),
                    missing_slots: ms,
                }));
            }
            let Some(v_raw) = full.get(&v_field) else {
                return Ok(Err(HolonomyCheckOutcome::Undetermined {
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail: format!("subject `{sid}` lacks vertex field `{v_field}`"),
                    missing_slots: Vec::new(),
                }));
            };
            let v_val = format_ir_value(v_raw);
            let v_str = v_val.trim_matches('"').to_owned();
            if let Some(vi) = vertices.iter().position(|x| x == &v_str) {
                let mut f_tuple = full;
                f_tuple.remove(&v_field);
                fiber_seed_list.push((vi, f_tuple));
            }
        }
    }

    let Some((anchor_snap_id, anchor_sid, using_schemas)) = anchor else {
        return Ok(Err(HolonomyCheckOutcome::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            detail: format!("no subjects of `{param_tq}` in target snapshot(s)"),
            missing_slots: Vec::new(),
        }));
    };

    let nv = vertices.len();
    let max_pts = ctx.ir.limits.max_enum_points;
    let mut node_states: BTreeSet<(usize, BTreeMap<String, IrValue>)> =
        fiber_seed_list.into_iter().collect();
    let mut q: VecDeque<(usize, BTreeMap<String, IrValue>)> = node_states.iter().cloned().collect();
    while let Some((vi, f_tuple)) = q.pop_front() {
        let mut full = f_tuple;
        full.insert(v_field.clone(), IrValue::Str(vertices[vi].clone()));
        for op in &edge_ops {
            match eval_protocol_op(ctx, &anchor_snap_id, &anchor_sid, &using_schemas, op, &full)? {
                ProtoStep::Defined(mut next_full) => {
                    let Some(nv_raw) = next_full.get(&v_field) else {
                        return Ok(Err(HolonomyCheckOutcome::Undetermined {
                            code: UndeterminedCode::ApplicabilityConditionNotMet,
                            detail: format!(
                                "operation `{}` erased vertex field `{v_field}`",
                                op.name
                            ),
                            missing_slots: Vec::new(),
                        }));
                    };
                    let nv_clean = format_ir_value(nv_raw).trim_matches('"').to_owned();
                    let Some(nvi) = vertices.iter().position(|x| x == &nv_clean) else {
                        return Ok(Err(HolonomyCheckOutcome::Undetermined {
                            code: UndeterminedCode::ApplicabilityConditionNotMet,
                            detail: format!("operation `{}` stepped outside vertices", op.name),
                            missing_slots: Vec::new(),
                        }));
                    };
                    next_full.remove(&v_field);
                    if node_states.insert((nvi, next_full.clone())) {
                        if node_states.len() > max_pts {
                            return Err(EvalError::resource_limit(
                                ResourceLimitInfo::new(
                                    "max_enum_points",
                                    max_pts as u64,
                                    node_states.len() as u64,
                                ),
                                format!(
                                    "protocol fiber closure exceeded max_enum_points ({max_pts})"
                                ),
                            ));
                        }
                        q.push_back((nvi, next_full));
                    }
                }
                ProtoStep::GuardFalse => {}
                ProtoStep::Unobserved(slots) => {
                    missing_keys.extend(slots);
                    let ms = slot_keys_to_missing_slots(ctx.ir, &anchor_snap_id, &missing_keys);
                    return Ok(Err(HolonomyCheckOutcome::Undetermined {
                        code: UndeterminedCode::UnobservedDependency,
                        detail: format!("protocol op `{}` observed missing slot(s)", op.name),
                        missing_slots: ms,
                    }));
                }
            }
        }
    }

    let mut fibers_map: Vec<Vec<BTreeMap<String, IrValue>>> = vec![Vec::new(); nv];
    for (vi, f_tuple) in node_states {
        fibers_map[vi].push(f_tuple);
    }
    let fibers_str: Vec<Vec<String>> = fibers_map
        .iter()
        .map(|fs| fs.iter().map(format_fiber_tuple).collect())
        .collect();

    let mut edges = Vec::with_capacity(edge_ops.len());
    for (ei, op) in edge_ops.iter().enumerate() {
        let mut src_opt: Option<usize> = None;
        let mut dst_opt: Option<usize> = None;
        let mut mapping: BTreeMap<usize, usize> = BTreeMap::new();
        for (vi, f_list) in fibers_map.iter().enumerate() {
            for (xi, f_tuple) in f_list.iter().enumerate() {
                let mut full = f_tuple.clone();
                full.insert(v_field.clone(), IrValue::Str(vertices[vi].clone()));
                if let ProtoStep::Defined(mut next_full) =
                    eval_protocol_op(ctx, &anchor_snap_id, &anchor_sid, &using_schemas, op, &full)?
                {
                    let Some(nv_raw) = next_full.get(&v_field) else {
                        return Ok(Err(HolonomyCheckOutcome::Undetermined {
                            code: UndeterminedCode::ApplicabilityConditionNotMet,
                            detail: format!("op `{}` erased vertex field `{v_field}`", op.name),
                            missing_slots: Vec::new(),
                        }));
                    };
                    let nv_clean = format_ir_value(nv_raw).trim_matches('"').to_owned();
                    let Some(dvi) = vertices.iter().position(|x| x == &nv_clean) else {
                        return Ok(Err(HolonomyCheckOutcome::Undetermined {
                            code: UndeterminedCode::ApplicabilityConditionNotMet,
                            detail: format!("op `{}` exited protocol vertex set", op.name),
                            missing_slots: Vec::new(),
                        }));
                    };
                    next_full.remove(&v_field);
                    let Some(dxi) = fibers_map[dvi].iter().position(|t| t == &next_full) else {
                        return Ok(Err(HolonomyCheckOutcome::Undetermined {
                            code: UndeterminedCode::ApplicabilityConditionNotMet,
                            detail: format!("op `{}` target missing from fiber", op.name),
                            missing_slots: Vec::new(),
                        }));
                    };
                    if let Some(ps) = src_opt
                        && ps != vi
                    {
                        return Ok(Err(HolonomyCheckOutcome::Undetermined {
                            code: UndeterminedCode::ApplicabilityConditionNotMet,
                            detail: format!(
                                "op `{}` acts across multiple source vertices",
                                op.name
                            ),
                            missing_slots: Vec::new(),
                        }));
                    }
                    src_opt = Some(vi);
                    if let Some(pd) = dst_opt
                        && pd != dvi
                    {
                        return Ok(Err(HolonomyCheckOutcome::Undetermined {
                            code: UndeterminedCode::ApplicabilityConditionNotMet,
                            detail: format!(
                                "op `{}` targets multiple destination vertices",
                                op.name
                            ),
                            missing_slots: Vec::new(),
                        }));
                    }
                    dst_opt = Some(dvi);
                    mapping.insert(xi, dxi);
                }
            }
        }
        let (Some(src), Some(dst)) = (src_opt, dst_opt) else {
            return Ok(Err(HolonomyCheckOutcome::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: format!(
                    "edge `{}` is never enabled on extracted protocol fibers",
                    edge_names[ei]
                ),
                missing_slots: Vec::new(),
            }));
        };
        if mapping.len() != fibers_map[src].len() || fibers_map[dst].len() != fibers_map[src].len()
        {
            return Ok(Err(HolonomyCheckOutcome::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: format!(
                    "edge `{}` is not total over source vertex fiber",
                    edge_names[ei]
                ),
                missing_slots: Vec::new(),
            }));
        }
        let bij: Vec<usize> = (0..fibers_map[src].len()).map(|xi| mapping[&xi]).collect();
        edges.push(ProtocolEdgeSpec {
            name: edge_names[ei].clone(),
            src,
            dst,
            bijection: bij,
        });
    }

    let mut visible_generators = Vec::new();
    for ((sym_name, v_rules), e_rules) in sym_vertex_rules.iter().zip(&sym_edge_rules) {
        let mut v_perm: Vec<usize> = (0..nv).collect();
        for (l, r) in v_rules {
            if let (Some(li), Some(ri)) = (
                vertices.iter().position(|x| x == l),
                vertices.iter().position(|x| x == r),
            ) {
                v_perm[li] = ri;
            }
        }
        let mut e_perm: Vec<usize> = (0..edge_names.len()).collect();
        for (l, r) in e_rules {
            if let (Some(li), Some(ri)) = (
                edge_names.iter().position(|x| x == l),
                edge_names.iter().position(|x| x == r),
            ) {
                e_perm[li] = ri;
            }
        }
        visible_generators.push(VisibleSymGenSpec {
            name: sym_name.clone(),
            vertex_perm: v_perm,
            edge_perm: e_perm,
        });
    }

    Ok(Ok((
        ReversibleProtocolSpec {
            vertices,
            fibers: fibers_str,
            edges,
            visible_generators,
        },
        locations,
    )))
}

fn resolve_unary_op<'a>(
    ctx: &'a CompileCtx<'_>,
    module: &str,
    name: &str,
) -> Option<&'a IrOperation> {
    let exact = ctx.ir.operation_system.operations.get(name);
    let mod_q = ctx
        .ir
        .operation_system
        .operations
        .get(&format!("{module}.{name}"));
    let candidate = exact.or(mod_q).or_else(|| {
        let mut ms = ctx
            .ir
            .operation_system
            .operations
            .values()
            .filter(|o| o.name == name);
        let first = ms.next()?;
        ms.next().is_none().then_some(first)
    })?;
    (candidate.params.len() == 1 && resolve_entity_type_name(&candidate.params[0].1).is_some())
        .then_some(candidate)
}

fn collect_target_snapshots<'a>(
    ctx: &'a CompileCtx<'_>,
    snapshot_ids: &[String],
) -> Vec<&'a IrSnapshot> {
    if !snapshot_ids.is_empty() {
        return snapshot_ids
            .iter()
            .filter_map(|id| ctx.ir.object_model.snapshots.get(id))
            .collect();
    }
    ctx.ir.object_model.snapshots.values().collect()
}

fn detect_vertex_field(snap: &IrSnapshot, entity_tq: &str, vertices: &[String]) -> Option<String> {
    let sids = snap.subjects_by_type.get(entity_tq)?;
    let mut scores: BTreeMap<String, usize> = BTreeMap::new();
    for sid in sids {
        let Some(subj) = snap.subjects.get(sid) else {
            continue;
        };
        for (fk, fs) in &subj.fields {
            if let FieldState::Known {
                value: IrValue::Str(s),
                ..
            } = fs
                && vertices.iter().any(|v| v == s)
            {
                *scores.entry(fk.clone()).or_insert(0) += 1;
            }
        }
    }
    scores.into_iter().max_by_key(|(_, c)| *c).map(|(k, _)| k)
}

fn collect_op_relevant_fields(ops: &[&IrOperation]) -> BTreeSet<String> {
    let mut rel = BTreeSet::new();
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

enum ProtoStep {
    Defined(BTreeMap<String, IrValue>),
    GuardFalse,
    Unobserved(BTreeSet<SlotKey>),
}

fn eval_protocol_op(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    anchor_sid: &str,
    using_schemas: &[String],
    op: &IrOperation,
    full_tuple: &BTreeMap<String, IrValue>,
) -> Result<ProtoStep, EvalError> {
    let mut ov = SnapshotOverlay::for_snapshot(snap_id);
    for (k, v) in full_tuple {
        ov.insert_known((anchor_sid.to_owned(), k.clone()), v.clone());
    }
    let ectx = EvalCtx {
        ir: ctx.ir,
        snapshot_id: snap_id,
        overlay: Some(&ov),
        post_overlay: None,
        module_name: &op.module,
        using_schemas,
        control: Some(ctx.control),
        excluded_subjects: None,
    };
    let ep = &op.params[0].0;
    let env = BTreeMap::from([(
        ep.clone(),
        EvalVal::Known(IrValue::SubjectRef {
            snapshot: snap_id.to_owned(),
            subject: anchor_sid.to_owned(),
        }),
    )]);
    let mut tr = EvalTrace::default();
    if let Some(w) = &op.when_expr {
        match eval_expr(&ectx, w, &env, &mut tr, 0)? {
            EvalVal::Known(IrValue::Bool(true)) => {}
            EvalVal::Known(IrValue::Bool(false)) => return Ok(ProtoStep::GuardFalse),
            EvalVal::Unknown { missing_slots } => return Ok(ProtoStep::Unobserved(missing_slots)),
            _ => {
                return Err(EvalError::invalid(format!(
                    "guard on `{}` did not evaluate to bool",
                    op.qname
                )));
            }
        }
    }
    let mut next = full_tuple.clone();
    for pa in &op.post_assigns {
        match eval_expr(&ectx, &pa.value, &env, &mut tr, 0)? {
            EvalVal::Unknown { missing_slots } => return Ok(ProtoStep::Unobserved(missing_slots)),
            other => {
                let Some(v) = other.into_ir_value() else {
                    return Ok(ProtoStep::Unobserved(BTreeSet::new()));
                };
                next.insert(pa.field.clone(), v);
            }
        }
    }
    Ok(ProtoStep::Defined(next))
}

fn format_fiber_tuple(tuple: &BTreeMap<String, IrValue>) -> String {
    tuple
        .iter()
        .map(|(k, v)| format!("{k}={}", format_ir_value(v)))
        .collect::<Vec<_>>()
        .join(",")
}
