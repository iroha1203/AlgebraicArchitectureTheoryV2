//! Group E (E1 — 定理 23.1): `plan-obs --op-graph` および `compose --assemble` 用
//! 操作グラフ有限決定（分離 $j$ 全射 vs 延長 $j$ 単射）診断エンジン。
//!
//! 既存の統一 DSL（`operation`・`expose`・`correspondence`・スナップショット）から
//! 操作グラフ $G = (V, E)$ と観測部分集合 $F \subseteq V$ を誘導し、
//! SHIGURE 核の `analyze_op_graph_determination` で $j: \pi_0(G[F]) \to \pi_0(G)$ を計算する。

use crate::plan_obs::PlanObsRequest;
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, UndeterminedOutcomeArgs, eval_err_to_ir,
    finalize_compute_outcome, finalize_guarded_undetermined_outcome, finalize_undetermined_outcome,
    run_shigure_guarded,
};
use archsig_eval::resolve_target_snapshot;
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    ApplicabilityCheck, BackendKind, EvidenceDoc, FieldState, Finding, FindingCode, FindingKind,
    HumanGate, IrError, IrResult, IrValue, NextAction, ProofScopeKind, ResponseEnvelope, Severity,
    UndeterminedCode, UnifiedIr, Verdict, WireJson, provenance_to_location,
};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::solver::op_graph_det::{
    OpGraphDetError, OpGraphDetInput, OpGraphDetResult, OpGraphEdge, analyze_op_graph_determination,
};
use std::collections::{BTreeMap, BTreeSet};

/// IR とスナップショットから誘導された操作グラフ構築結果。
pub(crate) struct InducedOpGraph {
    pub(crate) input: OpGraphDetInput,
    pub(crate) vertex_to_entity: BTreeMap<String, String>,
    pub(crate) vertex_is_subject: BTreeSet<String>,
    pub(crate) snapshot_id: Option<String>,
}

/// 操作グラフ誘導が前提外で停止した際の構造化理由。
pub(crate) struct OpGraphInduceErr {
    pub(crate) code: UndeterminedCode,
    pub(crate) detail: String,
    pub(crate) guarded_operations: Vec<String>,
}

/// 統一 IR の既存 `operation` / `expose` / `correspondence` / スナップショットから
/// 定理 23.1 用の操作グラフ $G$ と観測集合 $F$ を誘導する。
pub(crate) fn induce_op_graph_from_ir(
    ir: &UnifiedIr,
    snap_id: Option<&str>,
    law_module: Option<&str>,
    explicit_exposes: &[String],
) -> Result<InducedOpGraph, OpGraphInduceErr> {
    // 1. 対象モジュールの operation / correspondence / expose を収集
    let ops: Vec<_> = ir
        .operation_system
        .operations
        .values()
        .filter(|op| law_module.is_none_or(|lm| op.module == lm))
        .collect();
    let corrs: Vec<_> = ir
        .correspondence_model
        .correspondences
        .values()
        .filter(|c| law_module.is_none_or(|lm| c.module == lm))
        .collect();
    let all_exposes: Vec<_> = ir
        .visibility_cover
        .exposes
        .values()
        .filter(|ex| {
            law_module.is_none_or(|lm| ex.module == lm)
                && (explicit_exposes.is_empty()
                    || explicit_exposes
                        .iter()
                        .any(|want| want == &ex.qname || want == &ex.name))
        })
        .collect();

    // `when` ガード付き操作は状態依存トポロジのため静的定理 23.1 の前提外（fail-closed）
    let mut guarded_ops: Vec<String> = ops
        .iter()
        .filter(|op| op.is_guarded || op.when_expr.is_some())
        .map(|op| op.qname.clone())
        .collect();
    guarded_ops.sort();
    guarded_ops.dedup();
    if let Some(first_guarded) = guarded_ops.first() {
        return Err(OpGraphInduceErr {
            code: UndeterminedCode::GuardedOperationRequiresModelCheck,
            detail: format!(
                "operation `{first_guarded}` has a state-dependent `when` guard outside static Theorem 23.1 operation-graph determination"
            ),
            guarded_operations: guarded_ops,
        });
    }

    // 2. 活性エンティティ型集合を収集
    let mut active_entities: BTreeSet<String> = BTreeSet::new();
    for op in &ops {
        for (_, ty) in &op.params {
            if let Some(tq) = ty.target_qname() {
                active_entities.insert(tq.to_owned());
            }
        }
    }
    for c in &corrs {
        for (_, ty) in c.left_params.iter().chain(&c.right_params).chain(&c.params) {
            if let Some(tq) = ty.target_qname() {
                active_entities.insert(tq.to_owned());
            }
        }
    }
    for ex in &all_exposes {
        for (_, ty) in &ex.params {
            if let Some(tq) = ty.target_qname() {
                active_entities.insert(tq.to_owned());
            }
        }
    }

    if active_entities.is_empty() {
        return Err(OpGraphInduceErr {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            detail: "no entity types are referenced by `operation`, `expose`, or `correspondence` to induce an operation graph".to_owned(),
            guarded_operations: Vec::new(),
        });
    }

    // 3. 頂点集合 V(G) を構築（対象スナップショットの主体があれば主体単位、無ければエンティティ型単位）
    let snap = snap_id.and_then(|sid| ir.object_model.snapshots.get(sid));
    let mut entity_to_verts: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut vertex_to_entity: BTreeMap<String, String> = BTreeMap::new();
    let mut vertex_is_subject: BTreeSet<String> = BTreeSet::new();
    let mut vertices: Vec<String> = Vec::new();

    for eq in &active_entities {
        let mut subjs: Vec<String> = snap
            .map(|s| {
                s.subjects
                    .iter()
                    .filter(|(_, su)| su.type_qname == *eq)
                    .map(|(sid, _)| sid.clone())
                    .collect()
            })
            .unwrap_or_default();
        subjs.sort();
        if subjs.is_empty() {
            vertices.push(eq.clone());
            vertex_to_entity.insert(eq.clone(), eq.clone());
            entity_to_verts.insert(eq.clone(), vec![eq.clone()]);
        } else {
            for sid in &subjs {
                vertices.push(sid.clone());
                vertex_to_entity.insert(sid.clone(), eq.clone());
                vertex_is_subject.insert(sid.clone());
            }
            entity_to_verts.insert(eq.clone(), subjs);
        }
    }
    vertices.sort();
    vertices.dedup();

    // 4. 辺集合 E(G) を構築（operation 複数エンティティ引数、correspondence 左→右、スナップショット SubjectRef）
    let mut edges_set: BTreeSet<OpGraphEdge> = BTreeSet::new();
    for op in &ops {
        let ent_params: Vec<&str> = op
            .params
            .iter()
            .filter_map(|(_, ty)| ty.target_qname())
            .collect();
        for i in 0..ent_params.len() {
            for j in (i + 1)..ent_params.len() {
                let (t_from, t_to) = (ent_params[i], ent_params[j]);
                if let (Some(vs_from), Some(vs_to)) =
                    (entity_to_verts.get(t_from), entity_to_verts.get(t_to))
                {
                    for u in vs_from {
                        for v in vs_to {
                            if u != v {
                                edges_set.insert(OpGraphEdge {
                                    id: format!("op:{}:{u}->{v}", op.qname),
                                    from: u.clone(),
                                    to: v.clone(),
                                });
                            }
                        }
                    }
                }
            }
        }
    }
    for c in &corrs {
        let left_types: Vec<&str> = c
            .left_params
            .iter()
            .filter_map(|(_, ty)| ty.target_qname())
            .collect();
        let right_types: Vec<&str> = c
            .right_params
            .iter()
            .filter_map(|(_, ty)| ty.target_qname())
            .collect();
        for &lt in &left_types {
            for &rt in &right_types {
                if let (Some(vs_l), Some(vs_r)) = (entity_to_verts.get(lt), entity_to_verts.get(rt))
                {
                    for u in vs_l {
                        for v in vs_r {
                            if u != v {
                                edges_set.insert(OpGraphEdge {
                                    id: format!("corr:{}:{u}->{v}", c.qname),
                                    from: u.clone(),
                                    to: v.clone(),
                                });
                            }
                        }
                    }
                }
            }
        }
    }
    if let Some(s) = snap {
        let v_set: BTreeSet<&str> = vertices.iter().map(String::as_str).collect();
        for (sid, subj) in &s.subjects {
            if !v_set.contains(sid.as_str()) {
                continue;
            }
            for (fname, fstate) in &subj.fields {
                if let FieldState::Known { value, .. } = fstate {
                    let target_opt = match value {
                        IrValue::SelfSubjectRef(t) => Some(t.as_str()),
                        IrValue::SubjectRef { snapshot, subject }
                            if snap_id == Some(snapshot.as_str()) =>
                        {
                            Some(subject.as_str())
                        }
                        _ => None,
                    };
                    if let Some(t) = target_opt
                        && t != sid
                        && v_set.contains(t)
                    {
                        edges_set.insert(OpGraphEdge {
                            id: format!("ref:{sid}.{fname}->{t}"),
                            from: sid.clone(),
                            to: t.to_owned(),
                        });
                    }
                }
            }
        }
    }

    // 5. 観測頂点集合 F ⊆ V(G) を構築
    let mut exposed_fields_by_entity: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let has_exposes = !all_exposes.is_empty() || !explicit_exposes.is_empty();
    for ex in &all_exposes {
        for (et, fld) in &ex.reads_fields {
            exposed_fields_by_entity
                .entry(et.clone())
                .or_default()
                .insert(fld.clone());
        }
        // `expose` が明示的にエンティティ引数を持つが `reads_fields` が空でもそのエンティティを登録
        for (_, ty) in &ex.params {
            if let Some(tq) = ty.target_qname() {
                exposed_fields_by_entity.entry(tq.to_owned()).or_default();
            }
        }
    }

    let mut observed_vertices: BTreeSet<String> = BTreeSet::new();
    for v in &vertices {
        let eq = &vertex_to_entity[v];
        if has_exposes {
            let Some(req_fields) = exposed_fields_by_entity.get(eq) else {
                continue;
            };
            if let Some(s) = snap
                && let Some(subj) = s.subjects.get(v)
            {
                let all_read_known = if req_fields.is_empty() {
                    !subj.fields.is_empty()
                        && subj
                            .fields
                            .values()
                            .all(|fs| matches!(fs, FieldState::Known { .. }))
                } else {
                    req_fields
                        .iter()
                        .all(|f| matches!(subj.fields.get(f), Some(FieldState::Known { .. })))
                };
                if all_read_known {
                    observed_vertices.insert(v.clone());
                }
            } else if snap.is_none() {
                // スナップショット未指定（静的 Law 単独解析）では expose 対象エンティティを F とみなす
                observed_vertices.insert(v.clone());
            }
        } else if let Some(s) = snap
            && let Some(subj) = s.subjects.get(v)
        {
            let all_known = !subj.fields.is_empty()
                && subj
                    .fields
                    .values()
                    .all(|fs| matches!(fs, FieldState::Known { .. }));
            if all_known {
                observed_vertices.insert(v.clone());
            }
        }
    }

    // 6. 内部担体サイズ |K| の判定（有限担体なら積、Z/Q/String 等を含めば None = 無限担体）
    let mut carrier_size: Option<usize> = Some(1);
    'outer: for eq in &active_entities {
        let Some(ent) = ir.object_model.entities.get(eq) else {
            continue;
        };
        let mut ent_prod: Option<usize> = Some(1);
        for f in &ent.fields {
            let f_card: Option<usize> = match &f.ty {
                ResolvedType::Bool => Some(2),
                ResolvedType::Fp(p) => usize::try_from(p).ok(),
                ResolvedType::Data(eq_name) => ir
                    .object_model
                    .data_types
                    .get(eq_name)
                    .filter(|d| d.ctors.iter().all(|c| c.args.is_empty()))
                    .map(|d| d.ctors.len()),
                ResolvedType::Z | ResolvedType::Q | ResolvedType::Text => None,
                ResolvedType::Option(inner) => match inner.as_ref() {
                    ResolvedType::Bool => Some(3),
                    ResolvedType::Data(eq_name) => ir
                        .object_model
                        .data_types
                        .get(eq_name)
                        .filter(|d| d.ctors.iter().all(|c| c.args.is_empty()))
                        .map(|d| d.ctors.len().saturating_add(1)),
                    _ => None,
                },
                _ => None,
            };
            match (ent_prod, f_card) {
                (Some(a), Some(b)) => ent_prod = Some(a.saturating_mul(b)),
                _ => {
                    ent_prod = None;
                    break;
                }
            }
        }
        match ent_prod {
            None => {
                carrier_size = None;
                break 'outer;
            }
            Some(c) => {
                if let Some(cur) = carrier_size {
                    carrier_size = Some(cur.max(c));
                }
            }
        }
    }

    Ok(InducedOpGraph {
        input: OpGraphDetInput {
            vertices,
            edges: edges_set.into_iter().collect(),
            observed_vertices,
            internal_carrier_size: carrier_size,
            unbounded_components: false,
        },
        vertex_to_entity,
        vertex_is_subject,
        snapshot_id: snap_id.map(ToOwned::to_owned),
    })
}

/// `archsig plan-obs --op-graph` の実行エントリ（定理 23.1）。
pub(crate) fn run_plan_obs_op_graph(
    ctx: &CompileCtx<'_>,
    canonical_args: &str,
    cache_key: &CommandCacheKey,
    req: &PlanObsRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    if let Some(lm) = req.law_module.as_deref() {
        crate::shigure_bridge::validate_law_module_exists(ctx.ir, lm)?;
    }
    for want in &req.exposes {
        let matched = ctx.ir.visibility_cover.exposes.values().any(|ex| {
            req.law_module.as_deref().is_none_or(|lm| ex.module == lm)
                && (want == &ex.qname || want == &ex.name)
        });
        if !matched {
            return Err(IrError::usage(
                "unknown_expose",
                match req.law_module.as_deref() {
                    Some(lm) => format!("expose `{want}` not found in law module `{lm}`"),
                    None => format!("expose `{want}` not found in workspace"),
                },
            ));
        }
    }

    let resolved_snap = if req.snapshot.is_some() || !ctx.ir.object_model.snapshots.is_empty() {
        Some(resolve_target_snapshot(ctx.ir, req.snapshot.as_deref()).map_err(eval_err_to_ir)?)
    } else {
        None
    };

    let inputs_doc = WireJson::obj([
        ("mode", WireJson::Str("op_graph".to_owned())),
        (
            "snapshot",
            resolved_snap
                .as_ref()
                .map_or(WireJson::Null, |s| WireJson::Str(s.clone())),
        ),
        (
            "law_module",
            req.law_module
                .as_ref()
                .map_or(WireJson::Null, |m| WireJson::Str(m.clone())),
        ),
    ]);

    let induced = match induce_op_graph_from_ir(
        ctx.ir,
        resolved_snap.as_deref(),
        req.law_module.as_deref(),
        &req.exposes,
    ) {
        Ok(g) => g,
        Err(err) => {
            let uargs = UndeterminedOutcomeArgs {
                command: "plan-obs",
                canonical_args,
                code: err.code,
                detail: err.detail,
                backends_used: vec![BackendKind::Observations],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: false,
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
                limit_info: None,
            };
            if err.code == UndeterminedCode::GuardedOperationRequiresModelCheck {
                return finalize_guarded_undetermined_outcome(
                    ctx,
                    Some(cache_key),
                    uargs,
                    err.guarded_operations,
                    resolved_snap.as_deref(),
                );
            }
            return finalize_undetermined_outcome(ctx, Some(cache_key), uargs);
        }
    };

    let det_res: OpGraphDetResult = match run_shigure_guarded(ctx.ir, ctx.control, || {
        analyze_op_graph_determination(&induced.input)
    }) {
        Ok(Ok(r)) => r,
        Ok(Err(OpGraphDetError::UnboundedComponents(detail))) => {
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "plan-obs",
                    canonical_args,
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail,
                    backends_used: vec![BackendKind::Observations],
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    vacuously_true_empty_fiber: false,
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                    limit_info: None,
                },
            );
        }
        Ok(Err(e)) => {
            return Err(IrError::invalid("op_graph_det", e.to_string()));
        }
        Err(eval_err) => {
            return crate::shigure_bridge::handle_eval_err_or_undet(
                ctx,
                "plan-obs",
                canonical_args,
                vec![BackendKind::Observations],
                inputs_doc,
                eval_err,
            );
        }
    };

    if !det_res.j_well_defined_verified || !det_res.remediation_verified {
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "plan-obs",
                canonical_args,
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: "operation-graph determination independent remediation check failed"
                    .to_owned(),
                backends_used: vec![BackendKind::Observations],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: false,
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
                limit_info: None,
            },
        );
    }

    let snap_ref = induced
        .snapshot_id
        .as_deref()
        .and_then(|sid| ctx.ir.object_model.snapshots.get(sid));

    let mut findings = Vec::new();
    let mut next_actions = Vec::new();

    if !det_res.separation_holds {
        for (idx, d) in det_res.separation_deficits.iter().enumerate() {
            let locs = snap_ref
                .and_then(|s| s.subjects.get(&d.min_added_vertex))
                .and_then(|su| provenance_to_location(&su.provenance))
                .into_iter()
                .collect::<Vec<_>>();
            findings.push(Finding {
                id: format!("f_op_graph_sep_{idx}"),
                kind: FindingKind::VisibilityGap,
                severity: Severity::Blocking,
                code: FindingCode::Domain(archsig_ir::DomainFindingCode::OpGraphSeparationDeficit),
                title: format!(
                    "分離不足（j 非全射）: 未観測成分 {{{}}} に対し最小追加頂点 `{}` の観測が必要",
                    d.global_component.join(", "),
                    d.min_added_vertex
                ),
                detail: WireJson::obj([
                    (
                        "global_component",
                        WireJson::Arr(
                            d.global_component
                                .iter()
                                .cloned()
                                .map(WireJson::Str)
                                .collect(),
                        ),
                    ),
                    (
                        "min_added_vertex",
                        WireJson::Str(d.min_added_vertex.clone()),
                    ),
                    ("detail", WireJson::Str(d.witness_note.clone())),
                ]),
                locations: locs.clone(),
            });
            if let Some(sid) = &induced.snapshot_id
                && induced.vertex_is_subject.contains(&d.min_added_vertex)
            {
                let first_field = induced
                    .vertex_to_entity
                    .get(&d.min_added_vertex)
                    .and_then(|eq| ctx.ir.object_model.entities.get(eq))
                    .and_then(|e| e.fields.first())
                    .map_or_else(|| "*".to_owned(), |f| f.name.clone());
                next_actions.push(NextAction::RecordObservation {
                    snapshot: sid.clone(),
                    subject: d.min_added_vertex.clone(),
                    field: first_field,
                    suggested_locations: locs,
                    reason: format!(
                        "Theorem 23.1 separation deficit: observe `{}` in unobserved component {{{}}}",
                        d.min_added_vertex,
                        d.global_component.join(", ")
                    ),
                });
            }
        }
    }

    if !det_res.extension_holds {
        for (idx, e) in det_res.extension_obstructions.iter().enumerate() {
            let locs = e
                .min_bridge_vertices
                .first()
                .and_then(|v| snap_ref.and_then(|s| s.subjects.get(v)))
                .and_then(|su| provenance_to_location(&su.provenance))
                .into_iter()
                .collect::<Vec<_>>();
            findings.push(Finding {
                id: format!("f_op_graph_ext_{idx}"),
                kind: FindingKind::Obstruction,
                severity: Severity::Blocking,
                code: FindingCode::Domain(
                    archsig_ir::DomainFindingCode::OpGraphExtensionObstruction,
                ),
                title: format!(
                    "延長障害（j 非単射）: 大域成分 {{{}}} が G[F] で {} 個に分断（最小橋渡し頂点: [{}]）",
                    e.global_component.join(", "),
                    e.split_local_components.len(),
                    e.min_bridge_vertices.join(", ")
                ),
                detail: WireJson::obj([
                    (
                        "global_component",
                        WireJson::Arr(
                            e.global_component
                                .iter()
                                .cloned()
                                .map(WireJson::Str)
                                .collect(),
                        ),
                    ),
                    (
                        "split_local_components",
                        WireJson::Arr(
                            e.split_local_components
                                .iter()
                                .map(|lc| {
                                    WireJson::Arr(lc.iter().cloned().map(WireJson::Str).collect())
                                })
                                .collect(),
                        ),
                    ),
                    (
                        "min_bridge_vertices",
                        WireJson::Arr(
                            e.min_bridge_vertices
                                .iter()
                                .cloned()
                                .map(WireJson::Str)
                                .collect(),
                        ),
                    ),
                    (
                        "min_bridge_edges",
                        WireJson::Arr(
                            e.min_bridge_edges
                                .iter()
                                .cloned()
                                .map(WireJson::Str)
                                .collect(),
                        ),
                    ),
                    ("detail", WireJson::Str(e.witness_note.clone())),
                ]),
                locations: locs.clone(),
            });
            for bv in &e.min_bridge_vertices {
                if let Some(sid) = &induced.snapshot_id
                    && induced.vertex_is_subject.contains(bv)
                {
                    let first_field = induced
                        .vertex_to_entity
                        .get(bv)
                        .and_then(|eq| ctx.ir.object_model.entities.get(eq))
                        .and_then(|ent| ent.fields.first())
                        .map_or_else(|| "*".to_owned(), |f| f.name.clone());
                    next_actions.push(NextAction::RecordObservation {
                        snapshot: sid.clone(),
                        subject: bv.clone(),
                        field: first_field,
                        suggested_locations: locs.clone(),
                        reason: format!(
                            "Theorem 23.1 extension obstruction: observe bridge vertex `{bv}` connecting split components in {{{}}}",
                            e.global_component.join(", ")
                        ),
                    });
                }
            }
        }
    }

    if !det_res.finitely_determined && next_actions.is_empty() {
        let mut opts = Vec::new();
        for v in &det_res.min_added_vertices {
            opts.push(format!("expose_or_observe:{v}"));
        }
        for v in &det_res.min_bridge_vertices {
            opts.push(format!("bridge_observe:{v}"));
        }
        next_actions.push(NextAction::AskHuman {
            gate: HumanGate::ReviewConstraintsOrScope,
            options: opts,
            reason: "add missing component/bridge observations so j: pi_0(G[F]) -> pi_0(G) becomes bijective (Theorem 23.1)".to_owned(),
        });
    }

    let mut certs = BTreeMap::new();
    certs.insert("op_graph_determination".to_owned(), det_res.to_json());

    let verdict = if det_res.finitely_determined {
        Verdict::Established
    } else {
        Verdict::Refuted
    };
    let summary = if det_res.finitely_determined {
        if det_res.trivial_carrier && (!det_res.j_surjective || !det_res.j_injective) {
            format!(
                "operation-graph finite determination holds vacuously on trivial carrier (|K| <= 1) across {} component(s) (j_surjective={}, j_injective={})",
                det_res.global_components.len(),
                det_res.j_surjective,
                det_res.j_injective
            )
        } else {
            format!(
                "operation-graph finite determination holds (Theorem 23.1): j: pi_0(G[F]) -> pi_0(G) is bijective across {} component(s)",
                det_res.global_components.len()
            )
        }
    } else {
        format!(
            "operation-graph finite determination obstructed (Theorem 23.1): separation_holds={}, extension_holds={} ({} separation deficit(s), {} extension obstruction(s))",
            det_res.separation_holds,
            det_res.extension_holds,
            det_res.separation_deficits.len(),
            det_res.extension_obstructions.len()
        )
    };
    let caveat = if det_res.infinite_carrier_caveat {
        "Theorem 23.1 pi_0(G[F]) -> pi_0(G) separation/extension criteria checked; internal carrier includes infinite scalar domain (finite encoding of single-vertex fiber permutations is not implied)".to_owned()
    } else if det_res.trivial_carrier {
        "Theorem 23.1 checked on trivial carrier (|K| <= 1 where Perm(K) is trivial)".to_owned()
    } else {
        "Theorem 23.1 exact finite-determination analysis on finite internal carrier with independent remediation check".to_owned()
    };

    finalize_compute_outcome(
        ctx,
        Some(cache_key),
        ComputeOutcomeArgs {
            command: "plan-obs",
            canonical_args,
            verdict,
            interrupt_kind: None,
            summary,
            findings,
            candidates: Vec::new(),
            missing_slots: Vec::new(),
            next_actions,
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: vec![BackendKind::Observations],
            applicability_satisfied: true,
            bounded: false,
            vacuously_true_empty_fiber: det_res.global_components.is_empty(),
            reevaluation_verified: true,
            caveat,
            applicability_checks: vec![ApplicabilityCheck {
                name: "op_graph_theorem_23_1".to_owned(),
                passed: true,
                detail: format!(
                    "|V|={}, |E|={}, |F|={}, |pi0(G)|={}, |pi0(G[F])|={}",
                    induced.input.vertices.len(),
                    induced.input.edges.len(),
                    induced.input.observed_vertices.len(),
                    det_res.global_components.len(),
                    det_res.induced_components.len()
                ),
            }],
            certificates: certs,
            reevaluation_doc: WireJson::obj([
                ("checked", WireJson::Bool(true)),
                (
                    "j_well_defined_verified",
                    WireJson::Bool(det_res.j_well_defined_verified),
                ),
                (
                    "remediation_verified",
                    WireJson::Bool(det_res.remediation_verified),
                ),
            ]),
            inputs_doc,
        },
    )
}
