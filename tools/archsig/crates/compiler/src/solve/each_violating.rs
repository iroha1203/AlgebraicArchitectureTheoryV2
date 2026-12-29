//! 複数違反個体の自動独立修復（`archsig solve --change <Law.chg> --each-violating`, #8592）。

use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, eval_err_to_ir, finalize_compute_outcome, finalize_interrupted,
    handle_eval_error,
};
use crate::solve::{SolveMode, SolveRequest, compile_and_run_solve};
use archsig_common::control::Checkpoint;
use archsig_eval::{
    EvalError, InvariantStatus, VerifyEvalOptions, ViolationLimit, evaluate_invariants_with_limit,
    format_ir_value,
};
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, Finding, FindingCode, FindingKind, InvariantRole,
    IrChange, IrError, IrRat, IrResult, IrValue, NextAction, ProofScopeKind, ResponseEnvelope,
    Severity, SnapshotOverlay, UndeterminedCode, Verdict, WireJson, WireJsonExt,
    decode_wire_ir_value, encode_ir_value,
};
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};

fn parse_ir_rat_str(raw: &str) -> Option<IrRat> {
    let trimmed = raw.trim();
    if let Some((n, d)) = trimmed.split_once('/') {
        let num = n.trim().parse::<BigInt>().ok()?;
        let den = d.trim().parse::<BigInt>().ok()?;
        IrRat::try_new(num, den)
    } else {
        let num = trimmed.parse::<BigInt>().ok()?;
        Some(IrRat::from_int(num))
    }
}

fn active_required_targets(ctx: &CompileCtx<'_>, req: &SolveRequest, ch: &IrChange) -> Vec<String> {
    let mut out: BTreeSet<String> = if !req.targets.is_empty() {
        req.targets.iter().cloned().collect()
    } else {
        ctx.ir
            .constraint_system
            .invariants
            .values()
            .filter(|i| i.role == InvariantRole::Required)
            .filter(|i| req.law_module.as_deref().is_none_or(|lm| i.module == lm))
            .map(|i| i.qname.clone())
            .collect()
    };
    // `change` の `fix <optional_invariant>` 宣言も `restore.rs` と同様に検査対象へ合流する（R6 Major-1）。
    for fixed_decl in &ch.fixed_decls {
        if ctx.ir.constraint_system.invariants.contains_key(fixed_decl) {
            out.insert(fixed_decl.clone());
        }
    }
    out.into_iter().collect()
}

/// 単一エンティティ `change` に対し、対象スナップショット上で違反している同型エンティティ群を
/// 独立分解修復（`--jobs` 決定論並列）→ 合成オーバーレイ構築 → フルスナップショット独立再評価する。
pub(crate) fn run_solve_each_violating(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    ch: &IrChange,
    canon: &str,
    cache_key: Option<&CommandCacheKey>,
    req: &SolveRequest,
    jobs: usize,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let entity_params: Vec<(&String, String)> = ch
        .params
        .iter()
        .filter_map(|(pname, ty)| ty.target_qname().map(|tq| (pname, tq.to_owned())))
        .collect();
    if entity_params.len() != 1 {
        return Err(IrError::usage(
            "invalid_each_violating_change",
            format!(
                "`--each-violating` requires a `change` declaration with exactly 1 entity parameter; `{}` has {}",
                ch.qname,
                entity_params.len()
            ),
        ));
    }
    let (param_name, target_entity_qname) = (&entity_params[0].0, &entity_params[0].1);

    let inputs_doc = WireJson::obj([
        ("change", WireJson::Str(ch.qname.clone())),
        ("snapshot", WireJson::Str(snap_id.to_owned())),
        ("each_violating", WireJson::Bool(true)),
    ]);

    let snap = ctx.ir.object_model.snapshots.get(snap_id).ok_or_else(|| {
        IrError::usage("unknown_snapshot", format!("snapshot `{snap_id}` missing"))
    })?;

    // `goal` / `invertible` / `when` / `fix <view>` を含む `change` は複数個体独立分解の前提外のため、
    // 0 違反 noop や全体再評価での偽 `Established` を防ぐよう入口で fail-closed 拒否する（R6 Major-1）。
    let fixed_views: Vec<&String> = ch
        .fixed_decls
        .iter()
        .filter(|d| !ctx.ir.constraint_system.invariants.contains_key(*d))
        .collect();
    if ch.has_goal
        || !ch.goal_exprs.is_empty()
        || ch.has_invertible
        || !ch.invertible_exprs.is_empty()
        || ch.when_expr.is_some()
        || !fixed_views.is_empty()
    {
        let mut unsupported_clauses = Vec::new();
        if ch.has_goal || !ch.goal_exprs.is_empty() {
            unsupported_clauses.push("goal");
        }
        if ch.has_invertible || !ch.invertible_exprs.is_empty() {
            unsupported_clauses.push("invertible");
        }
        if ch.when_expr.is_some() {
            unsupported_clauses.push("when");
        }
        if !fixed_views.is_empty() {
            unsupported_clauses.push("fix <view>");
        }
        return crate::shigure_bridge::finalize_undetermined_outcome(
            ctx,
            cache_key,
            crate::shigure_bridge::UndeterminedOutcomeArgs {
                command: "solve",
                canonical_args: canon,
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: format!(
                    "`--each-violating` requires an invariant-restoration `change` without {} clause(s); use explicit `--bind` per subject for `{}`",
                    unsupported_clauses.join("/"),
                    ch.qname
                ),
                backends_used: vec![BackendKind::BasicEval],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: false,
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
            },
        );
    }

    let active_targets = active_required_targets(ctx, req, ch);

    // 1. フルスナップショット上で全違反個体を特定する
    let init_eval = match evaluate_invariants_with_limit(
        ctx.ir,
        &VerifyEvalOptions {
            snapshot: Some(snap_id.to_owned()),
            targets: active_targets.clone(),
            bindings: BTreeMap::new(),
            overlay: None,
            excluded_subjects: None,
        },
        Some(ctx.control),
        jobs.max(1),
        ViolationLimit::All,
    ) {
        Ok(o) => o,
        Err(e @ (EvalError::Interrupted { .. } | EvalError::Undetermined { .. })) => {
            return handle_eval_error(
                ctx,
                crate::shigure_bridge::EvalErrorHandleArgs {
                    command: "solve",
                    canonical_args: canon,
                    cache_key,
                    snap_id: Some(snap_id),
                    backends_used: vec![BackendKind::BasicEval, BackendKind::ShigureSolve],
                    inputs_doc,
                },
                e,
            );
        }
        Err(e) => return Err(eval_err_to_ir(e)),
    };

    let mut violating_ids: BTreeSet<String> = BTreeSet::new();
    let mut violated_inv_names: Vec<String> = Vec::new();
    let mut init_undet: Option<(UndeterminedCode, String, BTreeSet<archsig_eval::SlotKey>)> = None;

    for out in &init_eval {
        match &out.status {
            InvariantStatus::Established { .. } => {}
            InvariantStatus::Refuted { violations, .. } => {
                violated_inv_names.push(out.qname.clone());
                for v in violations {
                    for val in v.bindings.values() {
                        if let IrValue::SubjectRef { subject, .. }
                        | IrValue::SelfSubjectRef(subject)
                        | IrValue::Ident(subject) = val
                            && let Some(subj) = snap.subjects.get(subject)
                            && crate::inv_support::entity_matches_qname(
                                &subj.type_qname,
                                target_entity_qname,
                            )
                        {
                            violating_ids.insert(subject.clone());
                        }
                    }
                }
            }
            InvariantStatus::Undetermined {
                code,
                detail,
                missing_slots,
                ..
            } => {
                if let Some((_, _, existing_ms)) = &mut init_undet {
                    existing_ms.extend(missing_slots.iter().cloned());
                } else {
                    init_undet = Some((*code, detail.clone(), missing_slots.clone()));
                }
            }
        }
    }

    if violated_inv_names.is_empty() {
        if let Some((code, detail, ms_keys)) = init_undet {
            let mslots =
                crate::shigure_bridge::slot_keys_to_missing_slots(ctx.ir, snap_id, &ms_keys);
            return crate::shigure_bridge::finalize_undetermined_outcome(
                ctx,
                cache_key,
                crate::shigure_bridge::UndeterminedOutcomeArgs {
                    command: "solve",
                    canonical_args: canon,
                    code,
                    limit_info: None,
                    detail,
                    backends_used: vec![BackendKind::BasicEval],
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    vacuously_true_empty_fiber: false,
                    missing_slots: mslots,
                    next_actions: Vec::new(),
                    inputs_doc,
                },
            );
        }
        // すでに全不変条件が成立している場合は 0 件変更の noop 候補を返す
        let cand = CandidateEntry {
            index: 0,
            kind: "repair".to_owned(),
            label: "noop (0 violating subjects)".to_owned(),
            cost: Some("0".to_owned()),
            payload: WireJson::obj([
                ("snapshot", WireJson::Str(snap_id.to_owned())),
                ("assignments", WireJson::Arr(Vec::new())),
                ("changed_scope", WireJson::Arr(Vec::new())),
                ("repaired_subjects", WireJson::Arr(Vec::new())),
                ("total_cost", WireJson::Str("0".to_owned())),
                ("reevaluation_verified", WireJson::Bool(true)),
            ]),
        };
        let mut certs = BTreeMap::new();
        certs.insert(
            "each_violating".to_owned(),
            WireJson::obj([
                ("repaired_subjects", WireJson::Arr(Vec::new())),
                ("global_reevaluation_verified", WireJson::Bool(true)),
            ]),
        );
        return finalize_compute_outcome(
            ctx,
            cache_key,
            ComputeOutcomeArgs {
                command: "solve",
                canonical_args: canon,
                verdict: Verdict::Established,
                interrupt_kind: None,
                summary: format!(
                    "{}: snapshot `{snap_id}` already satisfies all active invariants (0 violating subjects)",
                    ch.qname
                ),
                findings: Vec::new(),
                candidates: vec![cand],
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                backends_used: vec![BackendKind::BasicEval],
                applicability_satisfied: true,
                bounded: false,
                vacuously_true_empty_fiber: false,
                reevaluation_verified: true,
                caveat: "snapshot already satisfies all active required invariants".to_owned(),
                applicability_checks: Vec::new(),
                certificates: certs,
                reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
                inputs_doc,
            },
        );
    }

    if violating_ids.is_empty() {
        let f = Finding {
            id: "solve.each_violating.no_matching_subjects".to_owned(),
            kind: FindingKind::Conflict,
            severity: Severity::Blocking,
            code: FindingCode::Domain(archsig_ir::DomainFindingCode::FiniteRepairUnsatisfiable),
            title: format!(
                "no violating subjects of type `{target_entity_qname}` matched active violations: {}",
                violated_inv_names.join(", ")
            ),
            detail: WireJson::obj([
                ("change", WireJson::Str(ch.qname.clone())),
                ("entity_type", WireJson::Str(target_entity_qname.clone())),
                (
                    "detail",
                    WireJson::Str(format!(
                        "violated invariants ({}) do not bind any violating subject of `{target_entity_qname}`",
                        violated_inv_names.join(", ")
                    )),
                ),
            ]),
            locations: Vec::new(),
        };
        return finalize_compute_outcome(
            ctx,
            cache_key,
            ComputeOutcomeArgs {
                command: "solve",
                canonical_args: canon,
                verdict: Verdict::Refuted,
                interrupt_kind: None,
                summary: format!(
                    "{} (--each-violating): no violating `{target_entity_qname}` subjects found to repair active violations",
                    ch.qname
                ),
                findings: vec![f],
                candidates: Vec::new(),
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                backends_used: vec![BackendKind::BasicEval, BackendKind::ShigureSolve],
                applicability_satisfied: true,
                bounded: false,
                vacuously_true_empty_fiber: false,
                reevaluation_verified: false,
                caveat: "active violations are not attributable to single-entity subjects of the change parameter type".to_owned(),
                applicability_checks: Vec::new(),
                certificates: BTreeMap::new(),
                reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
                inputs_doc,
            },
        );
    }

    // 2. 各違反個体 `sid` を独立部分スナップショット（他の違反同型個体を一時除外）上で並列修復する
    let violating_vec: Vec<String> = violating_ids.iter().cloned().collect();

    // 複数違反個体の独立分離前に、他個体からの Ref / owned_by / arrow 参照先になっている違反個体を検出する。
    // 参照先個体を部分 IR から削除するとダングリング参照で usage (exit 64) になるため、
    // 参照結合がある場合は独立分解不可として fail-closed (Refuted) で停止する（R2 Major-3）。
    if violating_vec.len() > 1 {
        let mut coupled_refs: Vec<(String, String)> = Vec::new();
        for (owner_id, subj) in &snap.subjects {
            if let Some(parent_id) = &subj.owned_by
                && parent_id != owner_id
                && violating_ids.contains(parent_id)
            {
                coupled_refs.push((owner_id.clone(), parent_id.clone()));
            }
            let mut refs = BTreeSet::new();
            for fstate in subj.fields.values() {
                if let archsig_ir::model::FieldState::Known { value, .. } = fstate {
                    collect_value_subject_refs(value, snap_id, &mut refs);
                }
            }
            for target_id in refs {
                if &target_id != owner_id && violating_ids.contains(&target_id) {
                    coupled_refs.push((owner_id.clone(), target_id));
                }
            }
        }
        if !coupled_refs.is_empty() {
            coupled_refs.sort();
            coupled_refs.dedup();
            let pairs_str: Vec<String> = coupled_refs
                .iter()
                .map(|(from, to)| format!("{from} -> {to}"))
                .collect();
            let detail_msg = format!(
                "violating subject(s) are referenced by other subjects via Ref/ownership/arrow ({}); cannot isolate per-subject without breaking reference integrity",
                pairs_str.join(", ")
            );
            let finding = Finding {
                id: "solve.each_violating.coupled_ref_dependency".to_owned(),
                kind: FindingKind::Conflict,
                severity: Severity::Blocking,
                code: FindingCode::Domain(archsig_ir::DomainFindingCode::FiniteRepairUnsatisfiable),
                title: format!(
                    "{} (--each-violating): violating subjects have cross-subject references ({})",
                    ch.qname,
                    pairs_str.join(", ")
                ),
                detail: WireJson::obj([
                    ("change", WireJson::Str(ch.qname.clone())),
                    ("detail", WireJson::Str(detail_msg)),
                ]),
                locations: Vec::new(),
            };
            let next_actions: Vec<NextAction> = violating_vec
                .iter()
                .map(|sid| NextAction::RunCommand {
                    command: format!(
                        "archsig solve --change {} --snapshot {snap_id} --bind {param_name}=@{snap_id}/{sid}",
                        ch.qname
                    ),
                    reason: format!("inspect subject `{sid}` explicitly with full reference graph"),
                })
                .collect();
            return finalize_compute_outcome(
                ctx,
                cache_key,
                ComputeOutcomeArgs {
                    command: "solve",
                    canonical_args: canon,
                    verdict: Verdict::Refuted,
                    interrupt_kind: None,
                    summary: format!(
                        "{} (--each-violating): cannot independently isolate {} violating subject(s) due to cross-subject references",
                        ch.qname,
                        violating_vec.len()
                    ),
                    findings: vec![finding],
                    candidates: Vec::new(),
                    missing_slots: Vec::new(),
                    next_actions,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    backends_used: vec![BackendKind::BasicEval],
                    applicability_satisfied: true,
                    bounded: false,
                    vacuously_true_empty_fiber: false,
                    reevaluation_verified: false,
                    caveat:
                        "cross-subject references prevent independent per-subject decomposition"
                            .to_owned(),
                    applicability_checks: Vec::new(),
                    certificates: BTreeMap::new(),
                    reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
                    inputs_doc,
                },
            );
        }
    }

    let max_cands_sub = match &req.mode {
        SolveMode::Standard { max_candidates, .. } => *max_candidates,
        _ => None,
    };

    let ir_ref = ctx.ir;
    let source_freshness = ctx.source_freshness;
    let ch_qname = ch.qname.as_str();
    let req_law_module = req.law_module.as_deref();
    let req_targets = req.targets.as_slice();
    let solve_one_subject = |sid: &str,
                             ctrl: &archsig_common::control::Control|
     -> IrResult<(String, ResponseEnvelope, EvidenceDoc)> {
        let mut bindings = BTreeMap::new();
        bindings.insert((*param_name).clone(), (snap_id.to_owned(), sid.to_owned()));
        let sub_req = SolveRequest {
            change: ch_qname.to_owned(),
            from_handle: None,
            on_handle: None,
            allow_scope: None,
            freeze_slots: Vec::new(),
            snapshot: Some(snap_id.to_owned()),
            law_module: req_law_module.map(str::to_owned),
            targets: req_targets.to_vec(),
            bindings,
            each_violating: false,
            mode: SolveMode::Standard {
                diagnose: false,
                rational_relax: false,
                max_candidates: max_cands_sub,
            },
        };
        // 1 個体のみ違反時は IR を複製せず直接借用し、複数個体時も `solve` 未使用の `dependency_graph` /
        // `correspondence_model` / `candidate_family` を複製しない軽量部分 IR を構築する（R6 Minor-2）。
        let (env, ev) = if violating_vec.len() == 1 {
            let sub_ctx = CompileCtx {
                ir: ir_ref,
                state_dir: None,
                control: ctrl,
                no_cache: true,
                no_fsync: true,
                source_freshness,
            };
            compile_and_run_solve(&sub_ctx, &sub_req)?
        } else {
            let mut sub_obj = ir_ref.object_model.clone();
            if let Some(sub_snap) = sub_obj.snapshots.get_mut(snap_id) {
                for other in &violating_vec {
                    if other != sid {
                        sub_snap.subjects.remove(other);
                    }
                }
                sub_snap.subjects_by_type =
                    archsig_ir::model::IrSnapshot::build_subjects_by_type(&sub_snap.subjects);
            }
            let sub_ir = archsig_ir::UnifiedIr {
                workspace_name: ir_ref.workspace_name.clone(),
                limits: ir_ref.limits.clone(),
                object_model: sub_obj,
                operation_system: ir_ref.operation_system.clone(),
                visibility_cover: ir_ref.visibility_cover.clone(),
                constraint_system: ir_ref.constraint_system.clone(),
                change_model: ir_ref.change_model.clone(),
                correspondence_model: archsig_ir::CorrespondenceModel {
                    correspondences: BTreeMap::new(),
                    migrations: BTreeMap::new(),
                },
                candidate_family: archsig_ir::CandidateFamily {
                    candidates_by_snapshot: BTreeMap::new(),
                    aliases_by_snapshot: BTreeMap::new(),
                    interpretations: BTreeMap::new(),
                },
                dependency_graph: archsig_ir::DependencyGraph::default(),
                ir_digest: ir_ref.ir_digest.clone(),
            };
            let sub_ctx = CompileCtx {
                ir: &sub_ir,
                state_dir: None,
                control: ctrl,
                no_cache: true,
                no_fsync: true,
                source_freshness,
            };
            compile_and_run_solve(&sub_ctx, &sub_req)?
        };
        Ok((sid.to_owned(), env, ev))
    };

    let per_subject_results: Vec<(String, ResponseEnvelope, EvidenceDoc)> =
        if jobs <= 1 || violating_vec.len() <= 1 {
            let mut res = Vec::with_capacity(violating_vec.len());
            for sid in &violating_vec {
                if let Err(sig) = ctx.control.checkpoint(Checkpoint::Work) {
                    return finalize_interrupted(
                        ctx,
                        "solve",
                        canon,
                        sig,
                        "interrupted during `--each-violating` solve".to_owned(),
                        vec![BackendKind::ShigureSolve],
                        inputs_doc,
                    );
                }
                res.push(solve_one_subject(sid, ctx.control)?);
            }
            res
        } else {
            let worker_count = jobs.min(violating_vec.len());
            let shared_ctrl = ctx.control.shared();
            let next_idx = std::sync::atomic::AtomicUsize::new(0);
            type SubjectSolveSlot =
                std::sync::Mutex<Option<IrResult<(String, ResponseEnvelope, EvidenceDoc)>>>;
            let slots: Vec<SubjectSolveSlot> = (0..violating_vec.len())
                .map(|_| std::sync::Mutex::new(None))
                .collect();
            std::thread::scope(|scope| {
                for _ in 0..worker_count {
                    let w_shared = shared_ctrl.clone();
                    let next_ref = &next_idx;
                    let vec_ref = &violating_vec;
                    let out_ref = &slots;
                    scope.spawn(move || {
                        let w_ctrl = w_shared.into_control();
                        loop {
                            let idx = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                            let Some(sid) = vec_ref.get(idx) else {
                                break;
                            };
                            let r = solve_one_subject(sid, &w_ctrl);
                            if let Ok(mut guard) = out_ref[idx].lock() {
                                *guard = Some(r);
                            }
                        }
                    });
                }
            });
            let mut ordered = Vec::with_capacity(violating_vec.len());
            for cell in slots {
                let r = cell.into_inner().ok().flatten().ok_or_else(|| {
                    IrError::internal("worker_panic", "each-violating worker panicked")
                })?;
                ordered.push(r?);
            }
            ordered
        };

    // 3. 各個体の結果を検査し、互いに素なパッチを合成する
    let mut composed_overlay = SnapshotOverlay::for_snapshot(snap_id.to_owned());
    let mut merged_assignments: BTreeMap<(String, String), IrValue> = BTreeMap::new();
    let mut merged_changed_scope: BTreeSet<(String, String)> = BTreeSet::new();
    let mut total_cost = IrRat::from_int(BigInt::from(0));
    let mut per_subject_costs: BTreeMap<String, WireJson> = BTreeMap::new();
    let mut backends_set: BTreeSet<BackendKind> = BTreeSet::from([BackendKind::BasicEval]);
    let mut failed_subjects: Vec<(String, String)> = Vec::new();
    let mut undet_stop: Option<(String, ResponseEnvelope)> = None;

    for (sid, env, _ev) in &per_subject_results {
        if env.verdict == Verdict::Interrupted {
            let sig = match env.interrupt_kind {
                Some(archsig_ir::InterruptKind::Sigint) => archsig_common::control::Signal::Int,
                Some(archsig_ir::InterruptKind::Sigterm) => archsig_common::control::Signal::Term,
                _ => archsig_common::control::Signal::Timeout,
            };
            return finalize_interrupted(
                ctx,
                "solve",
                canon,
                sig,
                format!("interrupted while repairing violating subject `{sid}`"),
                vec![BackendKind::ShigureSolve],
                inputs_doc,
            );
        }
        if let Some(ps) = &env.proof_scope {
            for b in &ps.backends_used {
                backends_set.insert(*b);
            }
        }
        match env.verdict {
            Verdict::Established => {
                let Some(best) = env.candidates.first() else {
                    failed_subjects.push((
                        sid.clone(),
                        "sub-solve returned established without concrete candidate".to_owned(),
                    ));
                    continue;
                };
                let payload_obj = best
                    .payload
                    .as_obj("each_violating.sub_candidate.payload")?;
                let assigns_arr = payload_obj
                    .get("assignments")
                    .and_then(|v| v.as_arr("assignments").ok())
                    .ok_or_else(|| {
                        IrError::internal(
                            "missing_assignments",
                            format!(
                                "sub-solve for `{sid}` returned candidate without `assignments`"
                            ),
                        )
                    })?;
                let mut sub_changed_set: BTreeSet<(String, String)> = BTreeSet::new();
                if let Some(WireJson::Arr(sc_arr)) = payload_obj.get("changed_scope") {
                    for entry in sc_arr {
                        if let WireJson::Str(sf) = entry
                            && let Some((s, f)) = sf.split_once('.')
                        {
                            sub_changed_set.insert((s.to_owned(), f.to_owned()));
                        }
                    }
                }
                for a in assigns_arr {
                    let ao = a.as_obj("assignment")?;
                    let subj = ao
                        .get("subject")
                        .and_then(|v| match v {
                            WireJson::Str(s) => Some(s.as_str()),
                            _ => None,
                        })
                        .ok_or_else(|| {
                            IrError::internal("malformed_assignment", "missing subject")
                        })?;
                    let field = ao
                        .get("field")
                        .and_then(|v| match v {
                            WireJson::Str(s) => Some(s.as_str()),
                            _ => None,
                        })
                        .ok_or_else(|| {
                            IrError::internal("malformed_assignment", "missing field")
                        })?;
                    let val_wire = ao.get("value").ok_or_else(|| {
                        IrError::internal("malformed_assignment", "missing value")
                    })?;
                    let val = decode_wire_ir_value(val_wire)?;
                    let key = (subj.to_owned(), field.to_owned());
                    if let Some(prev) = merged_assignments.get(&key)
                        && prev != &val
                    {
                        failed_subjects.push((
                            sid.clone(),
                            format!(
                                "conflicting patch on shared slot `{subj}.{field}` (`{}` vs `{}`)",
                                format_ir_value(prev),
                                format_ir_value(&val)
                            ),
                        ));
                        continue;
                    }
                    merged_assignments.insert(key.clone(), val.clone());
                    composed_overlay.insert_known(key.clone(), val);
                    if sub_changed_set.contains(&key) {
                        merged_changed_scope.insert(key);
                    }
                }
                if let Some(c_str) = &best.cost {
                    per_subject_costs.insert(sid.clone(), WireJson::Str(c_str.clone()));
                    if let Some(r) = parse_ir_rat_str(c_str)
                        && let Some(sum) = total_cost.checked_add(&r)
                    {
                        total_cost = sum;
                    }
                }
            }
            Verdict::Refuted => {
                failed_subjects.push((sid.clone(), env.summary.clone()));
            }
            Verdict::Undetermined => {
                if undet_stop.is_none() {
                    undet_stop = Some((sid.clone(), env.clone()));
                }
            }
            _ => {
                failed_subjects.push((sid.clone(), env.summary.clone()));
            }
        }
    }

    let backends_used: Vec<BackendKind> = backends_set.into_iter().collect();

    if !failed_subjects.is_empty() {
        let findings: Vec<Finding> = failed_subjects
            .iter()
            .enumerate()
            .map(|(i, (sid, msg))| Finding {
                id: format!("solve.each_violating.failed.{i}"),
                kind: FindingKind::Conflict,
                severity: Severity::Blocking,
                code: FindingCode::Domain(archsig_ir::DomainFindingCode::FiniteRepairUnsatisfiable),
                title: format!("failed to independently repair `{sid}`: {msg}"),
                detail: WireJson::obj([
                    ("subject", WireJson::Str(sid.clone())),
                    ("detail", WireJson::Str(msg.clone())),
                ]),
                locations: Vec::new(),
            })
            .collect();
        return finalize_compute_outcome(
            ctx,
            cache_key,
            ComputeOutcomeArgs {
                command: "solve",
                canonical_args: canon,
                verdict: Verdict::Refuted,
                interrupt_kind: None,
                summary: format!(
                    "{} (--each-violating): {} of {} violating subject(s) could not be independently repaired",
                    ch.qname,
                    failed_subjects.len(),
                    violating_vec.len()
                ),
                findings,
                candidates: Vec::new(),
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                backends_used,
                applicability_satisfied: true,
                bounded: false,
                vacuously_true_empty_fiber: false,
                reevaluation_verified: false,
                caveat: "at least one violating subject had no independent repair or conflicted on a shared slot".to_owned(),
                applicability_checks: Vec::new(),
                certificates: BTreeMap::new(),
                reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
                inputs_doc,
            },
        );
    }

    if let Some((sid, sub_env)) = undet_stop {
        let code = sub_env
            .findings
            .iter()
            .find_map(|f| match f.code {
                FindingCode::Undetermined(c) => Some(c),
                _ => None,
            })
            .unwrap_or(UndeterminedCode::ApplicabilityConditionNotMet);
        return crate::shigure_bridge::finalize_undetermined_outcome(
            ctx,
            cache_key,
            crate::shigure_bridge::UndeterminedOutcomeArgs {
                command: "solve",
                canonical_args: canon,
                code,
                limit_info: None,
                detail: format!(
                    "independent repair for `{sid}` returned undetermined: {}",
                    sub_env.summary
                ),
                backends_used,
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: false,
                missing_slots: sub_env.missing_slots,
                next_actions: sub_env.next_actions,
                inputs_doc,
            },
        );
    }

    // 4. 必須のフルスナップショット独立再評価（複数個体間の結合不変条件を厳密検算）
    let full_reeval = match evaluate_invariants_with_limit(
        ctx.ir,
        &VerifyEvalOptions {
            snapshot: Some(snap_id.to_owned()),
            targets: active_targets,
            bindings: BTreeMap::new(),
            overlay: Some(composed_overlay),
            excluded_subjects: None,
        },
        Some(ctx.control),
        jobs.max(1),
        ViolationLimit::FirstOnly,
    ) {
        Ok(o) => o,
        Err(e @ (EvalError::Interrupted { .. } | EvalError::Undetermined { .. })) => {
            return handle_eval_error(
                ctx,
                crate::shigure_bridge::EvalErrorHandleArgs {
                    command: "solve",
                    canonical_args: canon,
                    cache_key,
                    snap_id: Some(snap_id),
                    backends_used,
                    inputs_doc,
                },
                e,
            );
        }
        Err(e) => return Err(eval_err_to_ir(e)),
    };

    let mut reeval_violations: Vec<(String, String)> = Vec::new();
    for (subj_id, fname) in &merged_changed_scope {
        let subj_tq = snap
            .subjects
            .get(subj_id)
            .map(|s| s.type_qname.as_str())
            .unwrap_or(target_entity_qname);
        if ch
            .fixed_fields
            .iter()
            .any(|(tq, f)| f == fname && (tq == subj_tq || tq == target_entity_qname))
        {
            reeval_violations.push((
                ch.qname.clone(),
                format!("composed overlay modified fixed field `{subj_id}.{fname}`"),
            ));
        }
    }
    let mut reeval_undet: Option<(UndeterminedCode, String, BTreeSet<archsig_eval::SlotKey>)> =
        None;
    for out in &full_reeval {
        match &out.status {
            InvariantStatus::Established { .. } => {}
            InvariantStatus::Refuted { detail, .. } => {
                reeval_violations.push((out.qname.clone(), detail.clone()));
            }
            InvariantStatus::Undetermined {
                code,
                detail,
                missing_slots,
                ..
            } => {
                if let Some((_, _, existing_ms)) = &mut reeval_undet {
                    existing_ms.extend(missing_slots.iter().cloned());
                } else {
                    reeval_undet = Some((*code, detail.clone(), missing_slots.clone()));
                }
            }
        }
    }

    if !reeval_violations.is_empty() {
        let findings: Vec<Finding> = reeval_violations
            .iter()
            .enumerate()
            .map(|(i, (iq, det))| Finding {
                id: format!("solve.each_violating.coupled_violation.{i}"),
                kind: FindingKind::Conflict,
                severity: Severity::Blocking,
                code: FindingCode::Domain(archsig_ir::DomainFindingCode::FiniteRepairUnsatisfiable),
                title: format!(
                    "composed per-subject repairs violate coupled invariant `{iq}`: {det}"
                ),
                detail: WireJson::obj([
                    ("invariant", WireJson::Str(iq.clone())),
                    (
                        "detail",
                        WireJson::Str(format!(
                            "independent per-subject repairs failed global reevaluation on `{iq}` (subjects are coupled): {det}"
                        )),
                    ),
                ]),
                locations: Vec::new(),
            })
            .collect();
        return finalize_compute_outcome(
            ctx,
            cache_key,
            ComputeOutcomeArgs {
                command: "solve",
                canonical_args: canon,
                verdict: Verdict::Refuted,
                interrupt_kind: None,
                summary: format!(
                    "{} (--each-violating): composed repair of {} subject(s) violated {} coupled invariant(s)",
                    ch.qname,
                    violating_vec.len(),
                    reeval_violations.len()
                ),
                findings,
                candidates: Vec::new(),
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                backends_used,
                applicability_satisfied: true,
                bounded: false,
                vacuously_true_empty_fiber: false,
                reevaluation_verified: false,
                caveat: "per-subject independent repairs do not jointly satisfy coupled cross-subject invariants".to_owned(),
                applicability_checks: Vec::new(),
                certificates: BTreeMap::new(),
                reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
                inputs_doc,
            },
        );
    }

    if let Some((code, detail, ms_keys)) = reeval_undet {
        let mslots = crate::shigure_bridge::slot_keys_to_missing_slots(ctx.ir, snap_id, &ms_keys);
        return crate::shigure_bridge::finalize_undetermined_outcome(
            ctx,
            cache_key,
            crate::shigure_bridge::UndeterminedOutcomeArgs {
                command: "solve",
                canonical_args: canon,
                code,
                limit_info: None,
                detail: format!(
                    "global reevaluation of composed repair returned undetermined: {detail}"
                ),
                backends_used,
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: false,
                missing_slots: mslots,
                next_actions: Vec::new(),
                inputs_doc,
            },
        );
    }

    // 5. 全必須不変条件の独立再評価に完全通過した単一合成ハンドルを発行
    let assign_json: Vec<WireJson> = merged_assignments
        .iter()
        .map(|((subj, field), val)| {
            WireJson::obj([
                ("subject", WireJson::Str(subj.clone())),
                ("field", WireJson::Str(field.clone())),
                ("value", encode_ir_value(val)),
            ])
        })
        .collect();
    let scope_json: Vec<WireJson> = merged_changed_scope
        .iter()
        .map(|(s, f)| WireJson::Str(format!("{s}.{f}")))
        .collect();
    let repaired_json: Vec<WireJson> = violating_vec.iter().cloned().map(WireJson::Str).collect();

    let label = format!(
        "composed repair for {} violating subject(s): {}",
        violating_vec.len(),
        violating_vec.join(", ")
    );
    let cand = CandidateEntry {
        index: 0,
        kind: "repair".to_owned(),
        label,
        cost: Some(total_cost.to_display_string()),
        payload: WireJson::obj([
            ("snapshot", WireJson::Str(snap_id.to_owned())),
            ("assignments", WireJson::Arr(assign_json)),
            ("changed_scope", WireJson::Arr(scope_json)),
            ("repaired_subjects", WireJson::Arr(repaired_json.clone())),
            ("total_cost", WireJson::Str(total_cost.to_display_string())),
            ("reevaluation_verified", WireJson::Bool(true)),
        ]),
    };

    let handle_preview = crate::shigure_bridge::compute_outcome_handle(ctx, "solve", canon);
    let next_actions = vec![
        NextAction::RunCommand {
            command: format!("archsig verify --on {handle_preview}#0"),
            reason:
                "independently verify the composed multi-subject repair against all required Laws"
                    .to_owned(),
        },
        NextAction::RunCommand {
            command: format!(
                "archsig record --map <MAP> --on {handle_preview}#0 --snapshot proposed_repaired"
            ),
            reason: "materialize the composed repair as a non-polluting `proposed` snapshot"
                .to_owned(),
        },
    ];

    let mut certs = BTreeMap::new();
    certs.insert(
        "each_violating".to_owned(),
        WireJson::obj([
            ("repaired_subjects", WireJson::Arr(repaired_json)),
            ("per_subject_costs", WireJson::Obj(per_subject_costs.into())),
            ("total_cost", WireJson::Str(total_cost.to_display_string())),
            ("global_reevaluation_verified", WireJson::Bool(true)),
        ]),
    );

    finalize_compute_outcome(
        ctx,
        cache_key,
        ComputeOutcomeArgs {
            command: "solve",
            canonical_args: canon,
            verdict: Verdict::Established,
            interrupt_kind: None,
            summary: format!(
                "{} (--each-violating): composed zero-regression repair for {} violating subject(s) (total cost={})",
                ch.qname,
                violating_vec.len(),
                total_cost.to_display_string()
            ),
            findings: Vec::new(),
            candidates: vec![cand],
            missing_slots: Vec::new(),
            next_actions,
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used,
            applicability_satisfied: true,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: true,
            caveat: "each violating subject repaired independently and verified jointly by full-snapshot Strong Kleene reevaluation".to_owned(),
            applicability_checks: Vec::new(),
            certificates: certs,
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
            inputs_doc,
        },
    )
}

fn collect_value_subject_refs(val: &IrValue, snap_id: &str, out: &mut BTreeSet<String>) {
    match val {
        IrValue::SelfSubjectRef(s) => {
            out.insert(s.clone());
        }
        IrValue::SubjectRef { snapshot, subject } => {
            if snapshot == snap_id {
                out.insert(subject.clone());
            }
        }
        IrValue::Some(inner) => collect_value_subject_refs(inner, snap_id, out),
        IrValue::Tuple(vs) | IrValue::List(vs) | IrValue::Set(vs) => {
            for v in vs {
                collect_value_subject_refs(v, snap_id, out);
            }
        }
        IrValue::Map(ps) => {
            for (k, v) in ps {
                collect_value_subject_refs(k, snap_id, out);
                collect_value_subject_refs(v, snap_id, out);
            }
        }
        IrValue::Ctor { args, .. } => {
            for a in args {
                collect_value_subject_refs(a, snap_id, out);
            }
        }
        IrValue::Unit
        | IrValue::Bool(_)
        | IrValue::Str(_)
        | IrValue::Int(_)
        | IrValue::Rat(_)
        | IrValue::Fp { .. }
        | IrValue::Ident(_)
        | IrValue::None
        | IrValue::Fn { .. } => {}
    }
}
