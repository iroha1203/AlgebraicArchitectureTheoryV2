//! `compose --migrate`（モード 5: 同時変更幅・最小橋・状態グラフ・自動木分解 `tree_groupoid`・`path`・多段 `transfer`）。

use crate::compose::migrate_protocol::{MigrateProtoExec, run_migrate_protocol};
use crate::compose::migrate_transfer::{MigrateCorrOutcome, run_transfer_and_path};
use crate::compose::migrate_tree::build_auto_tree_groupoid;
use crate::compose::{
    ComposeRequest, ComposeUndetArgs, cancelled_signal_from_condition,
    eval_err_to_compose_interrupted_or_ir, finalize_compose_undet, resolve_migration,
};
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, build_shigure_provenance, finalize_compute_outcome,
    finalize_interrupted, map_shigure_verdict, map_silence_reason, run_shigure_guarded,
    shigure_checks_to_ir,
};
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, Finding, FindingKind, IrError, IrMigrationClause,
    IrResult, NextAction, ProofScopeKind, ResponseEnvelope, Severity, UndeterminedCode, Verdict,
    WireJson,
};
use archsig_shigure::algebra::scalar::Rat;
use archsig_shigure::ir::migration_plan::{
    MigrationPlanTaskSpec, NamedBridgeEdgeSpec, NamedBridgesSpec, StateGraphEdgeSpec,
    StateGraphSpec, StateGraphStateSpec, validate_migration_plan_task,
};
use archsig_shigure::ir::provenance::MathClause;
use archsig_shigure::ir::result::Verdict as ShVerdict;
use archsig_shigure::ir::term::CoeffDomain;
use archsig_shigure::solver::solve_migration_plan_task;
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};

pub fn run_migrate(
    ctx: &CompileCtx<'_>,
    canon: &str,
    cache_key: Option<&CommandCacheKey>,
    req: &ComposeRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let mut backends = vec![BackendKind::MigrationPlan, BackendKind::TreeGroupoid];
    if !req.correspondences.is_empty() {
        backends.push(BackendKind::Path);
        backends.push(BackendKind::Transfer);
    }
    let inputs_doc = WireJson::obj([
        ("mode", WireJson::Str("migrate".to_owned())),
        (
            "migration",
            req.migration
                .as_ref()
                .map_or(WireJson::Null, |m| WireJson::Str(m.clone())),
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

    let mig_name = req.migration.as_deref().ok_or_else(|| {
        IrError::usage(
            "missing_flag",
            "`compose --migrate <MigrationDecl>` requires a migration declaration name",
        )
    })?;
    let mig = resolve_migration(ctx.ir, mig_name)?;

    let eff_max_steps = req.max_steps.or(mig.max_steps);
    if eff_max_steps.is_none() {
        return finalize_compose_undet(
            ctx,
            ComposeUndetArgs {
                canon,
                cache_key,
                backends,
                scope_kind: ProofScopeKind::BoundedModelCheck,
                code: UndeterminedCode::UnboundedSearchOutOfScope,
                detail: format!(
                    "migration `{}` has no finite `max_steps` or `--max-steps` (unbounded search N-9)",
                    mig.qname
                ),
                locations: Vec::new(),
                next_actions: vec![NextAction::RunCommand {
                    command: format!("archsig compose --migrate {} --max-steps 4", mig.qname),
                    reason:
                        "provide a finite step bound `--max-steps` for bounded migration planning"
                            .to_owned(),
                }],
                inputs_doc,
            },
        );
    }

    let mut phases: Vec<(String, u64)> = Vec::new();
    let mut bridges = Vec::new();
    let mut steps = Vec::new();
    for cl in &mig.clauses {
        match cl {
            IrMigrationClause::Phase { id, resource, .. } => {
                phases.push((id.clone(), resource.unwrap_or(0)));
            }
            IrMigrationClause::Bridge {
                id, left, right, ..
            } => {
                bridges.push((id.clone(), left.clone(), right.clone()));
            }
            IrMigrationClause::Step {
                id,
                from_phase,
                to_phase,
                cost,
                width,
                ..
            } => {
                steps.push((
                    id.clone(),
                    from_phase.clone(),
                    to_phase.clone(),
                    cost.clone(),
                    width.unwrap_or(1),
                ));
            }
            _ => {}
        }
    }

    // 1. NamedBridgesSpec 構成
    let named_bridges = if !bridges.is_empty() {
        let mut verts: Vec<String> = phases.iter().map(|(id, _)| id.clone()).collect();
        for (_, u, v) in &bridges {
            if !verts.contains(u) {
                verts.push(u.clone());
            }
            if !verts.contains(v) {
                verts.push(v.clone());
            }
        }
        let edges: Vec<NamedBridgeEdgeSpec> = bridges
            .iter()
            .map(|(id, u, v)| NamedBridgeEdgeSpec {
                id: id.clone(),
                u: u.clone(),
                v: v.clone(),
            })
            .collect();
        let max_width = Some(
            mig.max_concurrent_changes
                .unwrap_or(verts.len().max(1) as u64),
        );
        Some(NamedBridgesSpec {
            vertices: verts,
            edges,
            max_width,
            bridge_budget: mig.max_temporary_bridges,
            fixed_stages: None,
        })
    } else {
        None
    };

    let (sg_start, sg_goal) = if phases.len() >= 2 {
        (
            Some(req.from_phase.clone().unwrap_or_else(|| phases[0].0.clone())),
            Some(
                req.to_phase
                    .clone()
                    .unwrap_or_else(|| phases[phases.len() - 1].0.clone()),
            ),
        )
    } else {
        (req.from_phase.clone(), req.to_phase.clone())
    };

    // 1b. フェーズ不変条件・操作遷移を含む場合、ProtocolExecutionSpec による実行経路・直接切替検査を先行実行
    let proto_res = match run_migrate_protocol(
        ctx,
        mig,
        sg_start.as_deref(),
        sg_goal.as_deref(),
        eff_max_steps.unwrap_or(2) as usize,
    )? {
        MigrateProtoExec::None => None,
        MigrateProtoExec::Ready(r) => Some(*r),
        MigrateProtoExec::Inapplicable(detail) => {
            return finalize_compose_undet(
                ctx,
                ComposeUndetArgs {
                    canon,
                    cache_key,
                    backends,
                    scope_kind: ProofScopeKind::BoundedModelCheck,
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail,
                    locations: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                },
            );
        }
        MigrateProtoExec::Interrupted(sig, detail) => {
            return finalize_interrupted(ctx, "compose", canon, sig, detail, backends, inputs_doc);
        }
    };
    if proto_res.is_some() && !backends.contains(&BackendKind::Path) {
        backends.push(BackendKind::Path);
    }
    let excluded_direct_steps: BTreeSet<String> = match &proto_res {
        Some(pr) if matches!(pr.outcome.verdict, ShVerdict::Established) => {
            pr.rejected_direct_step_ids.clone()
        }
        _ => BTreeSet::new(),
    };

    // 2. StateGraphSpec 構成
    let state_graph = if phases.len() >= 2 {
        let states: Vec<StateGraphStateSpec> = phases
            .iter()
            .map(|(id, resource)| StateGraphStateSpec {
                id: id.clone(),
                resource: *resource,
            })
            .collect();
        let start = sg_start.clone().expect("start phase");
        let goal = sg_goal.clone().expect("goal phase");
        let sg_edges: Vec<StateGraphEdgeSpec> = steps
            .iter()
            .filter(|(id, _, _, _, _)| !excluded_direct_steps.contains(id))
            .filter_map(|(id, from_o, to_o, cost_o, width)| {
                let (Some(from), Some(to)) = (from_o, to_o) else {
                    return None;
                };
                let c_rat = cost_o
                    .as_ref()
                    .and_then(crate::compose::rat_or_int_to_rat)
                    .unwrap_or_else(|| Rat::from_int(BigInt::from(1)));
                Some(StateGraphEdgeSpec {
                    id: id.clone(),
                    from: from.clone(),
                    to: to.clone(),
                    cost: c_rat,
                    width: *width,
                })
            })
            .collect();
        if !sg_edges.is_empty() {
            Some(StateGraphSpec {
                states,
                edges: sg_edges,
                start,
                goal,
                max_width: mig.max_concurrent_changes.unwrap_or(1),
            })
        } else {
            None
        }
    } else {
        None
    };

    // 3. 自動木分解 TreeGroupoidSpec 構成（groupoid 回復接続、拒否済み危険直接ステップは候補から除外）
    let tree_groupoid = match build_auto_tree_groupoid(
        mig,
        eff_max_steps.unwrap_or(2) as usize,
        ctx.ir.limits.max_enum_points,
        sg_start.as_deref(),
        sg_goal.as_deref(),
        &excluded_direct_steps,
    )? {
        Ok(tg) => tg,
        Err(detail) => {
            return finalize_compose_undet(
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
            );
        }
    };

    if named_bridges.is_none() && state_graph.is_none() && tree_groupoid.is_none() {
        return finalize_compose_undet(
            ctx,
            ComposeUndetArgs {
                canon,
                cache_key,
                backends,
                scope_kind: ProofScopeKind::BoundedModelCheck,
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: format!(
                    "migration `{}` declares no bridges, phase state graph, or step decomposition",
                    mig.qname
                ),
                locations: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
            },
        );
    }

    let mut prov = build_shigure_provenance(ctx.ir, vec![MathClause::AatAppEProbEDot1]);
    if prov.origins.is_empty() {
        prov = archsig_shigure::ir::provenance::Provenance::default();
    }
    let mp_spec = MigrationPlanTaskSpec {
        name: mig.qname.clone(),
        coeff_domain: CoeffDomain::Q,
        named_bridges,
        state_graph,
        tree_groupoid,
        unbounded_paths: false,
        infinite_candidates: false,
        provenance: prov,
        undeclared_unobserved_slots: Vec::new(),
    };
    let checked_mp = validate_migration_plan_task(mp_spec)
        .map_err(|e| IrError::invalid("migration_plan_validation", e.to_string()))?;
    let mp_out = match run_shigure_guarded(ctx.ir, ctx.control, || {
        solve_migration_plan_task(&checked_mp)
    }) {
        Ok(o) => o,
        Err(e) => {
            return eval_err_to_compose_interrupted_or_ir(ctx, canon, backends, inputs_doc, e);
        }
    };

    // 4. correspondence 鎖が指定された場合、多段移送 transfer + 明示長 path を実行
    let corr_res = run_transfer_and_path(ctx, req, eff_max_steps)?;
    let (transfer_out, path_out) = match corr_res {
        Some(MigrateCorrOutcome::Interrupted(sig, detail)) => {
            return finalize_interrupted(ctx, "compose", canon, sig, detail, backends, inputs_doc);
        }
        Some(MigrateCorrOutcome::Unbounded(detail)) => {
            return finalize_compose_undet(
                ctx,
                ComposeUndetArgs {
                    canon,
                    cache_key,
                    backends,
                    scope_kind: ProofScopeKind::BoundedModelCheck,
                    code: UndeterminedCode::UnboundedSearchOutOfScope,
                    detail,
                    locations: Vec::new(),
                    next_actions: vec![NextAction::RunCommand {
                        command: format!("archsig compose --migrate {} --max-steps 4", mig.qname),
                        reason: "provide finite bound for old word lift search".to_owned(),
                    }],
                    inputs_doc,
                },
            );
        }
        Some(MigrateCorrOutcome::Undetermined(code, detail)) => {
            return finalize_compose_undet(
                ctx,
                ComposeUndetArgs {
                    canon,
                    cache_key,
                    backends,
                    scope_kind: ProofScopeKind::BoundedModelCheck,
                    code,
                    detail,
                    locations: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                },
            );
        }
        Some(MigrateCorrOutcome::Executed(t, p)) => (Some(*t), *p),
        None => (None, None),
    };

    // 全タスクの結果を集約
    let mut outcomes = vec![("migration_plan", &mp_out)];
    if let Some(ref po) = path_out {
        outcomes.push(("path", po));
    }
    if let Some(ref to) = transfer_out {
        outcomes.push(("transfer", to));
    }
    if let Some(ref pr) = proto_res {
        outcomes.push(("protocol", &pr.outcome));
    }

    for (tag, o) in &outcomes {
        if let ShVerdict::Undetermined(
            archsig_shigure::ir::result::SilenceReason::ApplicabilityConditionNotMet {
                condition,
                detail,
            },
        ) = &o.verdict
            && let Some(sig) = cancelled_signal_from_condition(condition)
        {
            return finalize_interrupted(
                ctx,
                "compose",
                canon,
                sig,
                detail.clone(),
                backends,
                inputs_doc,
            );
        }
        if let ShVerdict::Undetermined(reason) = &o.verdict {
            let (code, detail, mut acts) = map_silence_reason(reason);
            if acts.is_empty() && code == UndeterminedCode::UnboundedSearchOutOfScope {
                acts.push(NextAction::RunCommand {
                    command: format!("archsig compose --migrate {} --max-steps 4", mig.qname),
                    reason: "specify bounded steps".to_owned(),
                });
            }
            return finalize_compose_undet(
                ctx,
                ComposeUndetArgs {
                    canon,
                    cache_key,
                    backends,
                    scope_kind: ProofScopeKind::BoundedModelCheck,
                    code,
                    detail: format!("{tag}: {detail}"),
                    locations: Vec::new(),
                    next_actions: acts,
                    inputs_doc,
                },
            );
        }
    }

    let any_refuted = outcomes
        .iter()
        .any(|(_, o)| matches!(o.verdict, ShVerdict::Refuted));
    let mut verdict = if any_refuted {
        Verdict::Refuted
    } else {
        map_shigure_verdict(&mp_out.verdict)
    };

    let mut certs = BTreeMap::new();
    let mut findings = Vec::new();
    let mut checks = Vec::new();
    for (tag, o) in &outcomes {
        certs.insert((*tag).to_owned(), o.to_json());
        checks.extend(shigure_checks_to_ir(&o.applicability));
        if matches!(o.verdict, ShVerdict::Refuted) {
            if let Some(ew) = &o.empty_witness {
                certs.insert("empty_witness".to_owned(), ew.to_json());
                findings.push(Finding {
                    id: format!("f_mig_{tag}"),
                    kind: FindingKind::Obstruction,
                    severity: Severity::Blocking,
                    code: format!("migrate_{tag}_refuted"),
                    title: format!("migration {tag} refuted (verified={})", ew.verified),
                    detail: ew.to_json(),
                    locations: Vec::new(),
                });
            } else if *tag == "protocol" {
                findings.push(Finding {
                    id: "f_mig_protocol".to_owned(),
                    kind: FindingKind::Obstruction,
                    severity: Severity::Blocking,
                    code: "migrate_protocol_refuted".to_owned(),
                    title: "migration protocol execution refuted within step bound".to_owned(),
                    detail: o.to_json(),
                    locations: Vec::new(),
                });
            }
        }
    }

    if let Some(ref pr) = proto_res {
        let ds_doc = pr
            .direct_switch_outcome
            .as_ref()
            .map(|o| o.to_json())
            .unwrap_or(WireJson::Null);
        certs.insert(
            "protocol_direct_switch".to_owned(),
            WireJson::obj([
                (
                    "direct_switch_rejected",
                    WireJson::Bool(pr.direct_switch_rejected),
                ),
                (
                    "checked_lengths",
                    WireJson::Arr(
                        pr.checked_lengths
                            .iter()
                            .map(|&l| WireJson::Nat(l as u64))
                            .collect(),
                    ),
                ),
                ("direct_switch_outcome", ds_doc),
            ]),
        );
        if pr.direct_switch_rejected
            && (matches!(pr.outcome.verdict, ShVerdict::Refuted) || pr.has_direct_declared)
        {
            let severity = if matches!(pr.outcome.verdict, ShVerdict::Refuted) {
                Severity::Blocking
            } else {
                Severity::Warning
            };
            findings.push(Finding {
                id: "f_mig_direct_switch".to_owned(),
                kind: FindingKind::Obstruction,
                severity,
                code: "protocol_direct_switch_rejected".to_owned(),
                title: "direct active-phase switch rejected by protocol execution check"
                    .to_owned(),
                detail: pr
                    .direct_switch_outcome
                    .as_ref()
                    .map(|o| o.to_json())
                    .unwrap_or_else(|| WireJson::obj([("rejected", WireJson::Bool(true))])),
                locations: Vec::new(),
            });
        }
    }

    match crate::compose::tower_lim1::check_migrate_correspondence_tower(ctx, &req.correspondences)?
    {
        crate::compose::tower_lim1::MigrateTowerOutcome::None => {}
        crate::compose::tower_lim1::MigrateTowerOutcome::Interrupted(sig, detail) => {
            return finalize_interrupted(ctx, "compose", canon, sig, detail, backends, inputs_doc);
        }
        crate::compose::tower_lim1::MigrateTowerOutcome::ResourceLimitExceeded(detail) => {
            if !backends.contains(&BackendKind::Diagnostics) {
                backends.push(BackendKind::Diagnostics);
            }
            return finalize_compose_undet(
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
            );
        }
        crate::compose::tower_lim1::MigrateTowerOutcome::Undetermined(detail) => {
            if !backends.contains(&BackendKind::Diagnostics) {
                backends.push(BackendKind::Diagnostics);
            }
            return finalize_compose_undet(
                ctx,
                ComposeUndetArgs {
                    canon,
                    cache_key,
                    backends,
                    scope_kind: ProofScopeKind::BoundedModelCheck,
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail,
                    locations: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                },
            );
        }
        crate::compose::tower_lim1::MigrateTowerOutcome::Report { report, finding } => {
            if !backends.contains(&BackendKind::Diagnostics) {
                backends.push(BackendKind::Diagnostics);
            }
            certs.insert(
                "tower_lim1".to_owned(),
                crate::compose::tower_lim1::shigure_json_to_wire(&report.to_json()),
            );
            if let Some(f) = finding {
                verdict = Verdict::Refuted;
                findings.push(f);
            } else if let archsig_shigure::algebra::tower_lim1::TowerLim1Status::Undetermined {
                detail,
            } = &report.lim1_status
            {
                return finalize_compose_undet(
                    ctx,
                    ComposeUndetArgs {
                        canon,
                        cache_key,
                        backends,
                        scope_kind: ProofScopeKind::BoundedModelCheck,
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        detail: detail.clone(),
                        locations: Vec::new(),
                        next_actions: Vec::new(),
                        inputs_doc,
                    },
                );
            }
        }
    }

    match crate::compose::holonomy_lift::check_compose_holonomy_symmetry(
        ctx,
        &req.correspondences,
        &req.snapshots,
    )? {
        crate::compose::holonomy_lift::HolonomyCheckOutcome::None => {}
        crate::compose::holonomy_lift::HolonomyCheckOutcome::Interrupted(sig, detail) => {
            return finalize_interrupted(ctx, "compose", canon, sig, detail, backends, inputs_doc);
        }
        crate::compose::holonomy_lift::HolonomyCheckOutcome::ResourceLimitExceeded(detail) => {
            if !backends.contains(&BackendKind::Diagnostics) {
                backends.push(BackendKind::Diagnostics);
            }
            return finalize_compose_undet(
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
            );
        }
        crate::compose::holonomy_lift::HolonomyCheckOutcome::Undetermined {
            code,
            detail,
            missing_slots,
        } => {
            if !backends.contains(&BackendKind::Diagnostics) {
                backends.push(BackendKind::Diagnostics);
            }
            let f = Finding {
                id: "compose.migrate.holonomy.undetermined".to_owned(),
                kind: FindingKind::UndeterminedReason,
                severity: Severity::Blocking,
                code: code.as_str().to_owned(),
                title: detail.clone(),
                detail: archsig_ir::finding_detail::undetermined_detail(code, &detail),
                locations: Vec::new(),
            };
            return finalize_compute_outcome(
                ctx,
                cache_key,
                ComputeOutcomeArgs {
                    command: "compose",
                    canonical_args: canon,
                    verdict: Verdict::Undetermined,
                    interrupt_kind: None,
                    summary: format!("compose --migrate symmetry lift undetermined: {detail}"),
                    findings: vec![f],
                    candidates: Vec::new(),
                    missing_slots,
                    next_actions: Vec::new(),
                    scope_kind: ProofScopeKind::PartialEvaluation,
                    backends_used: backends,
                    applicability_satisfied: false,
                    bounded: false,
                    vacuously_true_empty_fiber: false,
                    reevaluation_verified: false,
                    caveat: detail,
                    applicability_checks: Vec::new(),
                    certificates: BTreeMap::new(),
                    reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
                    inputs_doc,
                },
            );
        }
        crate::compose::holonomy_lift::HolonomyCheckOutcome::Report { report, finding } => {
            if !backends.contains(&BackendKind::Diagnostics) {
                backends.push(BackendKind::Diagnostics);
            }
            certs.insert(
                "holonomy_h2".to_owned(),
                crate::compose::tower_lim1::shigure_json_to_wire(&report.to_json()),
            );
            if let Some(f) = finding {
                verdict = Verdict::Refuted;
                findings.push(f);
            }
        }
    }

    let cands = if verdict == Verdict::Established {
        if let Some(mp_detail) = mp_out.migration_plan()
            && let Some(tg) = &mp_detail.tree_groupoid
            && !tg.optimal_objects.is_empty()
        {
            let mut entries = Vec::with_capacity(tg.optimal_objects.len());
            for (idx, opt_obj) in tg.optimal_objects.iter().enumerate() {
                let mut step_pairs: Vec<(usize, &str)> = opt_obj
                    .iter()
                    .filter_map(|(k, v)| {
                        k.strip_prefix("__grp_step_")
                            .and_then(|s| s.parse::<usize>().ok())
                            .map(|si| (si, v.as_str()))
                    })
                    .collect();
                step_pairs.sort_by_key(|(si, _)| *si);
                let path_steps: Vec<String> = step_pairs
                    .into_iter()
                    .map(|(_, s)| s.to_owned())
                    .collect();
                let cost_str = tg.min_total_cost.clone();
                let payload = if idx == 0 {
                    mp_out.to_json()
                } else {
                    WireJson::obj([
                        (
                            "optimal_path",
                            WireJson::Arr(path_steps.iter().cloned().map(WireJson::Str).collect()),
                        ),
                        (
                            "assignment",
                            WireJson::Obj(
                                opt_obj
                                    .iter()
                                    .map(|(k, v)| (k.clone(), WireJson::Str(v.clone())))
                                    .collect(),
                            ),
                        ),
                        (
                            "min_total_cost",
                            cost_str.clone().map_or(WireJson::Null, WireJson::Str),
                        ),
                    ])
                };
                let label = if path_steps.is_empty() {
                    format!(
                        "migration `{}` optimal assignment #{}",
                        mig.qname, idx
                    )
                } else {
                    format!(
                        "migration `{}` path #{}: {} (cost={})",
                        mig.qname,
                        idx,
                        path_steps.join(" -> "),
                        cost_str.as_deref().unwrap_or("?")
                    )
                };
                entries.push(CandidateEntry {
                    index: idx,
                    kind: "migration_plan".to_owned(),
                    label,
                    cost: cost_str,
                    payload,
                });
            }
            entries
        } else {
            vec![CandidateEntry {
                index: 0,
                kind: "migration_plan".to_owned(),
                label: format!(
                    "migration `{}` verified with max_steps={} (auto tree decomposition + state graph + transfer)",
                    mig.qname,
                    eff_max_steps.unwrap_or(0)
                ),
                cost: None,
                payload: mp_out.to_json(),
            }]
        }
    } else {
        Vec::new()
    };

    finalize_compute_outcome(
        ctx,
        cache_key,
        ComputeOutcomeArgs {
            command: "compose",
            canonical_args: canon,
            verdict,
            interrupt_kind: None,
            summary: format!("migration plan `{}`: {verdict:?}", mig.qname),
            findings,
            candidates: cands,
            missing_slots: Vec::new(),
            next_actions: Vec::new(),
            scope_kind: ProofScopeKind::BoundedModelCheck,
            backends_used: backends,
            applicability_satisfied: true,
            bounded: true,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: verdict == Verdict::Established,
            caveat:
                "computed via named_bridges, state_graph, auto tree_groupoid, path, and transfer"
                    .to_owned(),
            applicability_checks: checks,
            certificates: certs,
            reevaluation_doc: WireJson::obj([(
                "checked",
                WireJson::Bool(verdict == Verdict::Established),
            )]),
            inputs_doc,
        },
    )
}
