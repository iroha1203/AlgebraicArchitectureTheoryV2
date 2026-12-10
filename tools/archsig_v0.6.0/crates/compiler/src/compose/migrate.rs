//! `compose --migrate`（モード 5: 同時変更幅・最小橋・状態グラフ・自動木分解 `tree_groupoid`・`path`・多段 `transfer`）。

use crate::compose::migrate_protocol::{MigrateProtoExec, run_migrate_protocol};
use crate::compose::migrate_reeval::{
    MigrateReevalArgs, build_migration_candidates, reevaluate_migration_outcome,
};
use crate::compose::migrate_transfer::{MigrateCorrOutcome, run_transfer_and_path};
use crate::compose::migrate_tree::build_auto_tree_groupoid;
use crate::compose::{
    ComposeRequest, ComposeUndetArgs, ComposeUndetPayload, cancelled_signal_from_condition,
    finalize_compose_undet, finalize_compose_undet_structured, resolve_migration,
};
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, UndeterminedOutcomeArgs, actions_for_undetermined,
    finalize_compute_outcome, finalize_interrupted, finalize_undetermined_outcome,
    handle_eval_err_or_undet, map_shigure_verdict, map_silence_reason, raw_slots_to_keys,
    run_shigure_guarded, run_shigure_validated, shigure_checks_to_ir,
    silence_reason_guarded_operations, silence_reason_limit_info, silence_reason_unobserved_slots,
    slot_keys_to_missing_slots,
};
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, EvidenceDoc, Finding, FindingCode, FindingKind, IrError, IrMigrationClause,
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
    let ComposeRequest::Migrate {
        correspondences,
        snapshots,
        migration,
        max_steps,
        from_phase,
        to_phase,
        require_full_domain: _,
    } = req
    else {
        return Err(IrError::usage(
            "invalid_mode",
            "expected Migrate compose mode",
        ));
    };
    let mut backends = vec![BackendKind::MigrationPlan, BackendKind::TreeGroupoid];
    if !correspondences.is_empty() {
        backends.push(BackendKind::Path);
        backends.push(BackendKind::Transfer);
    }
    let inputs_doc = WireJson::obj([
        ("mode", WireJson::Str("migrate".to_owned())),
        (
            "migration",
            migration
                .as_ref()
                .map_or(WireJson::Null, |m| WireJson::Str(m.clone())),
        ),
        (
            "correspondences",
            WireJson::Arr(correspondences.iter().cloned().map(WireJson::Str).collect()),
        ),
    ]);

    let mig_name = migration.as_deref().ok_or_else(|| {
        IrError::usage(
            "missing_flag",
            "`compose --migrate <MigrationDecl>` requires a migration declaration name",
        )
    })?;
    let mig = resolve_migration(ctx.ir, mig_name)?;

    let eff_max_steps = (*max_steps).or(mig.max_steps);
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
    let mut has_explicit_after = false;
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
                after,
                ..
            } => {
                if !after.is_empty() {
                    has_explicit_after = true;
                }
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

    let has_directed_steps = steps
        .iter()
        .any(|(_, from_o, to_o, _, _)| from_o.is_some() && to_o.is_some());
    let _ = has_explicit_after;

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
            Some(from_phase.clone().unwrap_or_else(|| phases[0].0.clone())),
            Some(
                to_phase
                    .clone()
                    .unwrap_or_else(|| phases[phases.len() - 1].0.clone()),
            ),
        )
    } else {
        (from_phase.clone(), to_phase.clone())
    };

    // 1a. 同時変更幅上限（`max_concurrent_changes`）を超えるステップ、およびそれらに `after` 依存する
    // ステップを全ソルバ共通で推移的に先行除外
    let mut width_excluded_steps: BTreeSet<String> = match mig.max_concurrent_changes {
        Some(mw) => steps
            .iter()
            .filter(|(_, _, _, _, w)| *w > mw)
            .map(|(id, _, _, _, _)| id.clone())
            .collect(),
        None => BTreeSet::new(),
    };
    loop {
        let mut added = false;
        for cl in &mig.clauses {
            if let IrMigrationClause::Step { id, after, .. } = cl
                && !width_excluded_steps.contains(id)
                && after.iter().any(|dep| width_excluded_steps.contains(dep))
            {
                width_excluded_steps.insert(id.clone());
                added = true;
            }
        }
        if !added {
            break;
        }
    }

    // 1b. フェーズ不変条件・操作遷移を含む場合、ProtocolExecutionSpec による実行経路・直接切替検査を先行実行
    let proto_res = match run_migrate_protocol(
        ctx,
        mig,
        sg_start.as_deref(),
        sg_goal.as_deref(),
        eff_max_steps.unwrap_or(2) as usize,
        &width_excluded_steps,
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
        MigrateProtoExec::Undetermined(payload) => {
            return finalize_migrate_payload(
                ctx, req, canon, cache_key, backends, inputs_doc, *payload,
            );
        }
        MigrateProtoExec::Interrupted(sig, detail) => {
            return finalize_interrupted(ctx, "compose", canon, sig, detail, backends, inputs_doc);
        }
    };
    if proto_res.is_some() && !backends.contains(&BackendKind::Path) {
        backends.push(BackendKind::Path);
    }
    let mut excluded_steps: BTreeSet<String> = width_excluded_steps.clone();
    if let Some(pr) = &proto_res {
        excluded_steps.extend(pr.rejected_direct_step_ids.iter().cloned());
        match &pr.outcome.verdict {
            ShVerdict::Established => {
                // プロトコル受理経路に一度も現れない有向ステップは状態グラフ・木分解の最適化対象から除外する。
                for (id, from_o, to_o, _, _) in &steps {
                    if from_o.is_some() && to_o.is_some() && !pr.valid_step_ids.contains(id) {
                        excluded_steps.insert(id.clone());
                    }
                }
            }
            ShVerdict::Refuted => {
                for (id, from_o, to_o, _, _) in &steps {
                    if from_o.is_some() && to_o.is_some() {
                        excluded_steps.insert(id.clone());
                    }
                }
            }
            ShVerdict::Undetermined(_) => {}
        }
    }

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
            .filter(|(id, _, _, _, _)| !excluded_steps.contains(id))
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
        let sg_max_width = mig
            .max_concurrent_changes
            .unwrap_or_else(|| steps.iter().map(|s| s.4).max().unwrap_or(1).max(1));
        if !sg_edges.is_empty() {
            Some(StateGraphSpec {
                states,
                edges: sg_edges,
                start,
                goal,
                max_width: sg_max_width,
            })
        } else {
            None
        }
    } else {
        None
    };

    // 3. 自動木分解 TreeGroupoidSpec 構成（groupoid 回復接続、幅超過・プロトコル拒否ステップは候補から除外）
    let tree_groupoid = match build_auto_tree_groupoid(
        mig,
        eff_max_steps.unwrap_or(2) as usize,
        ctx.ir.limits.max_enum_points,
        sg_start.as_deref(),
        sg_goal.as_deref(),
        &excluded_steps,
    )? {
        Ok(tg) => tg,
        Err((limit_info, detail)) => {
            return crate::compose::finalize_compose_undet_with_limit(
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
            );
        }
    };

    let has_declared_steps = !steps.is_empty();
    let proto_refuted = proto_res
        .as_ref()
        .is_some_and(|pr| matches!(pr.outcome.verdict, ShVerdict::Refuted));
    let all_steps_width_excluded = has_declared_steps
        && !width_excluded_steps.is_empty()
        && steps
            .iter()
            .all(|(id, _, _, _, _)| width_excluded_steps.contains(id));
    let mandatory_undirected_excluded = steps.iter().any(|(id, from_o, to_o, _, _)| {
        from_o.is_none() && to_o.is_none() && width_excluded_steps.contains(id)
    });
    let width_infeasible = all_steps_width_excluded || mandatory_undirected_excluded;

    let mp_out = if width_infeasible {
        None
    } else if named_bridges.is_none() && state_graph.is_none() && tree_groupoid.is_none() {
        if !proto_refuted {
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
        None
    } else {
        let prov = crate::shigure_bridge::build_shigure_provenance_or_fallback(
            ctx.ir,
            None,
            vec![MathClause::AatAppEProbEDot1],
        );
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
        let checked_mp =
            match run_shigure_validated(ctx.ir, ctx.control, "migration_plan_validation", || {
                validate_migration_plan_task(mp_spec)
            }) {
                Ok(c) => c,
                Err(archsig_eval::EvalError::Invalid(detail)) => {
                    return finalize_compose_undet(
                        ctx,
                        ComposeUndetArgs {
                            canon,
                            cache_key,
                            backends,
                            scope_kind: ProofScopeKind::BoundedModelCheck,
                            code: UndeterminedCode::ApplicabilityConditionNotMet,
                            detail: format!("migration_plan validation failed: {detail}"),
                            locations: Vec::new(),
                            next_actions: Vec::new(),
                            inputs_doc,
                        },
                    );
                }
                Err(e) => {
                    return handle_eval_err_or_undet(
                        ctx, "compose", canon, backends, inputs_doc, e,
                    );
                }
            };
        match run_shigure_guarded(ctx.ir, ctx.control, || {
            solve_migration_plan_task(&checked_mp)
        }) {
            Ok(o) => Some(o),
            Err(e) => {
                return crate::compose::eval_err_to_compose_interrupted_or_ir(
                    ctx, canon, backends, inputs_doc, e,
                );
            }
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
        Some(MigrateCorrOutcome::Undetermined(payload)) => {
            return finalize_migrate_payload(
                ctx, req, canon, cache_key, backends, inputs_doc, *payload,
            );
        }
        Some(MigrateCorrOutcome::Executed(t, p)) => (Some(*t), *p),
        None => (None, None),
    };

    // 全タスクの結果を集約
    let mut outcomes = Vec::new();
    if let Some(ref mp) = mp_out {
        outcomes.push(("migration_plan", mp));
    }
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
            let limit_info = silence_reason_limit_info(reason);
            let snap_id = snapshots.first().map(String::as_str).unwrap_or("");
            let slot_keys = raw_slots_to_keys(
                (!snap_id.is_empty()).then_some(snap_id),
                silence_reason_unobserved_slots(reason),
            );
            let mslots = slot_keys_to_missing_slots(ctx.ir, snap_id, &slot_keys);
            let guarded_ops = silence_reason_guarded_operations(reason).to_vec();
            if acts.is_empty() && code == UndeterminedCode::UnboundedSearchOutOfScope {
                acts.push(NextAction::RunCommand {
                    command: format!("archsig compose --migrate {} --max-steps 4", mig.qname),
                    reason: "specify bounded steps".to_owned(),
                });
            }
            return finalize_compose_undet_structured(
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
                limit_info,
                mslots,
                guarded_ops,
            );
        }
    }

    let any_refuted = proto_refuted
        || width_infeasible
        || outcomes
            .iter()
            .any(|(_, o)| matches!(o.verdict, ShVerdict::Refuted));
    let mut verdict = if any_refuted {
        Verdict::Refuted
    } else if let Some(ref mp) = mp_out {
        map_shigure_verdict(&mp.verdict)
    } else {
        Verdict::Refuted
    };

    let mut certs = BTreeMap::new();
    let mut findings = Vec::new();
    let mut checks = Vec::new();
    if width_infeasible && !proto_refuted {
        let excluded_list: Vec<String> = width_excluded_steps.iter().cloned().collect();
        let mw = mig.max_concurrent_changes.unwrap_or(0);
        findings.push(Finding {
            id: "f_mig_width_limit".to_owned(),
            kind: FindingKind::Obstruction,
            severity: Severity::Blocking,
            code: FindingCode::Domain(archsig_ir::DomainFindingCode::MigrateMigrationPlanRefuted),
            title: format!(
                "migration `{}` has inadmissible step(s) under max_concurrent_changes={mw}",
                mig.qname
            ),
            detail: WireJson::obj([
                (
                    "generators",
                    WireJson::Arr(vec![WireJson::Str(format!(
                        "required step(s) exceed max_concurrent_changes={mw}: {}",
                        excluded_list.join(", ")
                    ))]),
                ),
                (
                    "cofactors",
                    WireJson::Arr(vec![WireJson::Str("1".to_owned())]),
                ),
                ("verified", WireJson::Bool(true)),
                ("max_concurrent_changes", WireJson::Nat(mw)),
                (
                    "excluded_steps",
                    WireJson::Arr(excluded_list.into_iter().map(WireJson::Str).collect()),
                ),
            ]),
            locations: Vec::new(),
        });
    }
    for (tag, o) in &outcomes {
        certs.insert((*tag).to_owned(), o.to_json());
        checks.extend(shigure_checks_to_ir(&o.applicability));
        if matches!(o.verdict, ShVerdict::Refuted) {
            if *tag == "protocol" {
                if let Some(ew) = &o.empty_witness {
                    certs.insert("empty_witness".to_owned(), ew.to_json());
                }
                findings.push(Finding {
                    id: "f_mig_protocol".to_owned(),
                    kind: FindingKind::Obstruction,
                    severity: Severity::Blocking,
                    code: FindingCode::Domain(
                        archsig_ir::DomainFindingCode::MigrateProtocolRefuted,
                    ),
                    title: "migration protocol execution refuted within step bound".to_owned(),
                    detail: o.to_json(),
                    locations: Vec::new(),
                });
            } else if let Some(ew) = &o.empty_witness {
                let code = match *tag {
                    "migration_plan" => archsig_ir::DomainFindingCode::MigrateMigrationPlanRefuted,
                    "path" => archsig_ir::DomainFindingCode::MigratePathRefuted,
                    "transfer" => archsig_ir::DomainFindingCode::MigrateTransferRefuted,
                    other => {
                        return Err(IrError::invalid_envelope(format!(
                            "unexpected migration outcome tag `{other}`"
                        )));
                    }
                };
                certs.insert("empty_witness".to_owned(), ew.to_json());
                findings.push(Finding {
                    id: format!("f_mig_{tag}"),
                    kind: FindingKind::Obstruction,
                    severity: Severity::Blocking,
                    code: FindingCode::Domain(code),
                    title: format!("migration {tag} refuted (verified={})", ew.verified),
                    detail: ew.to_json(),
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
                code: FindingCode::Domain(
                    archsig_ir::DomainFindingCode::ProtocolDirectSwitchRejected,
                ),
                title: "direct active-phase switch rejected by protocol execution check".to_owned(),
                detail: archsig_ir::finding_detail::protocol_direct_switch_detail(
                    true,
                    "direct active-phase switch rejected by protocol execution check",
                    pr.direct_switch_outcome.as_ref().map(|o| o.to_json()),
                ),
                locations: Vec::new(),
            });
        }
    }

    match crate::compose::tower_lim1::check_migrate_correspondence_tower(ctx, correspondences)? {
        crate::compose::tower_lim1::MigrateTowerOutcome::None => {}
        crate::compose::tower_lim1::MigrateTowerOutcome::Interrupted(sig, detail) => {
            return finalize_interrupted(ctx, "compose", canon, sig, detail, backends, inputs_doc);
        }
        crate::compose::tower_lim1::MigrateTowerOutcome::Undetermined(payload) => {
            if !backends.contains(&BackendKind::Diagnostics) {
                backends.push(BackendKind::Diagnostics);
            }
            return finalize_migrate_payload(
                ctx, req, canon, cache_key, backends, inputs_doc, *payload,
            );
        }
        crate::compose::tower_lim1::MigrateTowerOutcome::Report { report, finding } => {
            if !backends.contains(&BackendKind::Diagnostics) {
                backends.push(BackendKind::Diagnostics);
            }
            certs.insert("tower_lim1".to_owned(), report.to_json());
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
        correspondences,
        snapshots,
    )? {
        crate::compose::holonomy_lift::HolonomyCheckOutcome::None => {}
        crate::compose::holonomy_lift::HolonomyCheckOutcome::Interrupted(sig, detail) => {
            return finalize_interrupted(ctx, "compose", canon, sig, detail, backends, inputs_doc);
        }
        crate::compose::holonomy_lift::HolonomyCheckOutcome::ResourceLimitExceeded(
            limit_info,
            detail,
        ) => {
            if !backends.contains(&BackendKind::Diagnostics) {
                backends.push(BackendKind::Diagnostics);
            }
            return crate::compose::finalize_compose_undet_with_limit(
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
            return finalize_undetermined_outcome(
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
            );
        }
        crate::compose::holonomy_lift::HolonomyCheckOutcome::Report { report, finding } => {
            if !backends.contains(&BackendKind::Diagnostics) {
                backends.push(BackendKind::Diagnostics);
            }
            certs.insert("holonomy_h2".to_owned(), report.to_json());
            if let Some(f) = finding {
                verdict = Verdict::Refuted;
                findings.push(f);
            }
        }
    }

    let (mut cands, cand_paths) = if verdict == Verdict::Established {
        build_migration_candidates(
            mig,
            eff_max_steps.unwrap_or(0) as usize,
            mp_out.as_ref(),
            proto_res.as_ref(),
        )
    } else {
        (Vec::new(), Vec::new())
    };

    let requires_phase_path = (phases.len() >= 2 && has_directed_steps) || proto_res.is_some();
    let reeval = reevaluate_migration_outcome(&MigrateReevalArgs {
        mig,
        start_phase: sg_start.as_deref(),
        end_phase: sg_goal.as_deref(),
        eff_max_steps: eff_max_steps.unwrap_or(0) as usize,
        candidates: &cands,
        candidate_paths: &cand_paths,
        mp_out: mp_out.as_ref(),
        proto_res: proto_res.as_ref(),
        established: verdict == Verdict::Established,
        requires_phase_path,
    });
    if verdict == Verdict::Established && !reeval.verified {
        let detail = reeval
            .failure_detail
            .clone()
            .unwrap_or_else(|| "migration candidate failed independent reevaluation".to_owned());
        cands.clear();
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

    finalize_compute_outcome(
        ctx,
        cache_key,
        ComputeOutcomeArgs {
            command: "compose",
            canonical_args: canon,
            verdict,
            interrupt_kind: None,
            summary: format!("migration plan `{}`: {}", mig.qname, verdict.as_str()),
            findings,
            candidates: cands,
            missing_slots: Vec::new(),
            next_actions: Vec::new(),
            scope_kind: ProofScopeKind::BoundedModelCheck,
            backends_used: backends,
            applicability_satisfied: true,
            bounded: true,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: reeval.verified,
            caveat:
                "computed via named_bridges, state_graph, auto tree_groupoid, path, and transfer"
                    .to_owned(),
            applicability_checks: checks,
            certificates: certs,
            reevaluation_doc: reeval.doc,
            inputs_doc,
        },
    )
}

fn finalize_migrate_payload(
    ctx: &CompileCtx<'_>,
    req: &ComposeRequest,
    canon: &str,
    cache_key: Option<&CommandCacheKey>,
    backends: Vec<BackendKind>,
    inputs_doc: WireJson,
    payload: ComposeUndetPayload,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let ComposeRequest::Migrate { snapshots, .. } = req else {
        return Err(IrError::usage(
            "invalid_mode",
            "expected Migrate compose mode",
        ));
    };
    let next_actions =
        actions_for_undetermined(payload.code, payload.limit_info.as_ref(), &payload.detail);
    let mslots = slot_keys_to_missing_slots(
        ctx.ir,
        snapshots.first().map(String::as_str).unwrap_or(""),
        &payload.missing_slots,
    );
    let eff_cache_key = if payload.code == UndeterminedCode::ResourceLimitExceeded {
        None
    } else {
        cache_key
    };
    finalize_compose_undet_structured(
        ctx,
        ComposeUndetArgs {
            canon,
            cache_key: eff_cache_key,
            backends,
            scope_kind: ProofScopeKind::BoundedModelCheck,
            code: payload.code,
            detail: payload.detail,
            locations: Vec::new(),
            next_actions,
            inputs_doc,
        },
        payload.limit_info,
        mslots,
        payload.guarded_operations,
    )
}
