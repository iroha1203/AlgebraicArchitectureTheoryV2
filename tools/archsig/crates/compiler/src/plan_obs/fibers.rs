//! Stage B-4 `plan-obs --check-fibers`: 対象エンティティ型絞り込み・`when` 適用性分離・
//! target 別 0 主体 / 欠測 fail-closed 判定。

use crate::plan_obs::PlanObsRequest;
use crate::plan_obs::interp_lower::resolve_entity_type_name;
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, EvalErrorHandleArgs, UndeterminedOutcomeArgs,
    finalize_compute_outcome, finalize_undetermined_outcome, handle_eval_error,
    slot_keys_to_missing_slots,
};
use archsig_common::control::Checkpoint;
use archsig_eval::expr::{EvalCtx, eval_expr};
use archsig_eval::value_ops::EvalTrace;
use archsig_eval::{EvalError, EvalVal, SlotKey, format_ir_value, resolve_target_snapshot};
use archsig_ir::model::{IrExpose, IrSnapshot, IrValue, IrView};
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, EvidenceDoc, Finding, FindingCode, FindingKind, HumanGate, IrError,
    IrExposeClause, IrResult, NextAction, ProofScopeKind, ResponseEnvelope, Severity,
    SourceLocation, UndeterminedCode, Verdict, WireJson, resolve_named_decl,
};
use std::collections::{BTreeMap, BTreeSet};

enum ResolvedObserver<'a> {
    Expose(&'a IrExpose),
    View(&'a IrView),
}

impl<'a> ResolvedObserver<'a> {
    fn param_type(&self) -> Option<&archsig_lang::check::schema::ResolvedType> {
        match self {
            Self::Expose(ex) => ex.params.first().map(|(_, t)| t),
            Self::View(v) => v.params.first().map(|(_, t)| t),
        }
    }

    fn qname(&self) -> &str {
        match self {
            Self::Expose(ex) => &ex.qname,
            Self::View(v) => &v.qname,
        }
    }

    fn arity(&self) -> usize {
        match self {
            Self::Expose(ex) => ex.params.len(),
            Self::View(v) => v.params.len(),
        }
    }
}

pub(crate) fn run_plan_obs_check_fibers(
    ctx: &CompileCtx<'_>,
    snap_opt: Option<&str>,
    req: &PlanObsRequest,
    cache_key: &CommandCacheKey,
    canonical_args: &str,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    if let Some(goal) = req.goal {
        return crate::plan_obs::goal::run_plan_obs_check_fibers_with_goal(
            ctx,
            snap_opt,
            req,
            goal,
            cache_key,
            canonical_args,
        );
    }
    if req.targets.is_empty() {
        return Err(IrError::usage(
            "missing_target",
            "`plan-obs --check-fibers` requires at least one `--target <invariant>`",
        ));
    }
    let init_inputs_doc = WireJson::obj([
        (
            "snapshot",
            snap_opt.map_or(WireJson::Null, |s| WireJson::Str(s.to_owned())),
        ),
        (
            "targets",
            WireJson::Arr(req.targets.iter().cloned().map(WireJson::Str).collect()),
        ),
        (
            "exposes",
            WireJson::Arr(req.exposes.iter().cloned().map(WireJson::Str).collect()),
        ),
    ]);

    let snap_id = match resolve_target_snapshot(ctx.ir, snap_opt) {
        Ok(s) => s,
        Err(e) => {
            return handle_eval_error(
                ctx,
                EvalErrorHandleArgs {
                    command: "plan-obs",
                    canonical_args,
                    cache_key: Some(cache_key),
                    snap_id: snap_opt,
                    backends_used: vec![BackendKind::CheckFibers],
                    inputs_doc: init_inputs_doc,
                },
                e,
            );
        }
    };
    let snap = ctx.ir.object_model.snapshots.get(&snap_id).ok_or_else(|| {
        IrError::usage("unknown_snapshot", format!("snapshot `{snap_id}` missing"))
    })?;

    let resolved_observers = resolve_observers(ctx, &req.exposes)?;
    let observers_out: Vec<String> = resolved_observers
        .iter()
        .map(|o| o.qname().to_owned())
        .collect();
    let inputs_doc = WireJson::obj([
        ("snapshot", WireJson::Str(snap_id.clone())),
        (
            "targets",
            WireJson::Arr(req.targets.iter().cloned().map(WireJson::Str).collect()),
        ),
        (
            "exposes",
            WireJson::Arr(observers_out.iter().cloned().map(WireJson::Str).collect()),
        ),
    ]);

    for obs in &resolved_observers {
        if let ResolvedObserver::Expose(ex) = obs
            && ex.when_expr.is_some()
        {
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "plan-obs",
                    canonical_args,
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail: format!(
                        "guarded expose `{}` is not supported in `--check-fibers`",
                        ex.qname
                    ),
                    backends_used: vec![BackendKind::CheckFibers],
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    vacuously_true_empty_fiber: false,
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                    limit_info: None,
                },
            );
        }
    }

    let mut findings = Vec::new();
    let mut target_certs = Vec::new();
    let mut total_checked = 0usize;
    let mut missing_slot_keys: BTreeSet<SlotKey> = BTreeSet::new();
    let mut zero_checked_targets: Vec<String> = Vec::new();

    for target in &req.targets {
        let (_, inv) = resolve_named_decl(&ctx.ir.constraint_system.invariants, target, "target")?;
        if inv.entity_params.len() != 1 || !inv.scalar_params.is_empty() {
            return Err(IrError::usage(
                "invalid_target_arity",
                format!(
                    "`--check-fibers` target `{}` must have a single entity parameter",
                    inv.qname
                ),
            ));
        }
        let (param_name, param_ty) = &inv.entity_params[0];
        let Some(target_tq) = resolve_entity_type_name(param_ty) else {
            return Err(IrError::usage(
                "invalid_target_param",
                format!(
                    "`--check-fibers` target `{}` parameter must be an entity/arrow type",
                    inv.qname
                ),
            ));
        };
        for obs in &resolved_observers {
            let obs_tq = obs.param_type().and_then(resolve_entity_type_name);
            if !obs_tq.is_some_and(|oq| type_qname_matches(oq, target_tq)) {
                return Err(IrError::usage(
                    "observer_type_mismatch",
                    format!(
                        "`--check-fibers` observer `{}` parameter type does not match target `{}` ({target_tq})",
                        obs.qname(),
                        inv.qname
                    ),
                ));
            }
        }

        type ObsEntry = (String, bool, Vec<SourceLocation>);
        let mut obs_buckets: BTreeMap<Vec<IrValue>, Vec<ObsEntry>> = BTreeMap::new();
        let mut target_checked = 0usize;

        for (sid, subj) in &snap.subjects {
            if !type_qname_matches(&subj.type_qname, target_tq) {
                continue;
            }
            if let Err(sig) = ctx.control.checkpoint(Checkpoint::FiniteIteration) {
                return handle_eval_error(
                    ctx,
                    EvalErrorHandleArgs {
                        command: "plan-obs",
                        canonical_args,
                        cache_key: Some(cache_key),
                        snap_id: Some(&snap_id),
                        backends_used: vec![BackendKind::CheckFibers],
                        inputs_doc,
                    },
                    EvalError::interrupted(sig, "check-fibers cancelled"),
                );
            }
            let ev_ctx = EvalCtx {
                ir: ctx.ir,
                snapshot_id: &snap_id,
                overlay: None,
                post_overlay: None,
                control: Some(ctx.control),
                excluded_subjects: None,
            };
            let env = BTreeMap::from([(
                param_name.clone(),
                EvalVal::Known(IrValue::SubjectRef {
                    snapshot: snap_id.clone(),
                    subject: sid.clone(),
                }),
            )]);
            let mut inv_trace = EvalTrace::default();

            if let Some(w) = &inv.when_expr {
                let wval = match eval_expr(&ev_ctx, w, &env, &mut inv_trace, 0) {
                    Ok(v) => v,
                    Err(e) => {
                        return handle_eval_error(
                            ctx,
                            EvalErrorHandleArgs {
                                command: "plan-obs",
                                canonical_args,
                                cache_key: Some(cache_key),
                                snap_id: Some(&snap_id),
                                backends_used: vec![BackendKind::CheckFibers],
                                inputs_doc,
                            },
                            e,
                        );
                    }
                };
                match wval {
                    EvalVal::Known(IrValue::Bool(false)) => continue,
                    EvalVal::Known(IrValue::Bool(true)) => {}
                    EvalVal::Unknown { missing_slots } => {
                        missing_slot_keys.extend(missing_slots);
                        continue;
                    }
                    _ => {
                        return Err(IrError::invalid(
                            "invalid_when",
                            format!(
                                "invariant `{}` `when` guard must evaluate to Bool",
                                inv.qname
                            ),
                        ));
                    }
                }
            }

            let bval = match eval_expr(&ev_ctx, &inv.body, &env, &mut inv_trace, 0) {
                Ok(v) => v,
                Err(e) => {
                    return handle_eval_error(
                        ctx,
                        EvalErrorHandleArgs {
                            command: "plan-obs",
                            canonical_args,
                            cache_key: Some(cache_key),
                            snap_id: Some(&snap_id),
                            backends_used: vec![BackendKind::CheckFibers],
                            inputs_doc,
                        },
                        e,
                    );
                }
            };
            let holds = match bval {
                EvalVal::Known(IrValue::Bool(b)) => b,
                EvalVal::Unknown { missing_slots } => {
                    missing_slot_keys.extend(missing_slots);
                    continue;
                }
                _ => {
                    return Err(IrError::invalid(
                        "invalid_invariant",
                        format!("invariant `{}` body must evaluate to Bool", inv.qname),
                    ));
                }
            };
            target_checked += 1;

            let (key, obs_locs, all_known) = match eval_observers_for_subject(
                ctx,
                &snap_id,
                snap,
                sid,
                &resolved_observers,
                &mut missing_slot_keys,
            ) {
                Ok(r) => r,
                Err(e) => {
                    return handle_eval_error(
                        ctx,
                        EvalErrorHandleArgs {
                            command: "plan-obs",
                            canonical_args,
                            cache_key: Some(cache_key),
                            snap_id: Some(&snap_id),
                            backends_used: vec![BackendKind::CheckFibers],
                            inputs_doc,
                        },
                        e,
                    );
                }
            };
            if all_known {
                obs_buckets
                    .entry(key)
                    .or_default()
                    .push((sid.clone(), holds, obs_locs));
            }
        }

        let mut target_cx = Vec::new();
        let obs_join = observers_out.join(",");
        for (k, items) in obs_buckets {
            let t_item = items.iter().find(|(_, h, _)| *h);
            let f_item = items.iter().find(|(_, h, _)| !*h);
            if let (Some((ts, _, tlocs)), Some((fs, _, flocs))) = (t_item, f_item) {
                let mut locs = tlocs.clone();
                locs.extend(flocs.clone());
                target_cx.push((ts.clone(), fs.clone(), k, locs));
            }
        }
        let target_sufficient = target_cx.is_empty() && target_checked > 0;
        if target_cx.is_empty() && target_checked == 0 {
            zero_checked_targets.push(inv.qname.clone());
        }
        for (i, (ts, fs, vals, locs)) in target_cx.into_iter().enumerate() {
            let obs_map = BTreeMap::from([(
                obs_join.clone(),
                WireJson::Arr(
                    vals.iter()
                        .map(|v| WireJson::Str(format_ir_value(v)))
                        .collect(),
                ),
            )]);
            findings.push(Finding {
                id: format!("plan-obs.check-fibers.{}.{i}", inv.qname),
                kind: FindingKind::VisibilityGap,
                severity: Severity::Blocking,
                code: FindingCode::Domain(
                    archsig_ir::DomainFindingCode::FiberSeparationCounterexample,
                ),
                title: format!(
                    "subjects `{ts}` (pass) and `{fs}` (fail) on `{}` agree on exposed observers",
                    inv.qname
                ),
                detail: WireJson::obj([
                    ("target", WireJson::Str(inv.qname.clone())),
                    ("true_subject", WireJson::Str(ts)),
                    ("false_subject", WireJson::Str(fs)),
                    ("expose_values", WireJson::Obj(obs_map.into())),
                ]),
                locations: locs,
            });
        }
        let mut exposed_type_fields: BTreeSet<(String, String)> = BTreeSet::new();
        for obs in &resolved_observers {
            match obs {
                ResolvedObserver::Expose(ex) => {
                    exposed_type_fields.extend(ex.reads_fields.iter().cloned());
                    for opt in &ex.optional_reads {
                        exposed_type_fields.extend(opt.fields.iter().cloned());
                    }
                }
                ResolvedObserver::View(v) => {
                    exposed_type_fields.extend(v.support_fields.iter().cloned());
                }
            }
        }
        let unexposed_fields: Vec<String> = inv
            .support_fields
            .iter()
            .filter(|tf| !exposed_type_fields.contains(*tf))
            .map(|(tq, f)| format!("{tq}.{f}"))
            .collect();
        let mut target_warnings = Vec::new();
        if target_checked > 0 && target_checked < 2 {
            let msg = format!(
                "finite-snapshot check on `{}` evaluated only {target_checked} subject(s) (< 2); pairwise fiber separation is not exercised",
                inv.qname
            );
            target_warnings.push(msg.clone());
            findings.push(Finding {
                id: format!("plan-obs.check-fibers.warn.sample.{}", inv.qname),
                kind: FindingKind::VisibilityGap,
                severity: Severity::Warning,
                code: FindingCode::Domain(archsig_ir::DomainFindingCode::FiberCheckScopeWarning),
                title: msg.clone(),
                detail: WireJson::obj([
                    (
                        "warning_kind",
                        WireJson::Str("insufficient_sample_subjects".to_owned()),
                    ),
                    ("target", WireJson::Str(inv.qname.clone())),
                    ("checked_subjects", WireJson::Nat(target_checked as u64)),
                    ("message", WireJson::Str(msg)),
                ]),
                locations: Vec::new(),
            });
        }
        if !unexposed_fields.is_empty() {
            let msg = format!(
                "target `{}` reads field(s) outside exposed interface: {}",
                inv.qname,
                unexposed_fields.join(", ")
            );
            target_warnings.push(msg.clone());
            findings.push(Finding {
                id: format!("plan-obs.check-fibers.warn.unexposed.{}", inv.qname),
                kind: FindingKind::VisibilityGap,
                severity: Severity::Warning,
                code: FindingCode::Domain(archsig_ir::DomainFindingCode::FiberCheckScopeWarning),
                title: msg.clone(),
                detail: WireJson::obj([
                    (
                        "warning_kind",
                        WireJson::Str("target_reads_unexposed_fields".to_owned()),
                    ),
                    ("target", WireJson::Str(inv.qname.clone())),
                    (
                        "unexposed_fields",
                        WireJson::Arr(
                            unexposed_fields
                                .iter()
                                .cloned()
                                .map(WireJson::Str)
                                .collect(),
                        ),
                    ),
                    ("message", WireJson::Str(msg)),
                ]),
                locations: Vec::new(),
            });
        }
        total_checked += target_checked;
        target_certs.push(WireJson::obj([
            ("target", WireJson::Str(inv.qname.clone())),
            ("checked_subjects", WireJson::Nat(target_checked as u64)),
            ("sufficient", WireJson::Bool(target_sufficient)),
            ("bounded_sample_check", WireJson::Bool(true)),
            (
                "warnings",
                WireJson::Arr(target_warnings.into_iter().map(WireJson::Str).collect()),
            ),
        ]));
    }

    let counterexample_count = findings
        .iter()
        .filter(|f| f.severity == Severity::Blocking)
        .count();
    let warning_count = findings
        .iter()
        .filter(|f| f.severity == Severity::Warning)
        .count();

    if counterexample_count == 0 {
        if !missing_slot_keys.is_empty() {
            let missing = slot_keys_to_missing_slots(ctx.ir, &snap_id, &missing_slot_keys);
            let actions: Vec<NextAction> = missing
                .iter()
                .map(|m| NextAction::RecordObservation {
                    snapshot: m.snapshot.clone(),
                    subject: m.subject.clone(),
                    field: m.field.clone(),
                    suggested_locations: m.suggested_locations.clone(),
                    reason: format!(
                        "observe missing slot `{}.{}` required for `--check-fibers`",
                        m.subject, m.field
                    ),
                })
                .collect();
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "plan-obs",
                    canonical_args,
                    code: UndeterminedCode::UnobservedDependency,
                    detail:
                        "target invariant or exposed observers depend on unobserved snapshot slots"
                            .to_owned(),
                    backends_used: vec![BackendKind::CheckFibers],
                    scope_kind: ProofScopeKind::BoundedModelCheck,
                    vacuously_true_empty_fiber: false,
                    missing_slots: missing,
                    next_actions: actions,
                    inputs_doc,
                    limit_info: None,
                },
            );
        }
        if !zero_checked_targets.is_empty() {
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "plan-obs",
                    canonical_args,
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail: format!(
                        "no applicable subjects were evaluated for `--check-fibers` target(s): {}",
                        zero_checked_targets.join(", ")
                    ),
                    backends_used: vec![BackendKind::CheckFibers],
                    scope_kind: ProofScopeKind::BoundedModelCheck,
                    vacuously_true_empty_fiber: false,
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                    limit_info: None,
                },
            );
        }
    }

    let verdict = if counterexample_count == 0 {
        Verdict::Established
    } else {
        Verdict::Refuted
    };
    let next_actions = if verdict == Verdict::Refuted {
        vec![NextAction::AskHuman {
            gate: HumanGate::AdoptRequiredLaw,
            options: vec![
                "expose_missing_field".to_owned(),
                "strengthen_expose".to_owned(),
            ],
            reason: "exposed interface does not separate satisfying vs violating subjects"
                .to_owned(),
        }]
    } else {
        Vec::new()
    };
    let summary = if verdict == Verdict::Established {
        if warning_count > 0 {
            format!(
                "plan-obs --check-fibers ({}): no counterexample in finite snapshot sample across {} target(s), {total_checked} subject check(s) ({warning_count} warning(s))",
                req.targets.join(", "),
                req.targets.len()
            )
        } else {
            format!(
                "plan-obs --check-fibers ({}): no counterexample in finite snapshot sample across {} target(s), {total_checked} subject check(s)",
                req.targets.join(", "),
                req.targets.len()
            )
        }
    } else {
        format!(
            "plan-obs --check-fibers ({}): {counterexample_count} visibility gap counterexample(s)",
            req.targets.join(", "),
        )
    };

    let mut certificates = BTreeMap::new();
    certificates.insert(
        "check_fibers".to_owned(),
        WireJson::obj([
            ("snapshot", WireJson::Str(snap_id)),
            ("targets", WireJson::Arr(target_certs)),
            (
                "observers",
                WireJson::Arr(observers_out.into_iter().map(WireJson::Str).collect()),
            ),
            (
                "sufficient",
                WireJson::Bool(verdict == Verdict::Established),
            ),
            ("bounded_sample_check", WireJson::Bool(true)),
            ("warning_count", WireJson::Nat(warning_count as u64)),
        ]),
    );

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
            scope_kind: ProofScopeKind::BoundedModelCheck,
            backends_used: vec![BackendKind::CheckFibers],
            applicability_satisfied: true,
            bounded: true,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: true,
            caveat: "bounded finite-snapshot sample fiber separation check; absence of counterexample does not prove universal algebraic separation".to_owned(),
            applicability_checks: Vec::new(),
            certificates,
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
            inputs_doc,
        },
    )
}

fn resolve_observers<'a>(
    ctx: &'a CompileCtx<'_>,
    names: &[String],
) -> IrResult<Vec<ResolvedObserver<'a>>> {
    let mut out = Vec::with_capacity(names.len());
    for name in names {
        let obs = match resolve_named_decl(&ctx.ir.visibility_cover.exposes, name, "expose") {
            Ok((_, ex)) => ResolvedObserver::Expose(ex),
            Err(e) if e.code == "ambiguous_expose" => return Err(e),
            Err(_) => {
                let (_, v) = resolve_named_decl(&ctx.ir.visibility_cover.views, name, "view")?;
                ResolvedObserver::View(v)
            }
        };
        if obs.arity() != 1 {
            return Err(IrError::usage(
                "invalid_observer_arity",
                format!(
                    "`--check-fibers` observer `{}` must take 1 entity parameter",
                    obs.qname()
                ),
            ));
        }
        out.push(obs);
    }
    Ok(out)
}

fn eval_observers_for_subject(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    _snap: &IrSnapshot,
    sid: &str,
    observers: &[ResolvedObserver<'_>],
    missing_slot_keys: &mut BTreeSet<SlotKey>,
) -> Result<(Vec<IrValue>, Vec<SourceLocation>, bool), EvalError> {
    let mut key = Vec::new();
    let mut trace = EvalTrace::default();
    let mut all_known = true;
    for obs in observers {
        match obs {
            ResolvedObserver::Expose(ex) => {
                let Some((pname, _)) = ex.params.first() else {
                    continue;
                };
                let ev_ctx = EvalCtx {
                    ir: ctx.ir,
                    snapshot_id: snap_id,
                    overlay: None,
                    post_overlay: None,
                    control: Some(ctx.control),
                    excluded_subjects: None,
                };
                let env = BTreeMap::from([(
                    pname.clone(),
                    EvalVal::Known(IrValue::SubjectRef {
                        snapshot: snap_id.to_owned(),
                        subject: sid.to_owned(),
                    }),
                )]);
                for cl in &ex.clauses {
                    if let IrExposeClause::Reads(exprs) = cl {
                        for e in exprs {
                            match eval_expr(&ev_ctx, e, &env, &mut trace, 0)? {
                                EvalVal::Unknown { missing_slots } => {
                                    missing_slot_keys.extend(missing_slots);
                                    all_known = false;
                                }
                                other => {
                                    if let Some(iv) = other.into_ir_value() {
                                        key.push(iv);
                                    } else {
                                        all_known = false;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            ResolvedObserver::View(v) => {
                let Some((pname, _)) = v.params.first() else {
                    continue;
                };
                let ev_ctx = EvalCtx {
                    ir: ctx.ir,
                    snapshot_id: snap_id,
                    overlay: None,
                    post_overlay: None,
                    control: Some(ctx.control),
                    excluded_subjects: None,
                };
                let env = BTreeMap::from([(
                    pname.clone(),
                    EvalVal::Known(IrValue::SubjectRef {
                        snapshot: snap_id.to_owned(),
                        subject: sid.to_owned(),
                    }),
                )]);
                match eval_expr(&ev_ctx, &v.body, &env, &mut trace, 0)? {
                    EvalVal::Unknown { missing_slots } => {
                        missing_slot_keys.extend(missing_slots);
                        all_known = false;
                    }
                    other => {
                        if let Some(iv) = other.into_ir_value() {
                            key.push(iv);
                        } else {
                            all_known = false;
                        }
                    }
                }
            }
        }
    }
    Ok((key, trace.to_locations(), all_known))
}

fn type_qname_matches(actual: &str, expected: &str) -> bool {
    actual == expected
        || actual.ends_with(&format!(".{expected}"))
        || expected.ends_with(&format!(".{actual}"))
}
