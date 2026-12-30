//! `plan-obs --test-cases --from-tla <tla-ingest-handle>`（Group B8）。

use super::{DerivedTestCase, build_test_cases_inputs_doc};
use crate::plan_obs::PlanObsRequest;
use crate::plan_obs::goal::type_qname_matches;
use crate::plan_obs::interp_lower::resolve_entity_type_name;
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, EvalErrorHandleArgs, UndeterminedOutcomeArgs,
    finalize_compute_outcome, finalize_interrupted, finalize_undetermined_outcome,
    handle_eval_error, slot_keys_to_missing_slots,
};
use archsig_eval::expr::{EvalCtx, eval_expr};
use archsig_eval::value_ops::{EvalTrace, format_ir_value};
use archsig_eval::verify_eval::{InvariantStatus, VerifyEvalOptions, evaluate_invariants};
use archsig_eval::{EvalVal, SlotKey};
use archsig_ir::model::{FieldState, IrOperation, IrSnapshot, IrValue};
use archsig_ir::overlay::SnapshotOverlay;
use archsig_ir::store::{CommandCacheKey, HandleRef, load_evidence, load_handle_checked};
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, IrError, IrResult, NextAction, ProofScopeKind,
    ResponseEnvelope, UndeterminedCode, Verdict, WireJson, WireJsonExt,
};
use std::collections::{BTreeMap, BTreeSet};

struct TlaRunCtx<'a> {
    ctx: &'a CompileCtx<'a>,
    cache_key: &'a CommandCacheKey,
    canonical_args: &'a str,
    handle: &'a str,
    inputs_doc: WireJson,
}

impl<'a> TlaRunCtx<'a> {
    fn undet_applicability(self, detail: String) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
        finalize_undetermined_outcome(
            self.ctx,
            Some(self.cache_key),
            UndeterminedOutcomeArgs {
                command: "plan-obs",
                canonical_args: self.canonical_args,
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail,
                backends_used: vec![BackendKind::BasicEval, BackendKind::TlaBridge],
                scope_kind: ProofScopeKind::BoundedModelCheck,
                vacuously_true_empty_fiber: false,
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc: self.inputs_doc,
                limit_info: None,
            },
        )
    }

    fn eval_err(
        self,
        snap_id: &str,
        err: archsig_eval::EvalError,
    ) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
        handle_eval_error(
            self.ctx,
            EvalErrorHandleArgs {
                command: "plan-obs",
                canonical_args: self.canonical_args,
                cache_key: Some(self.cache_key),
                snap_id: Some(snap_id),
                backends_used: vec![BackendKind::BasicEval, BackendKind::TlaBridge],
                inputs_doc: self.inputs_doc,
            },
            err,
        )
    }
}

struct ParsedTlaCert<'a> {
    cert_obj: &'a archsig_ir::WireJsonObject,
    tlc_verdict: &'a str,
    violated_law: Option<String>,
    violated_inv: Option<String>,
    violated_view: Option<String>,
    violated_prop: Option<String>,
    lasso_loop_start: Option<u64>,
    lasso_back_op: Option<String>,
    lasso_back_action: Option<String>,
    ce_snap_id: Option<String>,
    ce_subject: Option<String>,
    ce_subjects: Vec<String>,
    tla_module: &'a str,
}

impl<'a> ParsedTlaCert<'a> {
    fn from_cert_obj(cert_obj: &'a archsig_ir::WireJsonObject) -> Self {
        let str_opt = |k: &str| {
            cert_obj
                .get(k)
                .and_then(|v| v.as_str(k).ok())
                .map(str::to_owned)
        };
        let tlc_verdict = cert_obj
            .get("tlc_verdict")
            .and_then(|v| v.as_str("tlc_verdict").ok())
            .unwrap_or("unknown");
        let lasso_loop_start = cert_obj.get("lasso_loop_start").and_then(|v| match v {
            WireJson::Nat(n) => Some(*n),
            _ => None,
        });
        let ce_subject = str_opt("counterexample_subject");
        let mut ce_subjects: Vec<String> = Vec::new();
        if let Some(WireJson::Arr(arr)) = cert_obj.get("counterexample_subjects") {
            for item in arr {
                if let Ok(s) = item.as_str("counterexample_subjects[]") {
                    ce_subjects.push(s.to_owned());
                }
            }
        }
        if ce_subjects.is_empty()
            && let Some(ref s) = ce_subject
        {
            ce_subjects.push(s.clone());
        }
        let tla_module = cert_obj
            .get("module")
            .and_then(|v| v.as_str("module").ok())
            .unwrap_or("TLA");
        Self {
            cert_obj,
            tlc_verdict,
            violated_law: str_opt("violated_law"),
            violated_inv: str_opt("violated_invariant"),
            violated_view: str_opt("violated_view"),
            violated_prop: str_opt("violated_property"),
            lasso_loop_start,
            lasso_back_op: str_opt("archsig_lasso_back_operation"),
            lasso_back_action: str_opt("lasso_back_action"),
            ce_snap_id: str_opt("snapshot_id"),
            ce_subject,
            ce_subjects,
            tla_module,
        }
    }
}

struct TlaTraceInfo {
    given: BTreeMap<String, String>,
    when_steps: Vec<String>,
    observed_slots_set: BTreeSet<String>,
}

enum TlaVerifyResult {
    Verified {
        violated: Vec<String>,
    },
    Unverified {
        reason: Option<String>,
        missing: BTreeSet<SlotKey>,
    },
    Early(Box<IrResult<(ResponseEnvelope, EvidenceDoc)>>),
}

pub(super) fn run_test_cases_from_tla(
    ctx: &CompileCtx<'_>,
    req: &PlanObsRequest,
    raw_tla: &str,
    cache_key: &CommandCacheKey,
    canonical_args: &str,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let Some(sd) = ctx.state_dir else {
        return Err(IrError::usage(
            "missing_state_dir",
            "`plan-obs --test-cases --from-tla` requires a persistent state directory",
        ));
    };
    let href = HandleRef::parse(raw_tla)?;
    let loaded = load_handle_checked(sd, &href, &ctx.ir.ir_digest)?;
    let cmd = loaded.stored.envelope.command.as_str();
    if cmd != "tla ingest" && cmd != "tla-ingest" && cmd != "tla" {
        return Err(IrError::usage(
            "invalid_handle",
            format!(
                "`--from-tla {}` expects a `tla ingest` handle, got command `{cmd}`",
                href.handle
            ),
        ));
    }
    let ev = load_evidence(sd, &href.handle)?;
    let Some(tla_cert) = ev.certificates.get("tla_ingest") else {
        return Err(IrError::usage(
            "invalid_handle",
            format!(
                "`--from-tla {}` is missing `tla_ingest` certificate",
                href.handle
            ),
        ));
    };
    let cert_obj = tla_cert.as_obj("certificates.tla_ingest")?;
    let cert = ParsedTlaCert::from_cert_obj(cert_obj);
    let inputs_doc = build_test_cases_inputs_doc(req, cert.ce_snap_id.as_deref());
    let run = TlaRunCtx {
        ctx,
        cache_key,
        canonical_args,
        handle: &href.handle,
        inputs_doc,
    };

    if cert.tlc_verdict != "counterexample_found"
        && cert.tlc_verdict != "deadlock_found"
        && cert.tlc_verdict != "liveness_violated"
    {
        let detail = if cert.tlc_verdict == "bound_exceeded" {
            format!(
                "TLC handle `{}` stopped with `bound_exceeded` (TypeOK limit overflow, not a Law refutation); widen `--bound` and rerun TLC before deriving regression tests",
                href.handle
            )
        } else {
            format!(
                "TLC handle `{}` has verdict `{}`; no counterexample trace available to convert into regression test case",
                href.handle, cert.tlc_verdict
            )
        };
        return run.undet_applicability(detail);
    }

    let trace = extract_tla_trace_info(ctx, cert.cert_obj, cert.ce_snap_id.as_deref());

    // Independent Evaluator verification on ingested counterexample snapshot (strict fail-closed)
    let Some(sid_snap) = cert.ce_snap_id.as_deref() else {
        let handle = run.handle.to_owned();
        return run.undet_applicability(format!(
            "TLC handle `{handle}` does not specify an ingested counterexample snapshot_id for independent Evaluator verification"
        ));
    };
    let Some(ce_snap) = ctx.ir.object_model.snapshots.get(sid_snap) else {
        let handle = run.handle.to_owned();
        return run.undet_applicability(format!(
            "ingested TLC counterexample snapshot `{sid_snap}` from `{handle}` is not present in current IR; cannot independently verify"
        ));
    };
    let Some(ce_sid) = cert.ce_subjects.first().map(String::as_str) else {
        let handle = run.handle.to_owned();
        return run.undet_applicability(format!(
            "TLC handle `{handle}` does not specify `counterexample_subject` for independent Evaluator verification"
        ));
    };
    for sid in &cert.ce_subjects {
        if !ce_snap.subjects.contains_key(sid) {
            let handle = run.handle.to_owned();
            return run.undet_applicability(format!(
                "counterexample subject `{sid}` from `{handle}` is not present in snapshot `{sid_snap}`"
            ));
        }
    }

    let verify_res = if cert.tlc_verdict == "counterexample_found" {
        verify_tla_counterexample(&run, &cert, sid_snap, ce_snap, ce_sid)
    } else if cert.tlc_verdict == "liveness_violated" {
        verify_tla_liveness_violation(&run, &cert, sid_snap, ce_snap)
    } else {
        verify_tla_deadlock(&run, &cert, sid_snap, ce_snap)
    };

    let eval_violated = match verify_res {
        TlaVerifyResult::Early(res) => return *res,
        TlaVerifyResult::Unverified { reason, missing } => {
            let missing_slots = slot_keys_to_missing_slots(ctx.ir, sid_snap, &missing);
            let code = if !missing_slots.is_empty() {
                UndeterminedCode::UnobservedDependency
            } else {
                UndeterminedCode::ApplicabilityConditionNotMet
            };
            let next_actions: Vec<NextAction> = missing_slots
                .iter()
                .map(|m| NextAction::RecordObservation {
                    snapshot: m.snapshot.clone(),
                    subject: m.subject.clone(),
                    field: m.field.clone(),
                    suggested_locations: m.suggested_locations.clone(),
                    reason: format!(
                        "observe missing slot `{}.{}` to independently verify TLC counterexample",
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
                    code,
                    detail: reason.unwrap_or_else(|| {
                        format!(
                            "independent Evaluator could not verify TLC handle `{}` on `{sid_snap}`",
                            href.handle
                        )
                    }),
                    backends_used: vec![BackendKind::BasicEval, BackendKind::TlaBridge],
                    scope_kind: ProofScopeKind::BoundedModelCheck,
                    vacuously_true_empty_fiber: false,
                    missing_slots,
                    next_actions,
                    inputs_doc: run.inputs_doc,
                    limit_info: None,
                },
            );
        }
        TlaVerifyResult::Verified { violated } => violated,
    };

    finalize_tla_verified_outcome(run, &cert, trace, &loaded.stored.envelope, eval_violated)
}

fn extract_tla_trace_info(
    ctx: &CompileCtx<'_>,
    cert_obj: &archsig_ir::WireJsonObject,
    ce_snap_id: Option<&str>,
) -> TlaTraceInfo {
    let mut given: BTreeMap<String, String> = BTreeMap::new();
    let mut when_steps: Vec<String> = Vec::new();
    let mut observed_slots_set: BTreeSet<String> = BTreeSet::new();

    if let Some(WireJson::Arr(steps)) = cert_obj.get("trace_steps") {
        for (idx, st_val) in steps.iter().enumerate() {
            if let WireJson::Obj(so) = st_val {
                let step_num = match so.get("step") {
                    Some(WireJson::Nat(n)) => *n,
                    _ => (idx + 1) as u64,
                };
                let action = so
                    .get("action")
                    .and_then(|v| v.as_str("action").ok())
                    .unwrap_or("Step");
                let mut state_pairs = Vec::new();
                if let Some(WireJson::Obj(smap)) = so.get("state") {
                    for (k, v) in smap {
                        let vs = match v {
                            WireJson::Str(s) => s.clone(),
                            other => other.to_canonical_json_line(),
                        };
                        observed_slots_set.insert(k.clone());
                        if idx == 0 {
                            given.insert(k.clone(), vs.clone());
                        }
                        state_pairs.push(format!("{k}={vs}"));
                    }
                }
                if idx > 0 {
                    when_steps.push(format!(
                        "Step {step_num} ({action}): {}",
                        state_pairs.join(", ")
                    ));
                }
            }
        }
    }
    // Fallback: if trace_steps absent, read counterexample snapshot fields from IR
    if given.is_empty()
        && let Some(sid_snap) = ce_snap_id
        && let Some(snap) = ctx.ir.object_model.snapshots.get(sid_snap)
    {
        for (sid, subj) in &snap.subjects {
            for (fname, fstate) in &subj.fields {
                if let FieldState::Known { value, .. } = fstate {
                    let slot = format!("{sid}.{fname}");
                    given.insert(slot.clone(), format_ir_value(value));
                    observed_slots_set.insert(slot);
                }
            }
        }
    }

    TlaTraceInfo {
        given,
        when_steps,
        observed_slots_set,
    }
}

fn verify_tla_counterexample(
    run: &TlaRunCtx<'_>,
    cert: &ParsedTlaCert<'_>,
    sid_snap: &str,
    ce_snap: &IrSnapshot,
    ce_sid: &str,
) -> TlaVerifyResult {
    let ctx = run.ctx;
    let ce_subj = &ce_snap.subjects[ce_sid];
    let make_early_undet = |detail: String| {
        TlaVerifyResult::Early(Box::new(
            TlaRunCtx {
                inputs_doc: run.inputs_doc.clone(),
                ..*run
            }
            .undet_applicability(detail),
        ))
    };
    let Some(vl) = cert.violated_law.as_deref() else {
        return make_early_undet(format!(
            "TLC handle `{}` does not map violated invariant to a known `violated_law` declaration",
            run.handle
        ));
    };
    let Some(inv_decl) = ctx.ir.constraint_system.invariants.get(vl) else {
        return make_early_undet(format!(
            "violated Law `{vl}` from `{}` is not declared in current IR",
            run.handle
        ));
    };
    let mut bindings = BTreeMap::new();
    let mut excluded_opt: Option<BTreeSet<String>> = None;
    if inv_decl.entity_params.len() == 1
        && inv_decl.scalar_params.is_empty()
        && cert.ce_subjects.len() == 1
        && resolve_entity_type_name(&inv_decl.entity_params[0].1)
            .is_some_and(|tq| type_qname_matches(&ce_subj.type_qname, tq))
    {
        bindings.insert(
            inv_decl.entity_params[0].0.clone(),
            (sid_snap.to_owned(), ce_sid.to_owned()),
        );
    } else if !inv_decl.entity_params.is_empty() && inv_decl.scalar_params.is_empty() {
        let ce_set: BTreeSet<&str> = cert.ce_subjects.iter().map(String::as_str).collect();
        let excluded: BTreeSet<String> = ce_snap
            .subjects
            .keys()
            .filter(|k| !ce_set.contains(k.as_str()))
            .cloned()
            .collect();
        let all_params_covered = inv_decl.entity_params.iter().all(|(_, ty)| {
            resolve_entity_type_name(ty).is_some_and(|tq| {
                cert.ce_subjects
                    .iter()
                    .any(|sid| type_qname_matches(&ce_snap.subjects[sid].type_qname, tq))
            })
        });
        if !all_params_covered {
            return make_early_undet(format!(
                "violated Law `{vl}` parameter signature cannot be bound to counterexample subject(s) `[{}]`",
                cert.ce_subjects.join(", ")
            ));
        }
        if !excluded.is_empty() {
            excluded_opt = Some(excluded);
        }
    } else {
        return make_early_undet(format!(
            "violated Law `{vl}` parameter signature cannot be bound uniquely to counterexample subject `{ce_sid}` (`{}`)",
            ce_subj.type_qname
        ));
    }
    match evaluate_invariants(
        ctx.ir,
        &VerifyEvalOptions {
            snapshot: Some(sid_snap.to_owned()),
            targets: vec![vl.to_owned()],
            bindings,
            overlay: None,
            excluded_subjects: excluded_opt,
        },
        Some(ctx.control),
    ) {
        Ok(eval_out) => {
            let mut eval_violated = Vec::new();
            let mut eval_missing = BTreeSet::new();
            let mut unverified_reason = None;
            let mut any_undet = false;
            for rec in &eval_out {
                match &rec.status {
                    InvariantStatus::Refuted { .. } => eval_violated.push(rec.qname.clone()),
                    InvariantStatus::Undetermined {
                        missing_slots: ms,
                        detail,
                        ..
                    } => {
                        eval_missing.extend(ms.iter().cloned());
                        any_undet = true;
                        if unverified_reason.is_none() {
                            unverified_reason = Some(format!(
                                "independent Evaluator returned undetermined for `{}` on `{ce_sid}`: {detail}",
                                rec.qname
                            ));
                        }
                    }
                    InvariantStatus::Established { .. } => {}
                }
            }
            if !eval_violated.is_empty() && !any_undet {
                TlaVerifyResult::Verified {
                    violated: eval_violated,
                }
            } else {
                let reason = unverified_reason.or_else(|| {
                    Some(format!(
                        "independent Evaluator did not reproduce `{vl}` violation on counterexample subject(s) `[{}]` in `{sid_snap}`",
                        cert.ce_subjects.join(", ")
                    ))
                });
                TlaVerifyResult::Unverified {
                    reason,
                    missing: eval_missing,
                }
            }
        }
        Err(e) => TlaVerifyResult::Early(Box::new(
            TlaRunCtx {
                inputs_doc: run.inputs_doc.clone(),
                ..*run
            }
            .eval_err(sid_snap, e),
        )),
    }
}

fn verify_tla_liveness_violation(
    run: &TlaRunCtx<'_>,
    cert: &ParsedTlaCert<'_>,
    sid_snap: &str,
    ce_snap: &IrSnapshot,
) -> TlaVerifyResult {
    let ctx = run.ctx;
    let make_early_undet = |detail: String| {
        TlaVerifyResult::Early(Box::new(
            TlaRunCtx {
                inputs_doc: run.inputs_doc.clone(),
                ..*run
            }
            .undet_applicability(detail),
        ))
    };
    let Some(vv) = cert.violated_view.as_deref() else {
        return make_early_undet(format!(
            "TLC liveness handle `{}` does not map violated property to a known `violated_view` declaration",
            run.handle
        ));
    };
    let Some(view_decl) = ctx.ir.visibility_cover.views.get(vv) else {
        return make_early_undet(format!(
            "violated liveness view `{vv}` from `{}` is not declared in current IR",
            run.handle
        ));
    };
    let mut param_domains: Vec<Vec<String>> = Vec::with_capacity(view_decl.params.len());
    for (_, pty) in &view_decl.params {
        let Some(tq) = resolve_entity_type_name(pty) else {
            return TlaVerifyResult::Unverified {
                reason: Some(format!(
                    "liveness view `{vv}` parameter signature cannot be bound to counterexample subject(s) `[{}]`",
                    cert.ce_subjects.join(", ")
                )),
                missing: BTreeSet::new(),
            };
        };
        let matches: Vec<String> = cert
            .ce_subjects
            .iter()
            .filter(|sid| type_qname_matches(&ce_snap.subjects[*sid].type_qname, tq))
            .cloned()
            .collect();
        if matches.is_empty() {
            return TlaVerifyResult::Unverified {
                reason: Some(format!(
                    "liveness view `{vv}` parameter signature cannot be bound to counterexample subject(s) `[{}]`",
                    cert.ce_subjects.join(", ")
                )),
                missing: BTreeSet::new(),
            };
        }
        param_domains.push(matches);
    }
    let mut tuples: Vec<Vec<String>> = vec![Vec::new()];
    for dom in &param_domains {
        let mut next = Vec::new();
        for prefix in &tuples {
            for sid in dom {
                let mut row = prefix.clone();
                row.push(sid.clone());
                next.push(row);
            }
        }
        tuples = next;
    }
    let empty_ov = SnapshotOverlay::for_snapshot(sid_snap);
    let ev_ctx = EvalCtx {
        ir: ctx.ir,
        snapshot_id: sid_snap,
        overlay: Some(&empty_ov),
        post_overlay: None,
        control: Some(ctx.control),
        excluded_subjects: None,
    };
    let mut any_false = false;
    let mut any_undet = false;
    let mut eval_missing = BTreeSet::new();
    let mut unverified_reason = None;
    for tup in &tuples {
        let mut env = BTreeMap::new();
        for ((pname, _), sid) in view_decl.params.iter().zip(tup.iter()) {
            env.insert(
                pname.clone(),
                EvalVal::Known(IrValue::SubjectRef {
                    snapshot: sid_snap.to_owned(),
                    subject: sid.clone(),
                }),
            );
        }
        let mut trace = EvalTrace::default();
        match eval_expr(&ev_ctx, &view_decl.body, &env, &mut trace, 0) {
            Ok(EvalVal::Known(IrValue::Bool(false))) => {
                any_false = true;
            }
            Ok(EvalVal::Known(IrValue::Bool(true))) => {}
            Ok(EvalVal::Unknown { missing_slots }) => {
                any_undet = true;
                eval_missing.extend(missing_slots);
                if unverified_reason.is_none() {
                    unverified_reason = Some(format!(
                        "liveness view `{vv}` depends on unobserved slot(s) on `{sid_snap}`"
                    ));
                }
            }
            Ok(EvalVal::Known(other)) => {
                any_undet = true;
                unverified_reason = Some(format!(
                    "liveness view `{vv}` evaluated to non-Bool value `{}`",
                    format_ir_value(&other)
                ));
            }
            Err(e) => {
                return TlaVerifyResult::Early(Box::new(
                    TlaRunCtx {
                        inputs_doc: run.inputs_doc.clone(),
                        ..*run
                    }
                    .eval_err(sid_snap, e),
                ));
            }
        }
    }
    if any_false && !any_undet {
        TlaVerifyResult::Verified {
            violated: Vec::new(),
        }
    } else {
        TlaVerifyResult::Unverified {
            reason: unverified_reason.or_else(|| {
                Some(format!(
                    "independent Evaluator did not observe `{vv} == false` on lasso trace state in `{sid_snap}`"
                ))
            }),
            missing: eval_missing,
        }
    }
}

fn verify_tla_deadlock(
    run: &TlaRunCtx<'_>,
    cert: &ParsedTlaCert<'_>,
    sid_snap: &str,
    ce_snap: &IrSnapshot,
) -> TlaVerifyResult {
    // `deadlock_found`: verify via normal Evaluator that EVERY operation in `tla_law_mod`
    // touching ANY counterexample subject's entity type is single-entity and has a `when`
    // guard evaluating to false on EVERY matching counterexample subject.
    let ctx = run.ctx;
    let tla_law_mod = cert
        .cert_obj
        .get("law_module")
        .and_then(|v| v.as_str("law_module").ok());
    let ce_types: BTreeSet<&str> = cert
        .ce_subjects
        .iter()
        .map(|sid| ce_snap.subjects[sid].type_qname.as_str())
        .collect();
    let matching_ops: Vec<&IrOperation> = ctx
        .ir
        .operation_system
        .operations
        .values()
        .filter(|op| {
            tla_law_mod.is_none_or(|lm| op.module == lm)
                && op.params.iter().any(|(_, ty)| {
                    resolve_entity_type_name(ty)
                        .is_some_and(|tq| ce_types.iter().any(|ct| type_qname_matches(ct, tq)))
                })
        })
        .collect();
    if matching_ops.is_empty() {
        return TlaVerifyResult::Unverified {
            reason: Some(format!(
                "no operation declared for `[{}]` to verify TLC deadlock on `{sid_snap}`",
                ce_types.into_iter().collect::<Vec<_>>().join(", ")
            )),
            missing: BTreeSet::new(),
        };
    }

    let empty_ov = SnapshotOverlay::for_snapshot(sid_snap);
    let ev_ctx = EvalCtx {
        ir: ctx.ir,
        snapshot_id: sid_snap,
        overlay: Some(&empty_ov),
        post_overlay: None,
        control: Some(ctx.control),
        excluded_subjects: None,
    };
    let mut all_disabled = true;
    let mut checked_any = false;
    let mut eval_missing = BTreeSet::new();
    let mut unverified_reason = None;
    'ops: for op in &matching_ops {
        if op.params.is_empty() {
            continue;
        }
        let mut param_domains: Vec<Vec<String>> = Vec::with_capacity(op.params.len());
        for (pname, pty) in &op.params {
            let Some(param_tq) = resolve_entity_type_name(pty) else {
                all_disabled = false;
                unverified_reason = Some(format!(
                    "operation `{}` parameter `{pname}` is not an entity parameter; scalar-parameterized deadlock guard check is out of scope",
                    op.qname
                ));
                break 'ops;
            };
            let matches: Vec<String> = cert
                .ce_subjects
                .iter()
                .filter(|sid| type_qname_matches(&ce_snap.subjects[*sid].type_qname, param_tq))
                .cloned()
                .collect();
            param_domains.push(matches);
        }
        if param_domains.iter().any(Vec::is_empty) {
            continue;
        }
        let max_pts = ctx.ir.limits.max_enum_points;
        let mut tuples: Vec<Vec<String>> = vec![Vec::new()];
        for dom in &param_domains {
            let mut next = Vec::new();
            for prefix in &tuples {
                for sid in dom {
                    if let Err(sig) = ctx
                        .control
                        .checkpoint(archsig_common::control::Checkpoint::FiniteIteration)
                    {
                        return TlaVerifyResult::Early(Box::new(finalize_interrupted(
                            ctx,
                            "plan-obs",
                            run.canonical_args,
                            sig,
                            "interrupted while checking multi-entity deadlock guards".to_owned(),
                            vec![BackendKind::BasicEval, BackendKind::TlaBridge],
                            run.inputs_doc.clone(),
                        )));
                    }
                    if next.len() >= max_pts {
                        all_disabled = false;
                        unverified_reason = Some(format!(
                            "multi-entity deadlock guard enumeration for `{}` exceeded max_enum_points={max_pts}",
                            op.qname
                        ));
                        break 'ops;
                    }
                    let mut row = prefix.clone();
                    row.push(sid.clone());
                    next.push(row);
                }
            }
            tuples = next;
        }
        for tup in &tuples {
            checked_any = true;
            let tup_label = tup.join(", ");
            match &op.when_expr {
                None => {
                    all_disabled = false;
                    unverified_reason = Some(format!(
                        "operation `{}` has no `when` guard and remains enabled on `{sid_snap}/({tup_label})`",
                        op.qname
                    ));
                    break 'ops;
                }
                Some(w) => {
                    let mut env = BTreeMap::new();
                    for ((pname, _), sid) in op.params.iter().zip(tup.iter()) {
                        env.insert(
                            pname.clone(),
                            EvalVal::Known(IrValue::SubjectRef {
                                snapshot: sid_snap.to_owned(),
                                subject: sid.clone(),
                            }),
                        );
                    }
                    let mut trace = EvalTrace::default();
                    match eval_expr(&ev_ctx, w, &env, &mut trace, 0) {
                        Ok(EvalVal::Known(IrValue::Bool(false))) => {}
                        Ok(EvalVal::Known(IrValue::Bool(true))) => {
                            all_disabled = false;
                            unverified_reason = Some(format!(
                                "operation `{}` `when` guard evaluates to true on `{sid_snap}/({tup_label})`; deadlock not reproduced",
                                op.qname
                            ));
                            break 'ops;
                        }
                        Ok(EvalVal::Unknown { missing_slots }) => {
                            all_disabled = false;
                            eval_missing.extend(missing_slots);
                            unverified_reason = Some(format!(
                                "operation `{}` `when` guard depends on unobserved slot(s) on `{sid_snap}/({tup_label})`",
                                op.qname
                            ));
                            break 'ops;
                        }
                        Ok(EvalVal::Known(other)) => {
                            all_disabled = false;
                            unverified_reason = Some(format!(
                                "operation `{}` `when` guard evaluated to non-Bool `{}` on `{sid_snap}/({tup_label})`",
                                op.qname,
                                format_ir_value(&other)
                            ));
                            break 'ops;
                        }
                        Err(e) => {
                            return TlaVerifyResult::Early(Box::new(
                                TlaRunCtx {
                                    inputs_doc: run.inputs_doc.clone(),
                                    ..*run
                                }
                                .eval_err(sid_snap, e),
                            ));
                        }
                    }
                }
            }
        }
    }
    if all_disabled && checked_any {
        TlaVerifyResult::Verified {
            violated: Vec::new(),
        }
    } else {
        TlaVerifyResult::Unverified {
            reason: unverified_reason,
            missing: eval_missing,
        }
    }
}

fn finalize_tla_verified_outcome(
    run: TlaRunCtx<'_>,
    cert: &ParsedTlaCert<'_>,
    mut trace: TlaTraceInfo,
    loaded_envelope: &ResponseEnvelope,
    eval_violated: Vec<String>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let source_anchors: Vec<String> = loaded_envelope
        .findings
        .iter()
        .flat_map(|f| {
            f.locations
                .iter()
                .map(|l| format!("{}:{}-{}", l.path, l.line_start, l.line_end))
        })
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();

    let law_decl = if cert.tlc_verdict == "liveness_violated" {
        cert.violated_view
            .clone()
            .or_else(|| cert.violated_prop.clone())
            .unwrap_or_else(|| format!("{}.liveness", cert.tla_module))
    } else {
        cert.violated_law
            .clone()
            .or_else(|| cert.violated_inv.clone())
            .unwrap_or_else(|| format!("{}.deadlock", cert.tla_module))
    };
    if let Some(k) = cert.lasso_loop_start
        && let Some(back) = cert
            .lasso_back_op
            .as_deref()
            .or(cert.lasso_back_action.as_deref())
    {
        trace.when_steps.push(format!("Back to State {k} ({back})"));
    }
    let when_desc = if trace.when_steps.is_empty() {
        format!(
            "evaluate initial TLC counterexample state from `{}`",
            run.handle
        )
    } else {
        trace.when_steps.join(" -> ")
    };
    let then_detail = if cert.tlc_verdict == "deadlock_found" {
        format!("reproduce TLC deadlock trace from `{}`", run.handle)
    } else if cert.tlc_verdict == "liveness_violated" {
        let loop_note = cert
            .lasso_loop_start
            .map(|k| format!(" (lasso loop back to State {k})"))
            .unwrap_or_default();
        format!(
            "reproduce TLC liveness lasso trace violating `{law_decl}`{loop_note} (from `{}`)",
            run.handle
        )
    } else {
        format!(
            "reproduce TLC counterexample violating `{law_decl}` (from `{}`)",
            run.handle
        )
    };

    let cases = [DerivedTestCase {
        id: "TC-TLA-01".to_owned(),
        category: "tla_counterexample_regression".to_owned(),
        law_decl,
        subject_id: cert.ce_subject.clone(),
        given: trace.given,
        given_overlay: BTreeMap::new(),
        when: when_desc,
        then_expected_verdict: "refuted".to_owned(),
        then_detail,
        violated_invariants: eval_violated,
        observed_slots: trace.observed_slots_set.into_iter().collect(),
        source_anchors,
        evaluator_verified: true,
    }];
    let verified_count = cases.iter().filter(|c| c.evaluator_verified).count() as u64;

    let candidates: Vec<CandidateEntry> = cases
        .iter()
        .enumerate()
        .map(|(i, tc)| tc.to_candidate_entry(i))
        .collect();
    let mut certificates = BTreeMap::new();
    certificates.insert(
        "test_cases".to_owned(),
        WireJson::obj([
            ("from_tla", WireJson::Str(run.handle.to_owned())),
            ("tlc_verdict", WireJson::Str(cert.tlc_verdict.to_owned())),
            ("case_count", WireJson::Nat(cases.len() as u64)),
            ("omitted_count", WireJson::Nat(0)),
            (
                "evaluator_verified_all",
                WireJson::Bool(verified_count == cases.len() as u64),
            ),
            (
                "cases",
                WireJson::Arr(cases.iter().map(DerivedTestCase::to_wire_json).collect()),
            ),
            ("omitted_cases", WireJson::Arr(Vec::new())),
        ]),
    );

    let summary = format!(
        "plan-obs --test-cases --from-tla {}: derived {} Evaluator-verified TLC counterexample regression test case(s) (tlc_verdict={})",
        run.handle,
        cases.len(),
        cert.tlc_verdict
    );

    finalize_compute_outcome(
        run.ctx,
        Some(run.cache_key),
        ComputeOutcomeArgs {
            command: "plan-obs",
            canonical_args: run.canonical_args,
            verdict: Verdict::Established,
            interrupt_kind: None,
            summary,
            findings: Vec::new(),
            candidates,
            missing_slots: Vec::new(),
            next_actions: Vec::new(),
            scope_kind: ProofScopeKind::BoundedModelCheck,
            backends_used: vec![BackendKind::BasicEval, BackendKind::TlaBridge],
            applicability_satisfied: true,
            bounded: true,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: verified_count == cases.len() as u64,
            caveat: "regression test scenario converted from ingested TLC counterexample trace and independently verified by normal Evaluator"
                .to_owned(),
            applicability_checks: Vec::new(),
            certificates,
            reevaluation_doc: WireJson::obj([
                (
                    "checked",
                    WireJson::Bool(verified_count == cases.len() as u64),
                ),
                ("verified_cases", WireJson::Nat(verified_count)),
            ]),
            inputs_doc: run.inputs_doc,
        },
    )
}
