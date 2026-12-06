//! SHIGURE 共通ブリッジ：計算資源上限・協調中断 `Control`・JSON 変換・封筒/証跡/キャッシュ確定。

use crate::poly_lower::provenance_to_source_ref;
use archsig_common::canonical::Json as ShJson;
use archsig_common::control::Control;
use archsig_eval::{EvalError, SlotKey, slot_key_to_ir_type};
use archsig_ir::store::{
    CommandCacheKey, StoredHandle, compute_handle_id, save_cached_response, save_evidence,
    save_handle,
};
use archsig_ir::{
    ApplicabilityCheck, BackendKind, CandidateEntry, EvidenceDoc, Finding, HumanGate,
    InterruptKind, IrError, IrResult, MissingSlot, NextAction, ProofScope, ProofScopeKind,
    RESPONSE_FORMAT, RESPONSE_SEMANTICS, ResponseEnvelope, SourceFreshness, UndeterminedCode,
    UnifiedIr, Verdict, WireJson, provenance_to_location, resolve_exit_code,
};
use archsig_shigure::ShigureLimits;
use archsig_shigure::control::with_active_control;
use archsig_shigure::ir::provenance::{MathClause, Provenance};
use archsig_shigure::ir::result::{
    ApplicabilityCheck as ShApplicabilityCheck, SilenceReason, Verdict as ShVerdict,
};
use archsig_shigure::limits::with_active_limits;
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

pub const COMPILER_BACKEND_VERSION: &str = "archsig-0.6.0-b2";

/// コンパイラ実行コンテキスト。
#[derive(Clone, Copy)]
pub struct CompileCtx<'a> {
    pub ir: &'a UnifiedIr,
    pub state_dir: Option<&'a Path>,
    pub control: &'a Control,
    pub no_cache: bool,
    pub source_freshness: SourceFreshness,
}

/// `ShigureLimitConfig`（50 項目上限）と `Control` を束縛して SHIGURE 計算を実行する。
pub fn run_shigure_guarded<F, R>(ir: &UnifiedIr, control: &Control, f: F) -> Result<R, EvalError>
where
    F: FnOnce() -> R,
{
    if let Err(sig) = control.checkpoint(archsig_common::control::Checkpoint::Work) {
        return Err(EvalError::interrupted(
            sig,
            "cancelled before solver dispatch",
        ));
    }
    let sh_limits = ShigureLimits::from(ir.limits.clone());
    let out = with_active_limits(&sh_limits, || with_active_control(control, f));
    if let Err(sig) = control.checkpoint(archsig_common::control::Checkpoint::Work) {
        return Err(EvalError::interrupted(
            sig,
            "cancelled after solver dispatch",
        ));
    }
    Ok(out)
}

/// `UnifiedIr` 内の全由来を SHIGURE の `Provenance` として構成する。
pub fn build_shigure_provenance(ir: &UnifiedIr, clauses: Vec<MathClause>) -> Provenance {
    let origins = ir
        .object_model
        .origins
        .values()
        .map(provenance_to_source_ref)
        .collect();
    Provenance::new(origins, clauses)
}

/// SHIGURE 内部 `Json` を `archsig-ir` の厳格 `WireJson` へロスレス変換する。
pub fn shigure_json_to_wire(j: &ShJson) -> WireJson {
    match j {
        ShJson::Bool(b) => WireJson::Bool(*b),
        ShJson::Nat(n) => WireJson::Nat(*n),
        ShJson::Str(s) => WireJson::Str(s.clone()),
        ShJson::Arr(xs) => WireJson::Arr(xs.iter().map(shigure_json_to_wire).collect()),
        ShJson::NodeReferences(refs) => WireJson::Arr(
            refs.iter()
                .map(|r| WireJson::Str(format!("n{r}")))
                .collect(),
        ),
        ShJson::Obj(map) => WireJson::Obj(
            map.iter()
                .map(|(k, v)| (k.clone(), shigure_json_to_wire(v)))
                .collect(),
        ),
    }
}

pub fn shigure_checks_to_ir(checks: &[ShApplicabilityCheck]) -> Vec<ApplicabilityCheck> {
    checks
        .iter()
        .map(|c| ApplicabilityCheck {
            name: c.condition.clone(),
            passed: c.satisfied,
            detail: c
                .detail
                .clone()
                .unwrap_or_else(|| c.clause.stable_id().to_owned()),
        })
        .collect()
}

pub fn map_shigure_verdict(v: &ShVerdict) -> Verdict {
    match v {
        ShVerdict::Established => Verdict::Established,
        ShVerdict::Refuted => Verdict::Refuted,
        ShVerdict::Undetermined(_) => Verdict::Undetermined,
    }
}

/// SHIGURE の `SilenceReason` を `computations.md §3.1` 全 26 種 `UndeterminedCode` と `NextAction` へ写像する。
pub fn map_silence_reason(reason: &SilenceReason) -> (UndeterminedCode, String, Vec<NextAction>) {
    let code = UndeterminedCode::parse(reason.code())
        .unwrap_or(UndeterminedCode::ApplicabilityConditionNotMet);
    match reason {
        SilenceReason::UnobservedDependency { slots } => (
            code,
            format!("unobserved dependencies remain: {}", slots.join(", ")),
            vec![NextAction::RunCommand {
                command: "archsig plan-obs".to_owned(),
                reason: "missing slot(s) must be observed before definitive verification"
                    .to_owned(),
            }],
        ),
        SilenceReason::ResourceLimitExceeded {
            limit_name,
            limit,
            observed,
            detail,
        } => (
            UndeterminedCode::ResourceLimitExceeded,
            detail.clone(),
            vec![NextAction::AdjustLimit {
                limit_name: limit_name.clone(),
                current: *limit,
                observed: *observed,
                command: format!(
                    "--limit {limit_name}={}",
                    observed.saturating_mul(2).max(limit + 1)
                ),
            }],
        ),
        SilenceReason::ApplicabilityConditionNotMet { condition, detail } => {
            let mut acts = Vec::new();
            let eff_code = if condition.contains("unguarded_global_polynomial_operations") {
                acts.push(NextAction::RunTla {
                    command: "archsig tla export".to_owned(),
                    reason: "guarded operation requires bounded TLA+ model checking".to_owned(),
                });
                UndeterminedCode::GuardedOperationRequiresModelCheck
            } else {
                UndeterminedCode::ApplicabilityConditionNotMet
            };
            (eff_code, detail.clone(), acts)
        }
        other => (
            code,
            format!(
                "{} ({})",
                other.code(),
                shigure_json_to_wire(&other.to_json()).to_canonical_json_line()
            ),
            vec![NextAction::AskHuman {
                gate: HumanGate::ReviewConstraintsOrScope,
                options: vec!["adjust_law".to_owned(), "provide_observation".to_owned()],
                reason: format!("backend reported undetermined reason `{}`", other.code()),
            }],
        ),
    }
}

pub fn make_cache_key(
    ctx: &CompileCtx<'_>,
    command: &str,
    canonical_args: &str,
) -> CommandCacheKey {
    CommandCacheKey {
        ir_digest: ctx.ir.ir_digest.clone(),
        command: command.to_owned(),
        canonical_args: canonical_args.to_owned(),
        limits_digest: archsig_lang::lock::digest_bytes(
            ctx.ir.limits.to_json().canonical().as_bytes(),
        ),
        backend_version: COMPILER_BACKEND_VERSION.to_owned(),
    }
}

pub struct ComputeOutcomeArgs<'a> {
    pub command: &'a str,
    pub canonical_args: &'a str,
    pub verdict: Verdict,
    pub interrupt_kind: Option<InterruptKind>,
    pub summary: String,
    pub findings: Vec<Finding>,
    pub candidates: Vec<CandidateEntry>,
    pub missing_slots: Vec<MissingSlot>,
    pub next_actions: Vec<NextAction>,
    pub scope_kind: ProofScopeKind,
    pub backends_used: Vec<BackendKind>,
    pub applicability_satisfied: bool,
    pub bounded: bool,
    pub vacuously_true_empty_fiber: bool,
    pub reevaluation_verified: bool,
    pub caveat: String,
    pub applicability_checks: Vec<ApplicabilityCheck>,
    pub certificates: BTreeMap<String, WireJson>,
    pub reevaluation_doc: WireJson,
    pub inputs_doc: WireJson,
}

/// 統一出力封筒 + `EvidenceDoc` を構築・検証し、ハンドルストアと第 1 段キャッシュへ保存する。
pub fn finalize_compute_outcome(
    ctx: &CompileCtx<'_>,
    cache_key: Option<&CommandCacheKey>,
    args: ComputeOutcomeArgs<'_>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let limits_digest =
        archsig_lang::lock::digest_bytes(ctx.ir.limits.to_json().canonical().as_bytes());
    let handle = compute_handle_id(
        args.command,
        &ctx.ir.ir_digest,
        args.canonical_args,
        &limits_digest,
    );
    let exit_code = resolve_exit_code(args.verdict, args.interrupt_kind)?;
    let evidence_ref = format!(".archsig/evidence/{handle}.json");

    let envelope = ResponseEnvelope {
        format: RESPONSE_FORMAT.to_owned(),
        semantics: RESPONSE_SEMANTICS.to_owned(),
        command: args.command.to_owned(),
        verdict: args.verdict,
        exit_code,
        interrupt_kind: args.interrupt_kind,
        handle: Some(handle.clone()),
        summary: args.summary,
        findings: args.findings,
        candidates: args.candidates,
        missing_slots: args.missing_slots,
        next_actions: args.next_actions,
        proof_scope: Some(ProofScope {
            scope_kind: args.scope_kind,
            backends_used: args.backends_used,
            source_freshness: ctx.source_freshness,
            applicability_satisfied: args.applicability_satisfied,
            bounded: args.bounded,
            vacuously_true_empty_fiber: args.vacuously_true_empty_fiber,
            reevaluation_verified: args.reevaluation_verified,
            caveat: args.caveat,
        }),
        evidence_ref: Some(evidence_ref),
        issues: Vec::new(),
    };
    envelope.validate(true)?;

    let evidence = EvidenceDoc {
        inputs: args.inputs_doc,
        ir_digest: ctx.ir.ir_digest.clone(),
        applicability_checks: args.applicability_checks,
        certificates: args.certificates,
        reevaluation: args.reevaluation_doc,
    };

    if let Some(sd) = ctx.state_dir {
        save_evidence(sd, &handle, &evidence)?;
        save_handle(
            sd,
            &StoredHandle {
                handle,
                command: args.command.to_owned(),
                ir_digest: ctx.ir.ir_digest.clone(),
                envelope: envelope.clone(),
            },
        )?;
        if let Some(ck) = cache_key
            && !ctx.no_cache
            && args.verdict != Verdict::Interrupted
        {
            save_cached_response(sd, ck, &envelope)?;
        }
    }

    Ok((envelope, evidence))
}

/// 協調中断（`SIGINT` / `SIGTERM` / `--timeout`）時の統一出力封筒を生成する（キャッシュ保存禁止）。
pub fn finalize_interrupted(
    ctx: &CompileCtx<'_>,
    command: &str,
    canonical_args: &str,
    signal: archsig_common::control::Signal,
    detail: String,
    backends_used: Vec<BackendKind>,
    inputs_doc: WireJson,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let interrupt_kind = match signal {
        archsig_common::control::Signal::Int => InterruptKind::Sigint,
        archsig_common::control::Signal::Term => InterruptKind::Sigterm,
        archsig_common::control::Signal::Timeout => InterruptKind::Timeout,
    };
    finalize_compute_outcome(
        ctx,
        None,
        ComputeOutcomeArgs {
            command,
            canonical_args,
            verdict: Verdict::Interrupted,
            interrupt_kind: Some(interrupt_kind),
            summary: detail,
            findings: Vec::new(),
            candidates: Vec::new(),
            missing_slots: Vec::new(),
            next_actions: Vec::new(),
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used,
            applicability_satisfied: false,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: false,
            caveat: "interrupted cooperatively before completion".to_owned(),
            applicability_checks: Vec::new(),
            certificates: BTreeMap::new(),
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
            inputs_doc,
        },
    )
}

pub fn eval_err_to_ir(e: EvalError) -> IrError {
    match e {
        EvalError::Usage(m) => {
            let code = if m.contains("ambiguous default snapshot") {
                "ambiguous_default_snapshot"
            } else {
                "usage_error"
            };
            IrError::usage(code, m)
        }
        EvalError::Invalid(m) => IrError::invalid("invalid_eval", m),
        EvalError::Ir(m) => IrError::invalid("ir_error", m),
        EvalError::Interrupted { signal, detail } => {
            IrError::invalid("interrupted", format!("{}: {detail}", signal.wire()))
        }
        EvalError::Undetermined { code, detail, .. } => IrError::invalid(code.as_str(), detail),
    }
}

pub fn parse_scalar_lit_str(
    raw: &str,
    domain: &archsig_shigure::ir::term::CoeffDomain,
) -> Option<archsig_shigure::ir::term::ScalarLit> {
    use archsig_shigure::ir::term::{CoeffDomain, ScalarLit};
    let s = raw.trim();
    match domain {
        CoeffDomain::Z => s.parse::<BigInt>().ok().map(ScalarLit::int),
        CoeffDomain::Q => {
            if let Some((n, d)) = s.split_once('/') {
                let nb = n.trim().parse::<BigInt>().ok()?;
                let db = d.trim().parse::<BigInt>().ok()?;
                ScalarLit::rat(nb, db)
            } else {
                let nb = s.parse::<BigInt>().ok()?;
                ScalarLit::rat(nb, 1)
            }
        }
        CoeffDomain::Fp(p) => {
            let nb = s.parse::<BigInt>().ok()?;
            ScalarLit::fp(nb, p.clone())
        }
    }
}

pub(crate) fn slot_keys_to_missing_slots(
    ir: &UnifiedIr,
    snap_id: &str,
    keys: &BTreeSet<SlotKey>,
) -> Vec<MissingSlot> {
    let snap = ir.object_model.snapshots.get(snap_id);
    keys.iter()
        .map(|k| {
            let subj = snap.and_then(|s| s.subjects.get(&k.1)).or_else(|| {
                ir.object_model
                    .snapshots
                    .get(&k.0)
                    .and_then(|s| s.subjects.get(&k.1))
            });
            let locs = subj
                .and_then(|s| provenance_to_location(&s.provenance))
                .into_iter()
                .collect();
            MissingSlot {
                snapshot: k.0.clone(),
                subject: k.1.clone(),
                field: k.2.clone(),
                field_type: slot_key_to_ir_type(ir, k),
                suggested_locations: locs,
            }
        })
        .collect()
}

pub(crate) fn build_adjust_limit_action(
    limit_name: &str,
    current: u64,
    observed: u64,
) -> NextAction {
    let suggested = observed.max(current.saturating_mul(2)).max(2);
    NextAction::AdjustLimit {
        limit_name: limit_name.to_owned(),
        current,
        observed,
        command: format!("--limit {limit_name}={suggested}"),
    }
}

pub(crate) fn build_limit_actions_from_code(
    ir: &UnifiedIr,
    code: UndeterminedCode,
    detail: &str,
) -> Vec<NextAction> {
    if code != UndeterminedCode::ResourceLimitExceeded {
        return Vec::new();
    }
    let (lname, cur) = if detail.contains("max_bigint_bits") || detail.contains("bit length") {
        ("max_bigint_bits", ir.limits.max_bigint_bits)
    } else if detail.contains("max_poly_terms") || detail.contains("polynomial term count") {
        ("max_poly_terms", ir.limits.max_poly_terms as u64)
    } else if detail.contains("max_pareto_scopes") {
        ("max_pareto_scopes", ir.limits.max_pareto_scopes as u64)
    } else if detail.contains("max_fp_points") {
        ("max_fp_points", ir.limits.max_fp_points as u64)
    } else {
        ("max_enum_points", ir.limits.max_enum_points as u64)
    };
    vec![build_adjust_limit_action(lname, cur, cur + 1)]
}
