//! 計算系コマンド・外部連携（TLA+ 等）共通の出力封筒検証・観測事実補完・`EvidenceDoc` 保存ヘルパ。

use crate::codes::{
    BackendKind, InterruptKind, ProofScopeKind, SourceFreshness, Verdict, resolve_exit_code,
};
use crate::envelope::{
    ApplicabilityCheck, CandidateEntry, EvidenceDoc, Finding, MissingSlot, NextAction, ProofScope,
    RESPONSE_FORMAT, RESPONSE_SEMANTICS, ResponseEnvelope,
};
use crate::error::IrResult;
use crate::explain_facts::inject_observed_facts_for_envelope;
use crate::json_wire::WireJson;
use crate::model::UnifiedIr;
use crate::store::{
    CommandCacheKey, StoredHandle, compute_evidence_digest, save_cached_response,
    save_evidence_opts, save_handle_with_evidence_digest_opts,
};
use archsig_common::control::Signal;
use std::collections::BTreeMap;
use std::path::Path;

pub struct FinalizeOutcomeArgs<'a> {
    pub handle: String,
    pub display_command: &'a str,
    pub ir_digest: &'a str,
    pub ir: Option<&'a UnifiedIr>,
    pub state_dir: Option<&'a Path>,
    pub cache_key: Option<&'a CommandCacheKey>,
    pub no_cache: bool,
    pub no_fsync: bool,
    pub verdict: Verdict,
    pub interrupt_kind: Option<InterruptKind>,
    pub summary: String,
    pub findings: Vec<Finding>,
    pub candidates: Vec<CandidateEntry>,
    pub missing_slots: Vec<MissingSlot>,
    pub next_actions: Vec<NextAction>,
    pub scope_kind: ProofScopeKind,
    pub backends_used: Vec<BackendKind>,
    pub source_freshness: SourceFreshness,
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

/// 統一出力封筒 + `EvidenceDoc` を構築・検証し、ハンドルストア（非中断時）・第 1 段キャッシュへ保存する。
pub fn finalize_and_persist_outcome(
    args: FinalizeOutcomeArgs<'_>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let exit_code = resolve_exit_code(args.verdict, args.interrupt_kind)?;
    let handle = args.handle;
    let is_interrupted = args.verdict == Verdict::Interrupted;
    let evidence_ref = format!(".archsig/evidence/{handle}.json");

    let envelope = ResponseEnvelope {
        format: RESPONSE_FORMAT.to_owned(),
        semantics: RESPONSE_SEMANTICS.to_owned(),
        command: args.display_command.to_owned(),
        verdict: args.verdict,
        exit_code,
        interrupt_kind: args.interrupt_kind,
        handle: if is_interrupted {
            None
        } else {
            Some(handle.clone())
        },
        summary: args.summary,
        findings: args.findings,
        candidates: args.candidates,
        missing_slots: args.missing_slots,
        next_actions: args.next_actions,
        proof_scope: Some(ProofScope {
            scope_kind: args.scope_kind,
            backends_used: args.backends_used,
            source_freshness: args.source_freshness,
            applicability_satisfied: args.applicability_satisfied,
            bounded: args.bounded,
            vacuously_true_empty_fiber: args.vacuously_true_empty_fiber,
            reevaluation_verified: args.reevaluation_verified,
            caveat: args.caveat,
        }),
        evidence_ref: if is_interrupted {
            None
        } else {
            Some(evidence_ref)
        },
        issues: Vec::new(),
    };
    envelope.validate(true)?;

    let inputs_doc = match args.ir {
        Some(ir) => inject_observed_facts_for_envelope(ir, args.inputs_doc, Some(&envelope)),
        None => args.inputs_doc,
    };

    let evidence = EvidenceDoc {
        inputs: inputs_doc,
        ir_digest: args.ir_digest.to_owned(),
        applicability_checks: args.applicability_checks,
        certificates: args.certificates,
        reevaluation: args.reevaluation_doc,
    };

    if let Some(sd) = args.state_dir
        && !is_interrupted
    {
        save_evidence_opts(sd, &handle, &evidence, args.no_fsync)?;
        let ev_digest = compute_evidence_digest(&evidence)?;
        save_handle_with_evidence_digest_opts(
            sd,
            &StoredHandle {
                handle,
                command: args.display_command.to_owned(),
                ir_digest: args.ir_digest.to_owned(),
                envelope: envelope.clone(),
            },
            Some(&ev_digest),
            args.no_fsync,
        )?;
        if let Some(ck) = args.cache_key
            && !args.no_cache
        {
            save_cached_response(sd, ck, &envelope)?;
        }
    }

    Ok((envelope, evidence))
}

pub struct InterruptedOutcomeArgs<'a> {
    pub handle: String,
    pub display_command: &'a str,
    pub ir_digest: &'a str,
    pub state_dir: Option<&'a Path>,
    pub no_fsync: bool,
    pub source_freshness: SourceFreshness,
    pub scope_kind: ProofScopeKind,
    pub backends_used: Vec<BackendKind>,
    pub signal: Signal,
    pub summary: String,
    pub inputs_doc: WireJson,
}

/// 協調中断（`SIGINT` / `SIGTERM` / `--timeout`）時の共通封筒構築（ストア・キャッシュ保存なし）。
pub fn finalize_interrupted_outcome(
    args: InterruptedOutcomeArgs<'_>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    finalize_and_persist_outcome(FinalizeOutcomeArgs {
        handle: args.handle,
        display_command: args.display_command,
        ir_digest: args.ir_digest,
        ir: None,
        state_dir: args.state_dir,
        cache_key: None,
        no_cache: true,
        no_fsync: args.no_fsync,
        verdict: Verdict::Interrupted,
        interrupt_kind: Some(InterruptKind::from(args.signal)),
        summary: args.summary,
        findings: Vec::new(),
        candidates: Vec::new(),
        missing_slots: Vec::new(),
        next_actions: Vec::new(),
        scope_kind: args.scope_kind,
        backends_used: args.backends_used,
        source_freshness: args.source_freshness,
        applicability_satisfied: false,
        bounded: false,
        vacuously_true_empty_fiber: false,
        reevaluation_verified: false,
        caveat: "interrupted cooperatively before completion".to_owned(),
        applicability_checks: Vec::new(),
        certificates: BTreeMap::new(),
        reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
        inputs_doc: args.inputs_doc,
    })
}
