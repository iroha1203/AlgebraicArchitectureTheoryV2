//! SHIGURE 共通ブリッジ：計算資源上限・協調中断 `Control`・JSON 変換・封筒/証跡/キャッシュ確定。

use crate::poly_lower::provenance_to_source_ref;
pub use crate::shigure_silence::{
    actions_for_undetermined, default_next_actions_for_undetermined,
    make_guarded_undetermined_finding, make_resource_limit_finding, make_undetermined_finding,
    map_silence_reason, silence_reason_guarded_operations, silence_reason_limit_info,
    silence_reason_unobserved_slots,
};
pub(crate) use crate::shigure_silence::{
    build_adjust_limit_action, collect_ir_guarded_operations,
    collect_ir_guarded_operations_in_module, missing_slot_labels, silence_reason_to_finding_detail,
};
use archsig_common::control::Control;
pub(crate) use archsig_eval::{
    EvalError, FieldObserveCosts, SlotKey, collect_field_observe_costs, slot_key_to_ir_type,
};
use archsig_ir::store::{
    CommandCacheKey, compute_handle_id, load_cached_response, load_evidence, load_handle,
};
use archsig_ir::{
    ApplicabilityCheck, BackendKind, CandidateEntry, EvidenceDoc, FinalizeOutcomeArgs, Finding,
    FindingCode, InterruptKind, InterruptedOutcomeArgs, IrError, IrResult, MissingSlot, NextAction,
    ProofScopeKind, ResourceLimitInfo, ResponseEnvelope, SourceFreshness, StoredHandle,
    UndeterminedCode, UnifiedIr, Verdict, WireJson, WireJsonExt, finalize_and_persist_outcome,
    finalize_interrupted_outcome, provenance_to_location,
};
use archsig_shigure::control::run_with_context;
use archsig_shigure::ir::provenance::{MathClause, Provenance};
use archsig_shigure::ir::result::{
    ApplicabilityCheck as ShApplicabilityCheck, SilenceReason, Verdict as ShVerdict,
};
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

pub const COMPILER_BACKEND_VERSION: &str = "archsig-0.6.1";

/// SHIGURE の生スロット表記（`"snap.subj.field"` / `"subj.field"` / `"field"`、`m[a.b]` 含む）を `SlotKey` 集合へ変換する。
pub(crate) fn raw_slots_to_keys<I, S>(default_snap: Option<&str>, slots: I) -> BTreeSet<SlotKey>
where
    I: IntoIterator<Item = S>,
    S: AsRef<str>,
{
    let fallback_snap = default_snap.unwrap_or("");
    slots
        .into_iter()
        .filter_map(|raw| {
            let s = raw.as_ref().trim();
            if s.is_empty() {
                return None;
            }
            let head = s.split('[').next().unwrap_or(s);
            let dot_count = head.chars().filter(|&c| c == '.').count();
            let (snap, subj, fld) = if dot_count >= 2 {
                let mut parts = s.splitn(3, '.');
                match (parts.next(), parts.next(), parts.next()) {
                    (Some(a), Some(b), Some(c)) => (a, b, c),
                    _ => return None,
                }
            } else if dot_count == 1 {
                let (subj, fld) = s.split_once('.')?;
                (fallback_snap, subj, fld)
            } else {
                (fallback_snap, "", s)
            };
            Some(SlotKey::from_display_field(snap, subj, fld))
        })
        .collect()
}

/// `PolyLowerError` を `EvalError`（中断・資源上限・未観測・係数域・適用条件外）へ忠実に写像する。
pub(crate) fn poly_lower_err_to_eval_err(
    snap_id: Option<&str>,
    err: crate::poly_lower::PolyLowerError,
    fallback_code: UndeterminedCode,
    context: &str,
) -> EvalError {
    use crate::poly_lower::PolyLowerError;
    match err {
        PolyLowerError::Cancelled { signal, detail } => EvalError::interrupted(signal, detail),
        PolyLowerError::ResourceLimitExceeded { info, detail } => {
            EvalError::resource_limit(info, detail)
        }
        PolyLowerError::Unobserved(slots) => {
            let joined = slots.iter().cloned().collect::<Vec<_>>().join(", ");
            EvalError::Undetermined {
                code: UndeterminedCode::UnobservedDependency,
                limit_info: None,
                detail: format!("{context}: unobserved slot(s): {joined}"),
                missing_slots: raw_slots_to_keys(snap_id, &slots),
                guarded_operations: Vec::new(),
            }
        }
        PolyLowerError::UnsupportedCoeffDomain(detail) => EvalError::undetermined(
            UndeterminedCode::UnsupportedCoeffRing,
            format!("{context}: {detail}"),
        ),
        PolyLowerError::NonPolynomial(detail)
        | PolyLowerError::EqualityExpected(detail)
        | PolyLowerError::Nonlinear(detail) => {
            EvalError::undetermined(fallback_code, format!("{context}: {detail}"))
        }
    }
}

/// `AlgebraError` を `EvalError`（中断・資源上限・その他不正）へ忠実に写像する。
pub(crate) fn algebra_err_to_eval_err(
    e: archsig_shigure::algebra::poly::AlgebraError,
    context: &str,
) -> EvalError {
    use archsig_shigure::algebra::poly::AlgebraError;
    match e {
        AlgebraError::Cancelled { signal, detail } => EvalError::interrupted(signal, detail),
        AlgebraError::ResourceLimitExceeded {
            limit_name,
            limit,
            observed,
            detail,
        } => EvalError::resource_limit(
            archsig_ir::ResourceLimitInfo::new(limit_name, limit, observed),
            detail,
        ),
        other => EvalError::invalid(format!("{context}: {other}")),
    }
}

/// コンパイラ実行コンテキスト。
#[derive(Clone, Copy)]
pub struct CompileCtx<'a> {
    pub ir: &'a UnifiedIr,
    pub state_dir: Option<&'a Path>,
    pub control: &'a Control,
    pub no_cache: bool,
    pub no_fsync: bool,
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
    let out = run_with_context(&ir.limits, control, f);
    if let Err(sig) = control.checkpoint(archsig_common::control::Checkpoint::Work) {
        return Err(EvalError::interrupted(
            sig,
            "cancelled after solver dispatch",
        ));
    }
    Ok(out)
}

/// SHIGURE タスク検証を `ShigureLimits` / `Control` 配下で実行し、中断・資源上限超過・検証失敗を `EvalError` へ写像する。
pub fn run_shigure_validated<F, R>(
    ir: &UnifiedIr,
    control: &Control,
    context: &str,
    f: F,
) -> Result<R, EvalError>
where
    F: FnOnce() -> Result<R, archsig_shigure::ir::validate::ValidationError>,
{
    match run_shigure_guarded(ir, control, f)? {
        Ok(val) => Ok(val),
        Err(archsig_shigure::ir::validate::ValidationError::Cancelled { signal, detail }) => {
            Err(EvalError::interrupted(signal, detail))
        }
        Err(archsig_shigure::ir::validate::ValidationError::ResourceLimitExceeded {
            limit_name,
            limit,
            observed,
            detail,
        }) => {
            let msg = if detail.contains(&limit_name) {
                detail
            } else {
                format!("{limit_name} exceeded ({observed} > {limit}): {detail}")
            };
            Err(EvalError::resource_limit(
                ResourceLimitInfo::new(limit_name, limit, observed),
                msg,
            ))
        }
        Err(e) => Err(EvalError::invalid(format!("{context}: {e}"))),
    }
}

/// `run_shigure_validated` / `run_shigure_guarded` が返した `EvalError` を統一封筒または `IrError` へ変換する。
pub fn handle_eval_err_or_undet(
    ctx: &CompileCtx<'_>,
    command: &str,
    canonical_args: &str,
    backends_used: Vec<BackendKind>,
    inputs_doc: WireJson,
    err: EvalError,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    handle_eval_error(
        ctx,
        EvalErrorHandleArgs {
            command,
            canonical_args,
            cache_key: None,
            snap_id: None,
            backends_used,
            inputs_doc,
        },
        err,
    )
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

/// `origins` が空の場合は指定スナップショット（または先頭スナップショット） provenance で補完する。
pub fn build_shigure_provenance_or_fallback(
    ir: &UnifiedIr,
    snap_opt: Option<&archsig_ir::model::IrSnapshot>,
    clauses: Vec<MathClause>,
) -> Provenance {
    let mut prov = build_shigure_provenance(ir, clauses);
    if prov.origins.is_empty()
        && let Some(s) = snap_opt.or_else(|| ir.object_model.snapshots.values().next())
    {
        prov.origins.push(provenance_to_source_ref(&s.provenance));
    }
    prov
}

pub fn shigure_checks_to_ir(checks: &[ShApplicabilityCheck]) -> Vec<ApplicabilityCheck> {
    checks
        .iter()
        .map(|c| ApplicabilityCheck {
            name: c.condition.clone(),
            passed: c.satisfied,
            detail: c.detail.clone().unwrap_or_else(|| c.condition.clone()),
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

pub fn make_cache_key(
    ctx: &CompileCtx<'_>,
    command: &str,
    canonical_args: &str,
) -> CommandCacheKey {
    CommandCacheKey {
        ir_digest: ctx.ir.ir_digest.clone(),
        command: command.to_owned(),
        canonical_args: canonical_args.to_owned(),
        limits_digest: archsig_common::canonical::sha256_digest(
            ctx.ir.limits.to_json().canonical().as_bytes(),
        ),
        backend_version: COMPILER_BACKEND_VERSION.to_owned(),
    }
}

/// 結果封筒生成前に確定するハンドル ID を計算する。
pub fn compute_outcome_handle(ctx: &CompileCtx<'_>, command: &str, canonical_args: &str) -> String {
    let limits_digest =
        archsig_common::canonical::sha256_digest(ctx.ir.limits.to_json().canonical().as_bytes());
    compute_handle_id(command, &ctx.ir.ir_digest, canonical_args, &limits_digest)
}

/// 第 1 段コマンドキャッシュを参照し、ハンドル・証跡の双方が健全なら今回の `source_freshness` を反映して返す。
/// 証跡または保存済みハンドルが欠損・破損している場合は `Ok(None)` へフォールバックして再計算・再保存する。
pub fn try_load_cached_compute(
    ctx: &CompileCtx<'_>,
    cache_key: &CommandCacheKey,
) -> IrResult<Option<(ResponseEnvelope, EvidenceDoc)>> {
    if ctx.no_cache {
        return Ok(None);
    }
    let Some(sd) = ctx.state_dir else {
        return Ok(None);
    };
    let mut cached_env = match load_cached_response(sd, cache_key) {
        Ok(Some(env)) => env,
        Ok(None) => return Ok(None),
        Err(e) if e.code == "symlink_rejected" => return Err(e),
        Err(_) => return Ok(None),
    };
    if cached_env.verdict == Verdict::Interrupted {
        return Ok(None);
    }
    let Some(handle) = cached_env.handle.clone() else {
        return Ok(None);
    };
    let stored = match load_handle(sd, &handle) {
        Ok(s) => s,
        Err(e) if e.code == "symlink_rejected" => return Err(e),
        Err(_) => return Ok(None),
    };
    let ev = match load_evidence(sd, &handle) {
        Ok(e) => e,
        Err(e) if e.code == "symlink_rejected" => return Err(e),
        Err(_) => return Ok(None),
    };
    if stored.ir_digest != ctx.ir.ir_digest
        || ev.ir_digest != ctx.ir.ir_digest
        || stored.envelope.verdict == Verdict::Interrupted
        || stored.envelope.verdict != cached_env.verdict
        || stored.envelope.exit_code != cached_env.exit_code
    {
        return Ok(None);
    }
    if let Some(ps) = cached_env.proof_scope.as_mut() {
        ps.source_freshness = ctx.source_freshness;
    }
    if stored
        .envelope
        .proof_scope
        .as_ref()
        .map(|p| p.source_freshness)
        != Some(ctx.source_freshness)
    {
        let ev_digest = archsig_ir::store::compute_evidence_digest(&ev)?;
        archsig_ir::store::save_handle_with_evidence_digest_opts(
            sd,
            &StoredHandle {
                handle,
                command: cached_env.command.clone(),
                ir_digest: ctx.ir.ir_digest.clone(),
                envelope: cached_env.clone(),
            },
            Some(&ev_digest),
            ctx.no_fsync,
        )?;
    }
    Ok(Some((cached_env, ev)))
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

fn extract_module_prefix(name: &str) -> Option<&str> {
    name.split_once('.')
        .map(|(m, _)| m)
        .filter(|m| !m.is_empty())
}

fn is_tla_supported_type(ir: &UnifiedIr, ty: &archsig_lang::check::schema::ResolvedType) -> bool {
    match ty {
        archsig_lang::check::schema::ResolvedType::Z
        | archsig_lang::check::schema::ResolvedType::Bool => true,
        archsig_lang::check::schema::ResolvedType::Option(inner) => {
            is_tla_supported_type(ir, inner)
        }
        archsig_lang::check::schema::ResolvedType::Data(qname) => ir
            .object_model
            .data_types
            .get(qname)
            .is_some_and(|dt| dt.ctors.iter().all(|v| v.args.is_empty())),
        _ => false,
    }
}

/// 対象モジュール（未指定時は全体）に `operation` 宣言が存在し、その対象エンティティが
/// TLA+ 書き出し対応型のみを持つかを判定する。
pub(crate) fn is_tla_export_applicable_in_ir(ir: &UnifiedIr, law_module: Option<&str>) -> bool {
    let ops: Vec<_> = ir
        .operation_system
        .operations
        .values()
        .filter(|op| law_module.is_none_or(|lm| op.module == lm))
        .collect();
    if ops.is_empty() {
        return false;
    }
    for op in &ops {
        for (_, pty) in &op.params {
            if let archsig_lang::check::schema::ResolvedType::Entity(ent_qname) = pty
                && let Some(ent) = ir.object_model.entities.get(ent_qname)
                && ent.fields.iter().any(|f| !is_tla_supported_type(ir, &f.ty))
            {
                return false;
            }
        }
    }
    true
}

fn infer_law_module_for_next_actions(
    ir: &UnifiedIr,
    inputs_doc: &WireJson,
    findings: &[Finding],
) -> Option<String> {
    if let WireJson::Obj(map) = inputs_doc {
        if let Some(WireJson::Str(m)) = map.get("law_module")
            && !m.is_empty()
        {
            return Some(m.clone());
        }
        for key in ["change", "operation", "op", "target", "invariant"] {
            if let Some(WireJson::Str(s)) = map.get(key)
                && let Some(m) = extract_module_prefix(s)
            {
                return Some(m.to_owned());
            }
        }
        for key in ["targets", "invariants", "ops"] {
            if let Some(WireJson::Arr(arr)) = map.get(key) {
                for item in arr {
                    if let WireJson::Str(s) = item
                        && let Some(m) = extract_module_prefix(s)
                    {
                        return Some(m.to_owned());
                    }
                }
            }
        }
    }
    for f in findings {
        if let WireJson::Obj(map) = &f.detail {
            for key in ["guarded_operations", "operations", "invariants"] {
                if let Some(WireJson::Arr(arr)) = map.get(key) {
                    for item in arr {
                        if let WireJson::Str(s) = item
                            && let Some(m) = extract_module_prefix(s)
                        {
                            return Some(m.to_owned());
                        }
                    }
                }
            }
            for key in ["law_module", "operation", "invariant", "change", "target"] {
                if let Some(WireJson::Str(s)) = map.get(key) {
                    if key == "law_module" && !s.is_empty() {
                        return Some(s.clone());
                    }
                    if let Some(m) = extract_module_prefix(s) {
                        return Some(m.to_owned());
                    }
                }
            }
        }
    }
    let mut modules: BTreeSet<String> = BTreeSet::new();
    for (_kind, q) in ir.collect_law_declarations() {
        if let Some(m) = extract_module_prefix(&q) {
            modules.insert(m.to_owned());
        }
    }
    modules.into_iter().next()
}

fn resolve_next_actions_handles(
    command: &str,
    handle: &str,
    law_module: Option<&str>,
    actions: Vec<NextAction>,
) -> Vec<NextAction> {
    actions
        .into_iter()
        .map(|act| match act {
            NextAction::RunCommand {
                command: cmd,
                reason,
            } => {
                let mut resolved = cmd.replace("<handle>", handle);
                if let Some(m) = law_module {
                    resolved = resolved.replace("<MOD>", m);
                }
                if command != "plan-obs"
                    && (resolved == "archsig plan-obs"
                        || resolved.starts_with("archsig plan-obs --snapshot "))
                {
                    resolved = format!("archsig plan-obs --from {handle}");
                }
                NextAction::RunCommand {
                    command: resolved,
                    reason,
                }
            }
            NextAction::RunTla {
                command: cmd,
                reason,
            } => {
                let mut resolved = cmd.replace("<handle>", handle);
                if let Some(m) = law_module {
                    resolved = resolved.replace("<MOD>", m);
                }
                NextAction::RunTla {
                    command: resolved,
                    reason,
                }
            }
            other => other,
        })
        .collect()
}

/// 統一出力封筒 + `EvidenceDoc` を構築・検証し、ハンドルストアと第 1 段キャッシュへ保存する。
pub fn finalize_compute_outcome(
    ctx: &CompileCtx<'_>,
    cache_key: Option<&CommandCacheKey>,
    args: ComputeOutcomeArgs<'_>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let handle = compute_outcome_handle(ctx, args.command, args.canonical_args);
    let explicit_next_actions = !args.next_actions.is_empty();
    let raw_next_actions = if args.verdict == Verdict::Undetermined && args.next_actions.is_empty()
    {
        let inferred_code = args
            .findings
            .iter()
            .find_map(|f| match f.code {
                FindingCode::Undetermined(c) => Some(c),
                _ => None,
            })
            .unwrap_or(UndeterminedCode::ApplicabilityConditionNotMet);
        if inferred_code == UndeterminedCode::ResourceLimitExceeded {
            let lim_finding = args
                .findings
                .iter()
                .find(|f| f.code == UndeterminedCode::ResourceLimitExceeded.as_str())
                .or_else(|| args.findings.first());
            if let Some(f) = lim_finding
                && let WireJson::Obj(m) = &f.detail
                && let (
                    Some(WireJson::Str(lname)),
                    Some(WireJson::Nat(cur)),
                    Some(WireJson::Nat(obs)),
                ) = (m.get("limit_name"), m.get("limit"), m.get("observed"))
            {
                vec![build_adjust_limit_action(lname, *cur, *obs)]
            } else {
                let detail_text = match lim_finding {
                    Some(f) if !f.title.is_empty() => f.title.as_str(),
                    _ => args.summary.as_str(),
                };
                default_next_actions_for_undetermined(inferred_code, detail_text)
            }
        } else {
            let detail_text = match args.findings.first() {
                Some(f) if !f.title.is_empty() => f.title.as_str(),
                _ => args.summary.as_str(),
            };
            default_next_actions_for_undetermined(inferred_code, detail_text)
        }
    } else if args.command == "verify"
        && args.verdict == Verdict::Refuted
        && args.next_actions.is_empty()
    {
        let mut acts = vec![NextAction::RunCommand {
            command: format!("archsig explain {handle}"),
            reason: "inspect counterexample and violation details".to_owned(),
        }];
        let target_lm = infer_law_module_for_next_actions(ctx.ir, &args.inputs_doc, &args.findings);
        if let Some(ch_qname) = ctx
            .ir
            .change_model
            .changes
            .values()
            .find(|c| target_lm.as_deref().is_none_or(|lm| c.module == lm))
            .map(|c| c.qname.clone())
        {
            acts.push(NextAction::RunCommand {
                command: format!("archsig solve --change {ch_qname}"),
                reason: "synthesize a concrete repair patch for the violated invariant(s)"
                    .to_owned(),
            });
        }
        acts
    } else if args.command == "solve"
        && args.verdict == Verdict::Established
        && args.next_actions.is_empty()
        && args.candidates.first().is_some_and(|c| {
            c.kind != "pareto_point"
                && matches!(&c.payload, WireJson::Obj(m) if matches!(m.get("assignments"), Some(WireJson::Arr(_))))
        })
    {
        vec![
            NextAction::RunCommand {
                command: format!("archsig verify --on {handle}#0"),
                reason: "re-verify the synthesized concrete patch against all invariants"
                    .to_owned(),
            },
            NextAction::RunCommand {
                command: format!("archsig record --on {handle}#0"),
                reason: "materialize the synthesized concrete patch as a proposed snapshot"
                    .to_owned(),
            },
        ]
    } else {
        args.next_actions
    };
    let law_module = infer_law_module_for_next_actions(ctx.ir, &args.inputs_doc, &args.findings);
    let has_ops = ctx
        .ir
        .operation_system
        .operations
        .values()
        .any(|op| law_module.as_deref().is_none_or(|lm| op.module == lm));
    let tla_applicable = has_ops
        && (explicit_next_actions || is_tla_export_applicable_in_ir(ctx.ir, law_module.as_deref()));
    let mut filtered_next_actions: Vec<NextAction> = raw_next_actions
        .into_iter()
        .filter(|act| tla_applicable || !matches!(act, NextAction::RunTla { .. }))
        .collect();
    if args.verdict == Verdict::Undetermined && filtered_next_actions.is_empty() {
        filtered_next_actions.push(NextAction::AskHuman {
            gate: archsig_ir::HumanGate::ReviewConstraintsOrScope,
            options: vec![
                "strengthen_law_linearly".to_owned(),
                "change_coeff_ring".to_owned(),
            ],
            reason: args.summary.clone(),
        });
    }
    let next_actions = resolve_next_actions_handles(
        args.command,
        &handle,
        law_module.as_deref(),
        filtered_next_actions,
    );

    finalize_and_persist_outcome(FinalizeOutcomeArgs {
        handle,
        display_command: args.command,
        ir_digest: &ctx.ir.ir_digest,
        ir: Some(ctx.ir),
        state_dir: ctx.state_dir,
        cache_key,
        no_cache: ctx.no_cache,
        no_fsync: ctx.no_fsync,
        verdict: args.verdict,
        interrupt_kind: args.interrupt_kind,
        summary: args.summary,
        findings: args.findings,
        candidates: args.candidates,
        missing_slots: args.missing_slots,
        next_actions,
        scope_kind: args.scope_kind,
        backends_used: args.backends_used,
        source_freshness: ctx.source_freshness,
        applicability_satisfied: args.applicability_satisfied,
        bounded: args.bounded,
        vacuously_true_empty_fiber: args.vacuously_true_empty_fiber,
        reevaluation_verified: args.reevaluation_verified,
        caveat: args.caveat,
        applicability_checks: args.applicability_checks,
        certificates: args.certificates,
        reevaluation_doc: args.reevaluation_doc,
        inputs_doc: args.inputs_doc,
    })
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
    let handle = compute_outcome_handle(ctx, command, canonical_args);
    finalize_interrupted_outcome(InterruptedOutcomeArgs {
        handle,
        display_command: command,
        ir_digest: &ctx.ir.ir_digest,
        state_dir: ctx.state_dir,
        no_fsync: ctx.no_fsync,
        source_freshness: ctx.source_freshness,
        scope_kind: ProofScopeKind::ExactAlgebraicModel,
        backends_used,
        signal,
        summary: detail,
        inputs_doc,
    })
}

/// `finalize_undetermined_outcome` への入力パラメータ。
pub struct UndeterminedOutcomeArgs<'a> {
    pub command: &'a str,
    pub canonical_args: &'a str,
    pub code: UndeterminedCode,
    pub detail: String,
    pub backends_used: Vec<BackendKind>,
    pub scope_kind: ProofScopeKind,
    pub vacuously_true_empty_fiber: bool,
    pub missing_slots: Vec<MissingSlot>,
    pub next_actions: Vec<NextAction>,
    pub inputs_doc: WireJson,
    pub limit_info: Option<ResourceLimitInfo>,
}

/// `finalize_shigure_undetermined` への入力パラメータ。
pub(crate) struct ShigureUndetArgs<'a> {
    pub command: &'a str,
    pub canonical_args: &'a str,
    pub cache_key: Option<&'a CommandCacheKey>,
    pub snap_id: Option<&'a str>,
    pub backends_used: Vec<BackendKind>,
    pub scope_kind: ProofScopeKind,
    pub extra_missing_slots: Vec<MissingSlot>,
    pub extra_next_actions: Vec<NextAction>,
    pub inputs_doc: WireJson,
}

/// SHIGURE の `SilenceReason` を `Undetermined` 封筒へ共通変換する（`UnobservedDependency` / `GuardedOperationRequiresModelCheck` / `ResourceLimitExceeded` 構造化）。
pub(crate) fn finalize_shigure_undetermined(
    ctx: &CompileCtx<'_>,
    args: ShigureUndetArgs<'_>,
    reason: &SilenceReason,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let limit_info = silence_reason_limit_info(reason);
    let (code, detail, mut acts) = map_silence_reason(reason);
    let raw_slots = silence_reason_unobserved_slots(reason);
    let mut missing_slots = args.extra_missing_slots;
    if !raw_slots.is_empty() {
        let keys = raw_slots_to_keys(args.snap_id, raw_slots);
        let default_snap = args
            .snap_id
            .or_else(|| keys.iter().next().map(|k| k.snapshot.as_str()))
            .unwrap_or("");
        for slot in slot_keys_to_missing_slots(ctx.ir, default_snap, &keys) {
            if !missing_slots.iter().any(|existing| {
                existing.snapshot == slot.snapshot
                    && existing.subject == slot.subject
                    && existing.field == slot.field
            }) {
                missing_slots.push(slot);
            }
        }
    }
    if code == UndeterminedCode::UnobservedDependency && !missing_slots.is_empty() {
        acts.clear();
    } else if acts.is_empty() {
        acts = args.extra_next_actions;
    }
    let uargs = UndeterminedOutcomeArgs {
        command: args.command,
        canonical_args: args.canonical_args,
        code,
        detail,
        backends_used: args.backends_used,
        scope_kind: args.scope_kind,
        vacuously_true_empty_fiber: false,
        missing_slots,
        next_actions: acts,
        inputs_doc: args.inputs_doc,
        limit_info,
    };
    if code == UndeterminedCode::GuardedOperationRequiresModelCheck {
        let guarded_ops = silence_reason_guarded_operations(reason).to_vec();
        return finalize_guarded_undetermined_outcome(
            ctx,
            args.cache_key,
            uargs,
            guarded_ops,
            args.snap_id,
        );
    }
    finalize_undetermined_outcome(ctx, args.cache_key, uargs)
}

/// ガード付き操作の `Verdict::Undetermined` 確定ヘルパ（`guarded_operations` に実 `op.qname` 列を格納する）。
pub fn finalize_guarded_undetermined_outcome(
    ctx: &CompileCtx<'_>,
    cache_key: Option<&CommandCacheKey>,
    args: UndeterminedOutcomeArgs<'_>,
    guarded_operations: Vec<String>,
    snapshot: Option<&str>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let ops = if guarded_operations.is_empty() {
        collect_ir_guarded_operations(ctx.ir)
    } else {
        guarded_operations
    };
    let eff_actions = if !args.next_actions.is_empty() {
        args.next_actions
    } else {
        default_next_actions_for_undetermined(args.code, &args.detail)
    };
    let finding = make_guarded_undetermined_finding(
        format!("{}.undetermined.0", args.command),
        format!("{}: undetermined ({})", args.command, args.code.as_str()),
        args.detail.clone(),
        ops,
        snapshot,
    );
    finalize_compute_outcome(
        ctx,
        cache_key,
        ComputeOutcomeArgs {
            command: args.command,
            canonical_args: args.canonical_args,
            verdict: Verdict::Undetermined,
            interrupt_kind: None,
            summary: format!(
                "{}: undetermined ({}): {}",
                args.command,
                args.code.as_str(),
                args.detail
            ),
            findings: vec![finding],
            candidates: Vec::new(),
            missing_slots: args.missing_slots,
            next_actions: eff_actions,
            scope_kind: args.scope_kind,
            backends_used: args.backends_used,
            applicability_satisfied: false,
            bounded: false,
            vacuously_true_empty_fiber: args.vacuously_true_empty_fiber,
            reevaluation_verified: false,
            caveat: "undetermined; inspect next_actions or undetermined_code".to_owned(),
            applicability_checks: vec![ApplicabilityCheck {
                name: args.code.as_str().to_owned(),
                passed: false,
                detail: args.detail,
            }],
            certificates: BTreeMap::new(),
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
            inputs_doc: args.inputs_doc,
        },
    )
}

/// 共通の `Verdict::Undetermined` 確定ヘルパ。
pub fn finalize_undetermined_outcome(
    ctx: &CompileCtx<'_>,
    cache_key: Option<&CommandCacheKey>,
    args: UndeterminedOutcomeArgs<'_>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    if args.code == UndeterminedCode::GuardedOperationRequiresModelCheck {
        return finalize_guarded_undetermined_outcome(ctx, cache_key, args, Vec::new(), None);
    }
    let finding = if args.code == UndeterminedCode::ResourceLimitExceeded
        && let Some(info) = &args.limit_info
    {
        make_resource_limit_finding(
            format!("{}.undetermined.0", args.command),
            format!("{}: undetermined ({})", args.command, args.code.as_str()),
            args.detail.clone(),
            info,
        )
    } else {
        make_undetermined_finding(
            format!("{}.undetermined.0", args.command),
            args.code,
            format!("{}: undetermined ({})", args.command, args.code.as_str()),
            args.detail.clone(),
            &args.missing_slots,
        )
    };
    let eff_actions = if !args.next_actions.is_empty() {
        args.next_actions
    } else if args.code == UndeterminedCode::ResourceLimitExceeded
        && let Some(info) = &args.limit_info
    {
        vec![build_adjust_limit_action(
            &info.limit_name,
            info.limit,
            info.observed,
        )]
    } else if args.code == UndeterminedCode::UnobservedDependency && !args.missing_slots.is_empty()
    {
        args.missing_slots
            .iter()
            .map(|s| NextAction::RecordObservation {
                snapshot: s.snapshot.clone(),
                subject: s.subject.clone(),
                field: s.field.clone(),
                suggested_locations: s.suggested_locations.clone(),
                reason: format!("observe missing slot `{}.{}`", s.subject, s.field),
            })
            .collect()
    } else {
        default_next_actions_for_undetermined(args.code, &args.detail)
    };
    finalize_compute_outcome(
        ctx,
        cache_key,
        ComputeOutcomeArgs {
            command: args.command,
            canonical_args: args.canonical_args,
            verdict: Verdict::Undetermined,
            interrupt_kind: None,
            summary: format!(
                "{}: undetermined ({}): {}",
                args.command,
                args.code.as_str(),
                args.detail
            ),
            findings: vec![finding],
            candidates: Vec::new(),
            missing_slots: args.missing_slots,
            next_actions: eff_actions,
            scope_kind: args.scope_kind,
            backends_used: args.backends_used,
            applicability_satisfied: false,
            bounded: false,
            vacuously_true_empty_fiber: args.vacuously_true_empty_fiber,
            reevaluation_verified: false,
            caveat: "undetermined; inspect next_actions or undetermined_code".to_owned(),
            applicability_checks: vec![ApplicabilityCheck {
                name: args.code.as_str().to_owned(),
                passed: false,
                detail: args.detail,
            }],
            certificates: BTreeMap::new(),
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
            inputs_doc: args.inputs_doc,
        },
    )
}

pub fn eval_err_to_ir(e: EvalError) -> IrError {
    match e {
        EvalError::AmbiguousDefaultSnapshot(m) => IrError::usage("ambiguous_default_snapshot", m),
        EvalError::Usage(m) => IrError::usage("usage_error", m),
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
            let subj = snap.and_then(|s| s.subjects.get(&k.subject)).or_else(|| {
                ir.object_model
                    .snapshots
                    .get(&k.snapshot)
                    .and_then(|s| s.subjects.get(&k.subject))
            });
            let locs = subj
                .and_then(|s| provenance_to_location(&s.provenance))
                .into_iter()
                .collect();
            MissingSlot {
                snapshot: k.snapshot.clone(),
                subject: k.subject.clone(),
                field: k.display_field(),
                field_type: slot_key_to_ir_type(ir, k),
                suggested_locations: locs,
            }
        })
        .collect()
}

pub(crate) struct EvalErrorHandleArgs<'a> {
    pub command: &'a str,
    pub canonical_args: &'a str,
    pub cache_key: Option<&'a CommandCacheKey>,
    pub snap_id: Option<&'a str>,
    pub backends_used: Vec<BackendKind>,
    pub inputs_doc: WireJson,
}

/// `EvalError` の種別に応じ、協調中断（124/130/143）・判定不能（exit 2）・異常エラー（64/65）を振り分ける。
pub(crate) fn handle_eval_error(
    ctx: &CompileCtx<'_>,
    args: EvalErrorHandleArgs<'_>,
    err: EvalError,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    match err {
        EvalError::Interrupted { signal, detail } => finalize_interrupted(
            ctx,
            args.command,
            args.canonical_args,
            signal,
            detail,
            args.backends_used,
            args.inputs_doc,
        ),
        EvalError::Undetermined {
            code,
            missing_slots,
            detail,
            limit_info,
            guarded_operations,
        } => {
            let snap_ref = args
                .snap_id
                .or_else(|| missing_slots.iter().next().map(|k| k.snapshot.as_str()));
            let slots = snap_ref.map_or_else(Vec::new, |sid| {
                slot_keys_to_missing_slots(ctx.ir, sid, &missing_slots)
            });
            if code == UndeterminedCode::GuardedOperationRequiresModelCheck {
                return finalize_guarded_undetermined_outcome(
                    ctx,
                    args.cache_key,
                    UndeterminedOutcomeArgs {
                        command: args.command,
                        canonical_args: args.canonical_args,
                        code,
                        detail,
                        backends_used: args.backends_used,
                        scope_kind: ProofScopeKind::ExactAlgebraicModel,
                        vacuously_true_empty_fiber: false,
                        missing_slots: slots,
                        next_actions: Vec::new(),
                        inputs_doc: args.inputs_doc,
                        limit_info: None,
                    },
                    guarded_operations,
                    args.snap_id,
                );
            }
            let actions = if let Some(info) = &limit_info {
                vec![build_adjust_limit_action(
                    &info.limit_name,
                    info.limit,
                    info.observed,
                )]
            } else {
                Vec::new()
            };
            finalize_undetermined_outcome(
                ctx,
                args.cache_key,
                UndeterminedOutcomeArgs {
                    command: args.command,
                    canonical_args: args.canonical_args,
                    code,
                    detail,
                    backends_used: args.backends_used,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    vacuously_true_empty_fiber: code == UndeterminedCode::EmptyInterpretationFiber,
                    missing_slots: slots,
                    next_actions: actions,
                    inputs_doc: args.inputs_doc,
                    limit_info,
                },
            )
        }
        other => Err(eval_err_to_ir(other)),
    }
}

/// 指定された `--law-module <MOD>` が統一 IR 内に実在する Law モジュールであることを検証する（PRD C7）。
pub(crate) fn validate_law_module_exists(ir: &UnifiedIr, module: &str) -> IrResult<()> {
    let exists = ir
        .constraint_system
        .invariants
        .values()
        .any(|d| d.module == module)
        || ir
            .operation_system
            .operations
            .values()
            .any(|d| d.module == module)
        || ir.change_model.changes.values().any(|d| d.module == module)
        || ir
            .visibility_cover
            .views
            .values()
            .any(|d| d.module == module)
        || ir
            .visibility_cover
            .exposes
            .values()
            .any(|d| d.module == module)
        || ir
            .correspondence_model
            .correspondences
            .values()
            .any(|d| d.module == module)
        || ir
            .correspondence_model
            .migrations
            .values()
            .any(|d| d.module == module);
    if !exists {
        return Err(IrError::usage(
            "unknown_law_module",
            format!("unknown law module `{module}`"),
        ));
    }
    Ok(())
}

/// `--law-module <MOD>` 指定時の対象 `invariant` 群を解決・検証する（未指定時は同モジュールの `required` のみ）。
pub(crate) fn resolve_law_module_targets(
    ir: &UnifiedIr,
    law_module: &str,
    explicit_targets: &[String],
) -> IrResult<Vec<String>> {
    if explicit_targets.is_empty() {
        return Ok(ir
            .constraint_system
            .invariants
            .values()
            .filter(|i| i.role == archsig_ir::InvariantRole::Required && i.module == law_module)
            .map(|i| i.qname.clone())
            .collect());
    }
    let mut out = Vec::with_capacity(explicit_targets.len());
    let mut seen = BTreeSet::new();
    for raw in explicit_targets {
        let inv = if !raw.contains('.') {
            let qualified = format!("{law_module}.{raw}");
            if let Some(found) = ir.constraint_system.invariants.get(&qualified) {
                found
            } else {
                archsig_eval::resolve_invariant(ir, raw).map_err(eval_err_to_ir)?
            }
        } else {
            archsig_eval::resolve_invariant(ir, raw).map_err(eval_err_to_ir)?
        };
        if inv.module != law_module {
            return Err(IrError::usage(
                "target_law_module_mismatch",
                format!(
                    "target invariant `{}` belongs to law module `{}`, not `{law_module}`",
                    inv.qname, inv.module
                ),
            ));
        }
        if seen.insert(inv.qname.clone()) {
            out.push(inv.qname.clone());
        }
    }
    Ok(out)
}

/// `diff --impact` ハンドルから検証済みで抽出した影響範囲データ（`verify --from-diff` / `plan-obs --test-cases --from-diff` 共通ゲート）。
pub(crate) struct LoadedDiffImpact {
    pub handle: String,
    pub affected_law_decls: BTreeSet<String>,
    pub unmodeled_paths: Vec<String>,
    pub matched_anchors: Vec<String>,
}

/// `--from-diff <diff-handle>` を検証し、`invalidation_cone` の必須フィールドを厳格抽出する。
/// `wrong_kind_is_usage` が `true` の場合は非 `diff --impact` ハンドルを `usage`（exit 64）、
/// `false` の場合は `invalid`（exit 65）として返す。
pub(crate) fn load_and_validate_diff_handle(
    state_dir: &Path,
    raw_diff_href: &str,
    live_ir_digest: &str,
    wrong_kind_is_usage: bool,
) -> IrResult<LoadedDiffImpact> {
    let href = archsig_ir::HandleRef::parse(raw_diff_href)?;
    if href.candidate_index.is_some() {
        return Err(IrError::usage(
            "invalid_diff_handle",
            format!("`--from-diff` expects a diff handle without `#idx`, got `{raw_diff_href}`"),
        ));
    }
    let (stored, cone_opt, _) = archsig_ir::store::load_handle_certificate_fields_verified(
        state_dir,
        &href.handle,
        "invalidation_cone",
        &["affected_law_decls", "unmodeled_paths", "matched_anchors"],
    )?;
    let make_kind_err = |msg: String| {
        if wrong_kind_is_usage {
            IrError::usage("invalid_diff_handle", msg)
        } else {
            IrError::invalid("invalid_diff_handle", msg)
        }
    };
    if stored.command != "diff" {
        return Err(make_kind_err(format!(
            "`--from-diff` handle `{}` came from `{}`, expected `diff --impact`",
            stored.handle, stored.command
        )));
    }
    if stored.ir_digest != live_ir_digest {
        return Err(IrError::invalid(
            "stale_diff_handle",
            format!(
                "diff handle `{}` was computed on ir_digest `{}` which does not match current workspace ir_digest `{live_ir_digest}`; re-run `archsig diff --impact` first",
                stored.handle, stored.ir_digest
            ),
        ));
    }
    let Some(cone_val) = cone_opt.as_ref() else {
        return Err(make_kind_err(format!(
            "diff handle `{}` does not contain `invalidation_cone` (must be produced by `archsig diff --impact`)",
            stored.handle
        )));
    };
    let cone = cone_val.as_obj("diff.invalidation_cone")?;
    let affected_raw = cone
        .get("affected_law_decls")
        .ok_or_else(|| {
            IrError::invalid(
                "invalid_diff_handle",
                format!(
                    "diff handle `{}` is missing `invalidation_cone.affected_law_decls`",
                    stored.handle
                ),
            )
        })?
        .as_arr("diff.affected_law_decls")?;
    let mut affected_law_decls = BTreeSet::new();
    for item in affected_raw {
        affected_law_decls.insert(item.as_str("diff.affected_law_decls[]")?.to_owned());
    }
    let mut unmodeled_paths = Vec::new();
    if let Some(up_raw) = cone.get("unmodeled_paths") {
        for item in up_raw.as_arr("diff.unmodeled_paths")? {
            unmodeled_paths.push(item.as_str("diff.unmodeled_paths[]")?.to_owned());
        }
    }
    let mut matched_anchors = Vec::new();
    if let Some(ma_raw) = cone.get("matched_anchors") {
        for item in ma_raw.as_arr("diff.matched_anchors")? {
            matched_anchors.push(item.as_str("diff.matched_anchors[]")?.to_owned());
        }
    }
    Ok(LoadedDiffImpact {
        handle: stored.handle,
        affected_law_decls,
        unmodeled_paths,
        matched_anchors,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use archsig_lang::check::check_bundle;
    use archsig_lang::parser::{
        archmap::parse_archmap_file, law::parse_law_file, schema::parse_schema_file,
        workspace::parse_workspace_file,
    };
    use archsig_lang::span::SourceFile;

    #[test]
    fn undetermined_codes_all_have_next_actions_and_exit_2_envelopes() {
        let ws = "workspace T {\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n}\n"
            .to_owned();
        let f0 = SourceFile::new(0, "archsig.workspace".to_owned(), ws);
        let f1 = SourceFile::new(
            1,
            "a.atoms".to_owned(),
            "schema S version 1 { entity E \"e\" { a: Z \"a\"; m: Map<Bool, Z> \"m\"; } }\n"
                .to_owned(),
        );
        let f2 = SourceFile::new(
            2,
            "a.law".to_owned(),
            "law L using S { invariant required ok(x: E) { x.a == 0 } }\n".to_owned(),
        );
        let f3 = SourceFile::new(
            3,
            "a.archmap".to_owned(),
            "archmap M using S {\n  origin o1 observed via static_analysis @ \"a.rs:1\";\n  snapshot s1 by o1 { subject e1: E { a = 0; } }\n}\n"
                .to_owned(),
        );
        let bundle = check_bundle(
            vec![f0.clone(), f1.clone(), f2.clone(), f3.clone()],
            &parse_workspace_file(&f0).unwrap(),
            &[parse_schema_file(&f1).unwrap()],
            &[parse_law_file(&f2).unwrap()],
            &[parse_archmap_file(&f3).unwrap()],
            None,
        )
        .unwrap();
        let base_ir = archsig_ir::lower_bundle(&bundle, None).unwrap();
        let ctl = Control::unlimited();
        let base_ctx = CompileCtx {
            ir: &base_ir,
            state_dir: None,
            control: &ctl,
            no_cache: true,
            no_fsync: false,
            source_freshness: SourceFreshness::Fresh,
        };
        for code in UndeterminedCode::ALL {
            let acts = default_next_actions_for_undetermined(code, "test_detail");
            assert!(
                !acts.is_empty(),
                "missing NextAction for UndeterminedCode `{}`",
                code.as_str()
            );
            let (env, _) = finalize_undetermined_outcome(
                &base_ctx,
                None,
                UndeterminedOutcomeArgs {
                    command: "triage",
                    canonical_args: &format!("{{\"code\":\"{}\"}}", code.as_str()),
                    code,
                    detail: "synthetic check".to_owned(),
                    backends_used: vec![BackendKind::Multisource],
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    vacuously_true_empty_fiber: code == UndeterminedCode::EmptyInterpretationFiber,
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc: WireJson::obj([("code", WireJson::Str(code.as_str().to_owned()))]),
                    limit_info: None,
                },
            )
            .unwrap();
            assert_eq!(env.exit_code, 2);
            assert!(env.findings.iter().any(|f| f.code == code.as_str()));
            assert!(!env.next_actions.is_empty());
        }

        let vis_acts =
            default_next_actions_for_undetermined(UndeterminedCode::VisibilityInsufficient, "gap");
        assert!(vis_acts.iter().any(|a| matches!(
            a,
            NextAction::RunCommand { command, .. } if command == "archsig compose --visibility"
        )));
        let snf_acts = default_next_actions_for_undetermined(
            UndeterminedCode::OperatorRevisionReuseRejected,
            "snf",
        );
        assert!(snf_acts.iter().any(|a| matches!(
            a,
            NextAction::RunCommand { command, .. } if command == "archsig diff <base> <current>"
        )));

        // ResourceLimitExceeded かつ next_actions 空のとき、generic title でも f.detail["limit_name"] から AdjustLimit を復元する
        let (lim_env, _) = finalize_compute_outcome(
            &base_ctx,
            None,
            ComputeOutcomeArgs {
                command: "solve",
                canonical_args: "{\"test\":\"lim_fallback\"}",
                verdict: Verdict::Undetermined,
                interrupt_kind: None,
                summary: "generic limit exceeded".to_owned(),
                findings: vec![Finding {
                    id: "f_lim_test".to_owned(),
                    kind: archsig_ir::FindingKind::UndeterminedReason,
                    severity: archsig_ir::Severity::Blocking,
                    code: FindingCode::Undetermined(UndeterminedCode::ResourceLimitExceeded),
                    title: "generic limit reached without key name".to_owned(),
                    detail: WireJson::obj([
                        (
                            "code",
                            WireJson::Str(
                                UndeterminedCode::ResourceLimitExceeded.as_str().to_owned(),
                            ),
                        ),
                        ("detail", WireJson::Str("generic limit reached".to_owned())),
                        (
                            "limit_name",
                            WireJson::Str("max_buchberger_pairs".to_owned()),
                        ),
                        ("limit", WireJson::Nat(4096)),
                        ("observed", WireJson::Nat(4097)),
                    ]),
                    locations: Vec::new(),
                }],
                candidates: Vec::new(),
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                backends_used: vec![BackendKind::ShigureSolve],
                applicability_satisfied: false,
                bounded: false,
                vacuously_true_empty_fiber: false,
                reevaluation_verified: false,
                caveat: "test".to_owned(),
                applicability_checks: Vec::new(),
                certificates: BTreeMap::new(),
                reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
                inputs_doc: WireJson::obj([("test", WireJson::Str("lim".to_owned()))]),
            },
        )
        .unwrap();
        assert!(matches!(
            lim_env.next_actions.first(),
            Some(NextAction::AdjustLimit {
                limit_name,
                current: 4096,
                observed: 4097,
                ..
            }) if limit_name == "max_buchberger_pairs"
        ));

        let (unobs_env, _) = finalize_shigure_undetermined(
            &base_ctx,
            ShigureUndetArgs {
                command: "plan-obs",
                canonical_args: "{\"test\":\"shigure_unobs\"}",
                cache_key: None,
                snap_id: Some("s1"),
                backends_used: vec![BackendKind::HankelRealization],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                extra_missing_slots: Vec::new(),
                extra_next_actions: Vec::new(),
                inputs_doc: WireJson::obj([("test", WireJson::Str("unobs".to_owned()))]),
            },
            &SilenceReason::UnobservedDependency {
                slots: vec!["s1.e1.m[a.b]".to_owned()],
            },
        )
        .unwrap();
        let parsed_keys = raw_slots_to_keys(Some("s1"), ["s1.e1.m[a.b]"]);
        assert!(parsed_keys.contains(&SlotKey::with_map_key("s1", "e1", "m", "a.b")));
        assert!(
            unobs_env.missing_slots.iter().any(|m| m.snapshot == "s1"
                && m.subject == "e1"
                && m.field == "m[a.b]"
                && m.field_type == "Z"),
            "expected dotted map key with resolved field_type in missing_slots, got {:?}",
            unobs_env.missing_slots
        );
        let unobs_detail =
            archsig_ir::WireJsonExt::to_canonical_json_line(&unobs_env.findings[0].detail);
        assert!(
            unobs_detail.contains("\"missing_slots\""),
            "expected UnobservedDependency Finding.detail to contain missing_slots, got {unobs_detail}"
        );

        let (other_env, _) = finalize_shigure_undetermined(
            &base_ctx,
            ShigureUndetArgs {
                command: "plan-obs",
                canonical_args: "{\"test\":\"shigure_other\"}",
                cache_key: None,
                snap_id: Some("s0"),
                backends_used: vec![BackendKind::HankelRealization],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                extra_missing_slots: Vec::new(),
                extra_next_actions: Vec::new(),
                inputs_doc: WireJson::obj([("test", WireJson::Str("other".to_owned()))]),
            },
            &SilenceReason::UnboundedSearchOutOfScope {
                detail: "unbounded".to_owned(),
            },
        )
        .unwrap();
        let other_detail =
            archsig_ir::WireJsonExt::to_canonical_json_line(&other_env.findings[0].detail);
        assert!(
            !other_detail.contains("\"missing_slots\""),
            "expected non-UnobservedDependency Finding.detail to omit missing_slots, got {other_detail}"
        );

        let lim_err = poly_lower_err_to_eval_err(
            Some("s1"),
            crate::poly_lower::PolyLowerError::resource_limit(
                ResourceLimitInfo::new("max_bigint_bits", 16, 32),
                "overflow",
            ),
            UndeterminedCode::ApplicabilityConditionNotMet,
            "test_ctx",
        );
        assert!(matches!(
            lim_err,
            EvalError::Undetermined {
                code: UndeterminedCode::ResourceLimitExceeded,
                limit_info: Some(_),
                ..
            }
        ));
        let (cmp_env, _) = crate::compose::eval_err_to_compose_interrupted_or_ir(
            &base_ctx,
            "{\"test\":\"compose_undet\"}",
            vec![BackendKind::Diagnostics],
            WireJson::obj([("test", WireJson::Str("compose_undet".to_owned()))]),
            lim_err,
        )
        .expect("EvalError::Undetermined must yield exit 2 compose envelope, not IrError");
        assert_eq!(cmp_env.verdict, Verdict::Undetermined);
        assert_eq!(cmp_env.exit_code, 2);

        let unobs_err = poly_lower_err_to_eval_err(
            Some("s1"),
            crate::poly_lower::PolyLowerError::Unobserved(BTreeSet::from(["e1.m[a.b]".to_owned()])),
            UndeterminedCode::ApplicabilityConditionNotMet,
            "test_ctx",
        );
        assert!(matches!(
            unobs_err,
            EvalError::Undetermined {
                code: UndeterminedCode::UnobservedDependency,
                ref missing_slots,
                ..
            } if missing_slots.contains(&SlotKey::with_map_key("s1", "e1", "m", "a.b"))
        ));

        let ring_err = poly_lower_err_to_eval_err(
            Some("s1"),
            crate::poly_lower::PolyLowerError::UnsupportedCoeffDomain("bad ring".to_owned()),
            UndeterminedCode::ApplicabilityConditionNotMet,
            "test_ctx",
        );
        assert!(matches!(
            ring_err,
            EvalError::Undetermined {
                code: UndeterminedCode::UnsupportedCoeffRing,
                ..
            }
        ));
    }

    #[test]
    fn load_and_validate_diff_handle_rejects_candidate_index_suffix() {
        let err = load_and_validate_diff_handle(
            Path::new("/nonexistent"),
            "h_dif_0123456789ab#0",
            "sha256:0000",
            false,
        )
        .err()
        .expect("diff handle with #idx must be rejected");
        assert_eq!(err.code, "invalid_diff_handle");
    }
}
