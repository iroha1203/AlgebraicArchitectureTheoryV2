//! SHIGURE 共通ブリッジ：計算資源上限・協調中断 `Control`・JSON 変換・封筒/証跡/キャッシュ確定。

use crate::poly_lower::provenance_to_source_ref;
use archsig_common::control::Control;
pub(crate) use archsig_eval::{
    EvalError, FieldObserveCosts, SlotKey, collect_field_observe_costs, slot_key_to_ir_type,
};
use archsig_ir::store::{
    CommandCacheKey, StoredHandle, compute_handle_id, load_cached_response, load_evidence,
    load_handle, save_cached_response, save_evidence_opts, save_handle_opts,
};
use archsig_ir::{
    ApplicabilityCheck, BackendKind, CandidateEntry, EvidenceDoc, Finding, HumanGate,
    InterruptKind, IrError, IrResult, MissingSlot, NextAction, ProofScope, ProofScopeKind,
    RESPONSE_FORMAT, RESPONSE_SEMANTICS, ResponseEnvelope, SourceFreshness, UndeterminedCode,
    UnifiedIr, Verdict, WireJson, WireJsonExt, provenance_to_location, resolve_exit_code,
};
use archsig_shigure::control::run_with_context;
use archsig_shigure::ir::provenance::{MathClause, Provenance};
use archsig_shigure::ir::result::{
    ApplicabilityCheck as ShApplicabilityCheck, SilenceReason, Verdict as ShVerdict,
};
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

pub const COMPILER_BACKEND_VERSION: &str = "archsig-0.6.0-b4";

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

/// SHIGURE の `SilenceReason` を `computations.md §3.1` 全 26 種 `UndeterminedCode` と `NextAction` へ写像する。
pub fn map_silence_reason(reason: &SilenceReason) -> (UndeterminedCode, String, Vec<NextAction>) {
    let code = UndeterminedCode::parse(reason.code())
        .unwrap_or(UndeterminedCode::ApplicabilityConditionNotMet);
    match reason {
        SilenceReason::UnobservedDependency { slots } => (
            code,
            format!("unobserved dependencies remain: {}", slots.join(", ")),
            vec![NextAction::RunCommand {
                command: "archsig plan-obs --from <handle>".to_owned(),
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
                    command: "archsig tla export --law-module <MOD> --out .archsig/tla/run1 --create-parents".to_owned(),
                    reason: "guarded operation requires bounded TLA+ model checking".to_owned(),
                });
                UndeterminedCode::GuardedOperationRequiresModelCheck
            } else {
                UndeterminedCode::ApplicabilityConditionNotMet
            };
            (eff_code, detail.clone(), acts)
        }
        other => {
            let detail = format!(
                "{} ({})",
                other.code(),
                other.to_json().to_canonical_json_line()
            );
            let acts = default_next_actions_for_undetermined(code, &detail);
            (code, detail, acts)
        }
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

/// 結果封筒生成前に確定するハンドル ID を計算する。
pub fn compute_outcome_handle(
    ctx: &CompileCtx<'_>,
    command: &str,
    canonical_args: &str,
) -> String {
    let limits_digest =
        archsig_lang::lock::digest_bytes(ctx.ir.limits.to_json().canonical().as_bytes());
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
    if stored.ir_digest != ctx.ir.ir_digest || ev.ir_digest != ctx.ir.ir_digest {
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
        save_handle_opts(
            sd,
            &StoredHandle {
                handle,
                command: cached_env.command.clone(),
                ir_digest: ctx.ir.ir_digest.clone(),
                envelope: cached_env.clone(),
            },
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

fn resolve_next_actions_handles(
    command: &str,
    handle: &str,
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
    let exit_code = resolve_exit_code(args.verdict, args.interrupt_kind)?;
    let evidence_ref = format!(".archsig/evidence/{handle}.json");
    let next_actions = resolve_next_actions_handles(args.command, &handle, args.next_actions);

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
        next_actions,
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
        save_evidence_opts(sd, &handle, &evidence, ctx.no_fsync)?;
        save_handle_opts(
            sd,
            &StoredHandle {
                handle,
                command: args.command.to_owned(),
                ir_digest: ctx.ir.ir_digest.clone(),
                envelope: envelope.clone(),
            },
            ctx.no_fsync,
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

fn extract_observed_count_from_detail(detail: &str, cur: u64) -> u64 {
    if let Some((before_exceeds, _)) = detail.split_once(" exceeds ")
        && let Some(n) = before_exceeds
            .split_whitespace()
            .last()
            .and_then(|tok| tok.trim_matches(|c: char| !c.is_ascii_digit()).parse::<u64>().ok())
        && n > cur
    {
        return n;
    }
    for (i, segment) in detail.split('`').enumerate() {
        if i % 2 == 1 {
            continue;
        }
        for tok in segment.split(|c: char| !c.is_ascii_digit()) {
            if let Ok(n) = tok.parse::<u64>()
                && n > cur
            {
                return n;
            }
        }
    }
    cur + 1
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
    let obs = extract_observed_count_from_detail(detail, cur);
    vec![build_adjust_limit_action(lname, cur, obs)]
}

/// 26 種の判定不能コードそれぞれに対して、具体的な回復・次手アクションを生成する。
pub fn default_next_actions_for_undetermined(
    code: UndeterminedCode,
    detail: &str,
) -> Vec<NextAction> {
    match code {
        UndeterminedCode::UnobservedDependency => vec![NextAction::RunCommand {
            command: "archsig plan-obs --from <handle>".to_owned(),
            reason: format!("collect missing observations via archsig plan-obs ({detail})"),
        }],
        UndeterminedCode::GuardedOperationRequiresModelCheck
        | UndeterminedCode::IntegerInequalityOutOfScope
        | UndeterminedCode::RationalChangeQuantification => vec![NextAction::RunTla {
            command: "archsig tla export --law-module <MOD> --out .archsig/tla/run1 --create-parents".to_owned(),
            reason: format!(
                "`{}` requires bounded TLA+ model checking ({detail})",
                code.as_str()
            ),
        }],
        UndeterminedCode::NonlinearPointExistenceOutOfScope
        | UndeterminedCode::ConstructibleStratificationOutOfScope
        | UndeterminedCode::FiniteEnumerationOutOfScope
        | UndeterminedCode::UniversalRingOutOfScope
        | UndeterminedCode::DiagnosticsStratificationOutOfScope
        | UndeterminedCode::UnsupportedCoeffRing
        | UndeterminedCode::QuotientIdealOutOfScope => vec![
            NextAction::RunTla {
                command: "archsig tla export --law-module <MOD> --out .archsig/tla/run1 --create-parents".to_owned(),
                reason: format!("bounded model-check fallback for `{}`", code.as_str()),
            },
            NextAction::AskHuman {
                gate: HumanGate::ReviewConstraintsOrScope,
                options: vec![
                    "run_bounded_tla".to_owned(),
                    "strengthen_law_linearly".to_owned(),
                    "change_coeff_ring".to_owned(),
                ],
                reason: detail.to_owned(),
            },
        ],
        UndeterminedCode::InfinitePresentationNotFinitelyReducible
        | UndeterminedCode::NonNoetherianInfinitePresentation
        | UndeterminedCode::SquareZeroConditionViolated
        | UndeterminedCode::SyzygyOutOfScope
        | UndeterminedCode::ArtinOrderOutOfScope
        | UndeterminedCode::UnsupportedCompletionClass => vec![NextAction::AskHuman {
            gate: HumanGate::ReviewConstraintsOrScope,
            options: vec![
                "provide_finite_presentation".to_owned(),
                "adjust_truncation_order".to_owned(),
            ],
            reason: detail.to_owned(),
        }],
        UndeterminedCode::OpenConditionInInteraction
        | UndeterminedCode::UnboundedSearchOutOfScope => vec![
            NextAction::RunTla {
                command: "archsig tla export --law-module <MOD> --out .archsig/tla/run1 --create-parents".to_owned(),
                reason: "bounded search / model check for open or unbounded scope".to_owned(),
            },
            NextAction::AskHuman {
                gate: HumanGate::ReviewConstraintsOrScope,
                options: vec![
                    "provide_bound_or_witness".to_owned(),
                    "review_open_condition".to_owned(),
                ],
                reason: detail.to_owned(),
            },
        ],
        UndeterminedCode::DisconnectedGraphOutOfScope => vec![NextAction::AskHuman {
            gate: HumanGate::ReviewConstraintsOrScope,
            options: vec![
                "add_connecting_map".to_owned(),
                "analyze_components_separately".to_owned(),
            ],
            reason: detail.to_owned(),
        }],
        UndeterminedCode::OperatorNotUniquelyDetermined => vec![
            NextAction::RunCommand {
                command: "archsig plan-obs --interpretation <id>".to_owned(),
                reason: "plan observations to separate candidate operators".to_owned(),
            },
            NextAction::AskHuman {
                gate: HumanGate::ChooseAmongSolutions,
                options: vec![
                    "pick_operator".to_owned(),
                    "add_disambiguating_law".to_owned(),
                ],
                reason: detail.to_owned(),
            },
        ],
        UndeterminedCode::OperatorRevisionReuseRejected => vec![NextAction::RunCommand {
            command: "archsig diff <base> <current>".to_owned(),
            reason: format!("recompute SNF without incompatible decomposition reuse ({detail})"),
        }],
        UndeterminedCode::EmptyInterpretationFiber => vec![
            NextAction::RunCommand {
                command: "archsig triage".to_owned(),
                reason: "diagnose conflicting laws/sources producing empty interpretation fiber"
                    .to_owned(),
            },
            NextAction::AskHuman {
                gate: HumanGate::ReviewConstraintsOrScope,
                options: vec![
                    "relax_incompatible_laws".to_owned(),
                    "inspect_triage_conflicts".to_owned(),
                ],
                reason: detail.to_owned(),
            },
        ],
        UndeterminedCode::VisibilityInsufficient => vec![
            NextAction::RunCommand {
                command: "archsig compose --visibility".to_owned(),
                reason: "run visibility check/composition to resolve interface visibility gap"
                    .to_owned(),
            },
            NextAction::AskHuman {
                gate: HumanGate::AdoptRequiredLaw,
                options: vec![
                    "expose_missing_field".to_owned(),
                    "record_observation".to_owned(),
                ],
                reason: detail.to_owned(),
            },
        ],
        UndeterminedCode::ResourceLimitExceeded => {
            vec![build_adjust_limit_action("max_enum_points", 256, 257)]
        }
        UndeterminedCode::ApplicabilityConditionNotMet => vec![NextAction::AskHuman {
            gate: HumanGate::ReviewConstraintsOrScope,
            options: vec![
                "review_applicability_conditions".to_owned(),
                "provide_missing_inputs".to_owned(),
            ],
            reason: detail.to_owned(),
        }],
    }
}

/// 判定不能理由用の統一 `Finding` を構築する。
pub fn make_undetermined_finding(
    id: impl Into<String>,
    code: UndeterminedCode,
    title: impl Into<String>,
    detail: impl Into<String>,
    missing_slots: &[MissingSlot],
) -> Finding {
    let d = detail.into();
    let mut pairs = vec![
        ("code", WireJson::Str(code.as_str().to_owned())),
        ("detail", WireJson::Str(d)),
    ];
    if !missing_slots.is_empty() {
        pairs.push((
            "missing_slots",
            WireJson::Arr(
                missing_slots
                    .iter()
                    .map(MissingSlot::to_wire_json)
                    .collect(),
            ),
        ));
    }
    Finding {
        id: id.into(),
        kind: archsig_ir::FindingKind::UndeterminedReason,
        severity: archsig_ir::Severity::Blocking,
        code: code.as_str().to_owned(),
        title: title.into(),
        detail: WireJson::obj(pairs),
        locations: missing_slots
            .iter()
            .flat_map(|s| s.suggested_locations.iter().cloned())
            .collect(),
    }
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
}

/// 共通の `Verdict::Undetermined` 確定ヘルパ。
pub fn finalize_undetermined_outcome(
    ctx: &CompileCtx<'_>,
    cache_key: Option<&CommandCacheKey>,
    args: UndeterminedOutcomeArgs<'_>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let eff_actions = if !args.next_actions.is_empty() {
        args.next_actions
    } else if args.code == UndeterminedCode::ResourceLimitExceeded {
        build_limit_actions_from_code(ctx.ir, args.code, &args.detail)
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
    let finding = make_undetermined_finding(
        format!("{}.undetermined.0", args.command),
        args.code,
        format!("{}: undetermined ({})", args.command, args.code.as_str()),
        args.detail.clone(),
        &args.missing_slots,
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
        } => {
            let snap_ref = args
                .snap_id
                .or_else(|| missing_slots.iter().next().map(|(s, _, _)| s.as_str()));
            let slots = snap_ref.map_or_else(Vec::new, |sid| {
                slot_keys_to_missing_slots(ctx.ir, sid, &missing_slots)
            });
            let actions = if code == UndeterminedCode::ResourceLimitExceeded {
                build_limit_actions_from_code(ctx.ir, code, &detail)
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
                },
            )
        }
        other => Err(eval_err_to_ir(other)),
    }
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
            "schema S version 1 { entity E \"e\" { a: Z \"a\"; } }\n".to_owned(),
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
                    vacuously_true_empty_fiber: code
                        == UndeterminedCode::EmptyInterpretationFiber,
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc: WireJson::obj([(
                        "code",
                        WireJson::Str(code.as_str().to_owned()),
                    )]),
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
    }
}
