//! SHIGURE `SilenceReason` / `UndeterminedCode` 統一変換および判定不能確定ヘルパ。

use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, finalize_compute_outcome, map_silence_reason,
};
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    ApplicabilityCheck, BackendKind, EvidenceDoc, Finding, HumanGate, IrResult, MissingSlot,
    NextAction, ProofScopeKind, ResponseEnvelope, UndeterminedCode, UnifiedIr, Verdict, WireJson,
};
use archsig_shigure::ir::result::SilenceReason;
use std::collections::BTreeMap;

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
        && let Some(n) = before_exceeds.split_whitespace().last().and_then(|tok| {
            tok.trim_matches(|c: char| !c.is_ascii_digit())
                .parse::<u64>()
                .ok()
        })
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

fn has_limit_key_token(detail: &str, key: &str) -> bool {
    let bytes = detail.as_bytes();
    for (idx, _) in detail.match_indices(key) {
        let before_ok = idx == 0 || {
            let b = bytes[idx - 1];
            !(b.is_ascii_alphanumeric() || b == b'_')
        };
        let after = idx + key.len();
        let after_ok = after >= bytes.len() || {
            let b = bytes[after];
            !(b.is_ascii_alphanumeric() || b == b'_')
        };
        if before_ok && after_ok {
            return true;
        }
    }
    false
}

/// `detail` 文字列から該当する `SHIGURE_LIMIT_KEYS` 50 項目のキー名と現在値・観測値を推定する。
pub(crate) fn detect_limit_from_detail(
    limits: &archsig_common::shigure_limits::ShigureLimitConfig,
    detail: &str,
) -> (&'static str, u64, u64) {
    let mut best: Option<&'static str> = None;
    for &key in archsig_common::shigure_limits::SHIGURE_LIMIT_KEYS {
        if has_limit_key_token(detail, key) && best.is_none_or(|b| key.len() > b.len()) {
            best = Some(key);
        }
    }
    let lname = if let Some(k) = best {
        k
    } else if detail.contains("bit length") {
        "max_bigint_bits"
    } else if detail.contains("polynomial term count") {
        "max_poly_terms"
    } else {
        "max_enum_points"
    };
    let cur = match limits.get(lname) {
        Some(v) => v,
        None => limits.max_enum_points as u64,
    };
    let obs = extract_observed_count_from_detail(detail, cur);
    (lname, cur, obs)
}

/// `Finding` が `resource_limit_exceeded` かつ `ir.limits` に基づく `limit_name`/`limit`/`observed` 補完が未適用または既定値のままなら補完する。
pub(crate) fn enrich_resource_limit_finding(ir: &UnifiedIr, finding: &mut Finding) {
    if finding.code != UndeterminedCode::ResourceLimitExceeded.as_str() {
        return;
    }
    let archsig_ir::json_wire::WireJson::Obj(ref mut map) = finding.detail else {
        return;
    };
    let detail_str = match map.get("detail") {
        Some(WireJson::Str(s)) => s.clone(),
        _ => String::new(),
    };
    let has_limit_name = map.contains_key("limit_name");
    let defaults = archsig_common::shigure_limits::ShigureLimitConfig::default();
    if !has_limit_name {
        let (lname, cur, obs) = detect_limit_from_detail(&ir.limits, &detail_str);
        map.insert("limit_name".to_owned(), WireJson::Str(lname.to_owned()));
        map.insert("limit".to_owned(), WireJson::Nat(cur));
        map.insert("observed".to_owned(), WireJson::Nat(obs));
        return;
    }
    let existing_name = map.get("limit_name").and_then(|v| match v {
        WireJson::Str(s) => Some(s.clone()),
        _ => None,
    });
    if let Some(lname) = existing_name
        && let Some(actual_cur) = ir.limits.get(&lname)
        && let Some(default_cur) = defaults.get(&lname)
        && actual_cur != default_cur
        && let Some(WireJson::Nat(recorded_cur)) = map.get("limit").cloned()
        && recorded_cur == default_cur
    {
        map.insert("limit".to_owned(), WireJson::Nat(actual_cur));
        if let Some(WireJson::Nat(recorded_obs)) = map.get("observed").cloned()
            && recorded_obs <= actual_cur
        {
            map.insert(
                "observed".to_owned(),
                WireJson::Nat(extract_observed_count_from_detail(&detail_str, actual_cur)),
            );
        }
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
    let (lname, cur, obs) = detect_limit_from_detail(&ir.limits, detail);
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
            command:
                "archsig tla export --law-module <MOD> --out .archsig/tla/run1 --create-parents"
                    .to_owned(),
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
                command:
                    "archsig tla export --law-module <MOD> --out .archsig/tla/run1 --create-parents"
                        .to_owned(),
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
                command:
                    "archsig tla export --law-module <MOD> --out .archsig/tla/run1 --create-parents"
                        .to_owned(),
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
            let defaults = archsig_common::shigure_limits::ShigureLimitConfig::default();
            let (lname, cur, obs) = detect_limit_from_detail(&defaults, detail);
            vec![build_adjust_limit_action(lname, cur, obs)]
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

/// 欠測スロット列から統一文字列表現 `"@snap/subj.field"` の一覧を作る。
pub(crate) fn missing_slot_labels(missing_slots: &[MissingSlot]) -> Vec<String> {
    missing_slots
        .iter()
        .map(|s| format!("@{}/{}.{}", s.snapshot, s.subject, s.field))
        .collect()
}

/// `detail` 文面からガード付き操作名リストを抽出する（`[a, b]` または `` `a` `` 形式に対応）。
fn extract_guarded_ops_from_detail(detail: &str) -> Vec<String> {
    let mut ops = Vec::new();
    for marker in ["guarded operations [", "guarded operation(s) ["] {
        if let Some((_, rest)) = detail.split_once(marker)
            && let Some((inside, _)) = rest.split_once(']')
        {
            for part in inside.split(',') {
                let trimmed = part.trim();
                if !trimmed.is_empty() {
                    ops.push(trimmed.to_owned());
                }
            }
        }
    }
    if ops.is_empty() {
        let mut rest = detail;
        while let Some((_, after_open)) = rest.split_once('`') {
            let Some((inside, after_close)) = after_open.split_once('`') else {
                break;
            };
            rest = after_close;
            for part in inside.split(',') {
                let trimmed = part.trim();
                if !trimmed.is_empty() && !matches!(trimmed, "when" | "operation" | "tla") {
                    ops.push(trimmed.to_owned());
                }
            }
        }
    }
    ops.sort();
    ops.dedup();
    ops
}

/// `UnifiedIr` に実在するガード付き操作の `op.qname` のみを受理して抽出し、一致なし時は IR 全件へフォールバックする。
fn extract_guarded_ops_from_detail_for_ir(ir: &UnifiedIr, detail: &str) -> Vec<String> {
    let raw = extract_guarded_ops_from_detail(detail);
    let mut matched = Vec::new();
    for cand in raw {
        if let Some(op) = ir.operation_system.operations.get(&cand)
            && op.is_guarded
        {
            matched.push(op.qname.clone());
            continue;
        }
        for op in ir.operation_system.operations.values() {
            if op.is_guarded && (op.name == cand || op.qname.ends_with(&format!(".{cand}"))) {
                matched.push(op.qname.clone());
            }
        }
    }
    matched.sort();
    matched.dedup();
    if matched.is_empty() {
        collect_ir_guarded_operations(ir)
    } else {
        matched
    }
}

fn collect_ir_guarded_operations(ir: &UnifiedIr) -> Vec<String> {
    let mut ops: Vec<String> = ir
        .operation_system
        .operations
        .values()
        .filter(|op| op.is_guarded)
        .map(|op| op.qname.clone())
        .collect();
    ops.sort();
    ops.dedup();
    ops
}

/// `SilenceReason` を `finding_detail` 統一スキーマへ変換する。
pub(crate) fn silence_reason_to_finding_detail(
    reason: &SilenceReason,
    missing_slots: &[MissingSlot],
) -> WireJson {
    let (code, detail, _) = map_silence_reason(reason);
    match reason {
        SilenceReason::UnobservedDependency { slots } => {
            let slot_strs = if !missing_slots.is_empty() {
                missing_slot_labels(missing_slots)
            } else {
                slots.clone()
            };
            archsig_ir::finding_detail::unobserved_dependency_detail(detail, slot_strs, &[])
        }
        SilenceReason::NonLinearRationalOrIntegerExistence { point_domain, .. } => {
            archsig_ir::finding_detail::undetermined_detail_with_extras(
                code,
                detail,
                &[("point_domain", point_domain.wire())],
            )
        }
        SilenceReason::ResourceLimitExceeded {
            limit_name,
            limit,
            observed,
            ..
        } => archsig_ir::finding_detail::undetermined_detail_with_extras(
            code,
            detail,
            &[
                ("limit_name", WireJson::Str(limit_name.clone())),
                ("limit", WireJson::Nat(*limit)),
                ("observed", WireJson::Nat(*observed)),
            ],
        ),
        SilenceReason::UnsupportedCoeffRing { domain, .. } => {
            archsig_ir::finding_detail::undetermined_detail_with_extras(
                code,
                detail,
                &[("coeff_domain", domain.wire())],
            )
        }
        SilenceReason::ApplicabilityConditionNotMet { condition, .. } => {
            if code == UndeterminedCode::GuardedOperationRequiresModelCheck {
                let ops = extract_guarded_ops_from_detail(&detail);
                archsig_ir::finding_detail::guarded_ops_detail(detail, ops, None)
            } else {
                archsig_ir::finding_detail::undetermined_detail_with_extras(
                    code,
                    detail,
                    &[("condition", WireJson::Str(condition.clone()))],
                )
            }
        }
        _ => archsig_ir::finding_detail::undetermined_detail(code, detail),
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
    let detail_json = match code {
        UndeterminedCode::UnobservedDependency => {
            archsig_ir::finding_detail::unobserved_dependency_detail(
                d,
                missing_slot_labels(missing_slots),
                &[],
            )
        }
        UndeterminedCode::GuardedOperationRequiresModelCheck => {
            let ops = extract_guarded_ops_from_detail(&d);
            archsig_ir::finding_detail::guarded_ops_detail(d, ops, None)
        }
        UndeterminedCode::ResourceLimitExceeded => {
            let defaults = archsig_common::shigure_limits::ShigureLimitConfig::default();
            let (lname, cur, obs) = detect_limit_from_detail(&defaults, &d);
            archsig_ir::finding_detail::undetermined_detail_with_extras(
                code,
                d,
                &[
                    ("limit_name", WireJson::Str(lname.to_owned())),
                    ("limit", WireJson::Nat(cur)),
                    ("observed", WireJson::Nat(obs)),
                ],
            )
        }
        _ => archsig_ir::finding_detail::undetermined_detail(code, d),
    };
    Finding {
        id: id.into(),
        kind: archsig_ir::FindingKind::UndeterminedReason,
        severity: archsig_ir::Severity::Blocking,
        code: code.as_str().to_owned(),
        title: title.into(),
        detail: detail_json,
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

/// ガード付き操作名リストを明示して `guarded_operation_requires_model_check` の `Finding` を構築する。
pub fn make_guarded_undetermined_finding(
    id: impl Into<String>,
    title: impl Into<String>,
    detail: impl Into<String>,
    mut guarded_operations: Vec<String>,
    snapshot: Option<&str>,
) -> Finding {
    guarded_operations.sort();
    guarded_operations.dedup();
    let d = detail.into();
    Finding {
        id: id.into(),
        kind: archsig_ir::FindingKind::UndeterminedReason,
        severity: archsig_ir::Severity::Blocking,
        code: UndeterminedCode::GuardedOperationRequiresModelCheck
            .as_str()
            .to_owned(),
        title: title.into(),
        detail: archsig_ir::finding_detail::guarded_ops_detail(d, guarded_operations, snapshot),
        locations: Vec::new(),
    }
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
        let extracted = extract_guarded_ops_from_detail_for_ir(ctx.ir, &args.detail);
        return finalize_guarded_undetermined_outcome(ctx, cache_key, args, extracted, None);
    }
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
