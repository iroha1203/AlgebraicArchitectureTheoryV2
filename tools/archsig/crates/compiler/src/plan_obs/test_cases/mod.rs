//! Group B7・B8・B10: `plan-obs --test-cases`（Law からの境界値・同値分割・ガード分岐・
//! 最小単独違反ネガティブケース・最小遷移列・`--from-diff`・`--from-tla`）。
//!
//! すべての生成ケースは通常 Evaluator (`evaluate_invariants` / `eval_expr`) で独立検算し、
//! 無界・非線形・未観測で境界点が一意に構成できないケースは仮生成せず `omitted_cases[]` または
//! `Undetermined` (exit 2) として fail-closed に報告する。

mod boundary;
mod suite;
mod tla;

pub(crate) use boundary::collect_when_guard_fields;
pub(crate) use suite::{
    GuardEval, derive_law_test_suite, eval_operation_guard, evaluate_entity_invariants_for_subject,
};

use crate::plan_obs::PlanObsRequest;
use crate::plan_obs::goal::type_qname_matches;
use crate::plan_obs::interp_lower::resolve_entity_type_name;
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, EvalErrorHandleArgs, UndeterminedOutcomeArgs,
    finalize_compute_outcome, finalize_undetermined_outcome, handle_eval_error,
    slot_keys_to_missing_slots,
};
use archsig_eval::value_ops::format_ir_value;
use archsig_eval::{EvalVal, SlotKey, resolve_target_snapshot};
use archsig_ir::model::{FieldState, IrInvariant, IrOperation, IrSnapshot, IrValue};
use archsig_ir::overlay::{SnapshotOverlay, encode_ir_value};
use archsig_ir::provenance::provenance_to_location;
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, Finding, FindingCode, FindingKind, InvariantRole,
    IrError, IrResult, NextAction, ProofScopeKind, ResponseEnvelope, Severity, UndeterminedCode,
    Verdict, WireJson, resolve_named_decl,
};
use std::collections::{BTreeMap, BTreeSet};

use tla::run_test_cases_from_tla;
/// 構造化テスト設計ケース（テストフレームワーク非依存の Given / When / Then 仕様）。
#[derive(Clone, Debug)]
pub(crate) struct DerivedTestCase {
    pub id: String,
    pub category: String,
    pub law_decl: String,
    pub subject_id: Option<String>,
    pub given: BTreeMap<String, String>,
    pub given_overlay: BTreeMap<(String, String), IrValue>,
    pub when: String,
    pub then_expected_verdict: String,
    pub then_detail: String,
    pub violated_invariants: Vec<String>,
    pub observed_slots: Vec<String>,
    pub source_anchors: Vec<String>,
    pub evaluator_verified: bool,
}

impl DerivedTestCase {
    pub(crate) fn to_wire_json(&self) -> WireJson {
        let given_obj: BTreeMap<String, WireJson> = self
            .given
            .iter()
            .map(|(k, v)| (k.clone(), WireJson::Str(v.clone())))
            .collect();
        let assigns_arr: Vec<WireJson> = self
            .given_overlay
            .iter()
            .map(|((s, f), v)| {
                WireJson::obj([
                    ("subject", WireJson::Str(s.clone())),
                    ("field", WireJson::Str(f.clone())),
                    ("value", encode_ir_value(v)),
                ])
            })
            .collect();
        let mut pairs = vec![
            ("id", WireJson::Str(self.id.clone())),
            ("category", WireJson::Str(self.category.clone())),
            ("law_decl", WireJson::Str(self.law_decl.clone())),
            ("given", WireJson::Obj(given_obj.into())),
            ("when", WireJson::Str(self.when.clone())),
            (
                "then",
                WireJson::obj([
                    (
                        "expected_verdict",
                        WireJson::Str(self.then_expected_verdict.clone()),
                    ),
                    ("detail", WireJson::Str(self.then_detail.clone())),
                    (
                        "violated_invariants",
                        WireJson::Arr(
                            self.violated_invariants
                                .iter()
                                .cloned()
                                .map(WireJson::Str)
                                .collect(),
                        ),
                    ),
                ]),
            ),
            (
                "observed_slots",
                WireJson::Arr(
                    self.observed_slots
                        .iter()
                        .cloned()
                        .map(WireJson::Str)
                        .collect(),
                ),
            ),
            (
                "source_anchors",
                WireJson::Arr(
                    self.source_anchors
                        .iter()
                        .cloned()
                        .map(WireJson::Str)
                        .collect(),
                ),
            ),
            (
                "evaluator_verified",
                WireJson::Bool(self.evaluator_verified),
            ),
        ];
        if let Some(sid) = &self.subject_id {
            pairs.push(("subject", WireJson::Str(sid.clone())));
        }
        if !assigns_arr.is_empty() {
            pairs.push(("given_assignments", WireJson::Arr(assigns_arr)));
        }
        WireJson::obj(pairs)
    }

    pub(crate) fn to_candidate_entry(&self, index: usize) -> CandidateEntry {
        let label = format!(
            "{} [{}] {} -> {}",
            self.id, self.category, self.law_decl, self.then_expected_verdict
        );
        CandidateEntry {
            index,
            kind: "test_case".to_owned(),
            label,
            cost: None,
            payload: self.to_wire_json(),
        }
    }
}

/// 未生成（無界・非線形・未観測・単独違反不能）ケースの正直な記録。
#[derive(Clone, Debug)]
pub(crate) struct OmittedTestCase {
    pub law_decl: String,
    pub category: String,
    pub reason_code: String,
    pub detail: String,
}

impl OmittedTestCase {
    pub(crate) fn to_wire_json(&self) -> WireJson {
        WireJson::obj([
            ("law_decl", WireJson::Str(self.law_decl.clone())),
            ("category", WireJson::Str(self.category.clone())),
            ("reason_code", WireJson::Str(self.reason_code.clone())),
            ("detail", WireJson::Str(self.detail.clone())),
        ])
    }
}

/// カバレッジ診断（B9）からも再利用する導出結果。
pub(crate) struct DerivedTestSuite {
    pub cases: Vec<DerivedTestCase>,
    pub omitted: Vec<OmittedTestCase>,
    pub missing_slots: BTreeSet<SlotKey>,
    pub resource_limit_hit: Option<(archsig_ir::ResourceLimitInfo, String)>,
}

/// `plan-obs --test-cases` 実行エントリポイント（B7・B8・B10）。
pub(crate) fn run_plan_obs_test_cases(
    ctx: &CompileCtx<'_>,
    req: &PlanObsRequest,
    cache_key: &CommandCacheKey,
    canonical_args: &str,
    preloaded_diff: Option<crate::shigure_bridge::LoadedDiffImpact>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    // 1. `--from-tla <tla-ingest-handle>` 経路（B8）
    if let Some(raw_tla) = &req.from_tla {
        return run_test_cases_from_tla(ctx, req, raw_tla, cache_key, canonical_args);
    }

    // 2. `--from-diff <diff-handle>` の読み込みと検証（B10: `plan_obs/mod.rs` で事前検証済みなら再利用）
    let mut diff_affected_decls: Option<BTreeSet<String>> = None;
    let mut diff_unmodeled_paths: Vec<String> = Vec::new();
    let mut diff_matched_anchors: Vec<String> = Vec::new();
    if let Some(loaded_diff) = preloaded_diff {
        diff_affected_decls = Some(loaded_diff.affected_law_decls);
        diff_unmodeled_paths = loaded_diff.unmodeled_paths;
        diff_matched_anchors = loaded_diff.matched_anchors;
    } else if let Some(raw_diff) = &req.from_diff {
        let Some(sd) = ctx.state_dir else {
            return Err(IrError::usage(
                "missing_state_dir",
                "`plan-obs --test-cases --from-diff` requires a persistent state directory",
            ));
        };
        let loaded_diff = crate::shigure_bridge::load_and_validate_diff_handle(
            sd,
            raw_diff,
            &ctx.ir.ir_digest,
            true,
        )?;
        diff_affected_decls = Some(loaded_diff.affected_law_decls);
        diff_unmodeled_paths = loaded_diff.unmodeled_paths;
        diff_matched_anchors = loaded_diff.matched_anchors;
    }

    let snap_id = match resolve_target_snapshot(ctx.ir, req.snapshot.as_deref()) {
        Ok(s) => s,
        Err(e) => {
            return handle_eval_error(
                ctx,
                EvalErrorHandleArgs {
                    command: "plan-obs",
                    canonical_args,
                    cache_key: Some(cache_key),
                    snap_id: req.snapshot.as_deref(),
                    backends_used: vec![BackendKind::BasicEval],
                    inputs_doc: build_test_cases_inputs_doc(req, None),
                },
                e,
            );
        }
    };
    let snap = ctx.ir.object_model.snapshots.get(&snap_id).ok_or_else(|| {
        IrError::usage("unknown_snapshot", format!("snapshot `{snap_id}` missing"))
    })?;

    let inputs_doc = build_test_cases_inputs_doc(req, Some(&snap_id));

    if let Some(lm) = req.law_module.as_deref() {
        let known_mod = ctx
            .ir
            .constraint_system
            .invariants
            .values()
            .any(|i| i.module == lm)
            || ctx
                .ir
                .operation_system
                .operations
                .values()
                .any(|o| o.module == lm);
        if !known_mod {
            return Err(IrError::usage(
                "unknown_law_module",
                format!(
                    "unknown `--law-module` `{lm}`: no invariant or operation declared in module"
                ),
            ));
        }
    }

    // 対象不変条件・操作を解決（`--target` / `--law-module` / `--from-diff` で絞込）
    let mut target_invs: Vec<&IrInvariant> = if !req.targets.is_empty() {
        let mut list = Vec::with_capacity(req.targets.len());
        for t in &req.targets {
            let (_, inv) = resolve_named_decl(&ctx.ir.constraint_system.invariants, t, "target")?;
            if let Some(lm) = req.law_module.as_deref()
                && inv.module != lm
            {
                return Err(IrError::usage(
                    "conflicting_flags",
                    format!(
                        "`--target {}` belongs to module `{}`, which conflicts with `--law-module {lm}`",
                        inv.qname, inv.module
                    ),
                ));
            }
            list.push(inv);
        }
        list
    } else {
        ctx.ir
            .constraint_system
            .invariants
            .values()
            .filter(|inv| {
                inv.role == InvariantRole::Required
                    && req.law_module.as_deref().is_none_or(|lm| inv.module == lm)
            })
            .collect()
    };

    let target_ent_types: BTreeSet<&str> = target_invs
        .iter()
        .flat_map(|inv| {
            inv.entity_params
                .iter()
                .filter_map(|(_, ty)| resolve_entity_type_name(ty))
        })
        .collect();
    let mut target_ops: Vec<&IrOperation> = ctx
        .ir
        .operation_system
        .operations
        .values()
        .filter(|op| {
            req.law_module.as_deref().is_none_or(|lm| op.module == lm)
                && (req.targets.is_empty()
                    || op.params.iter().any(|(_, ty)| {
                        resolve_entity_type_name(ty).is_some_and(|tq| {
                            target_ent_types.iter().any(|et| type_qname_matches(tq, et))
                        })
                    }))
        })
        .collect();

    let mut oracle_map: BTreeMap<String, &IrInvariant> = ctx
        .ir
        .constraint_system
        .invariants
        .values()
        .filter(|inv| {
            inv.role == InvariantRole::Required
                && req.law_module.as_deref().is_none_or(|lm| inv.module == lm)
        })
        .map(|inv| (inv.qname.clone(), inv))
        .collect();
    for inv in &target_invs {
        oracle_map.entry(inv.qname.clone()).or_insert(*inv);
    }
    let oracle_invs: Vec<&IrInvariant> = oracle_map.into_values().collect();

    if let Some(ref affected) = diff_affected_decls {
        target_invs.retain(|inv| affected.contains(&inv.qname));
        target_ops.retain(|op| affected.contains(&op.qname));
    }

    target_invs.sort_by(|a, b| a.qname.cmp(&b.qname));
    target_ops.sort_by(|a, b| a.qname.cmp(&b.qname));

    let suite = match derive_law_test_suite(
        ctx,
        &snap_id,
        snap,
        &target_invs,
        &oracle_invs,
        &target_ops,
        false,
    ) {
        Ok(s) => s,
        Err(e) => {
            return handle_eval_error(
                ctx,
                EvalErrorHandleArgs {
                    command: "plan-obs",
                    canonical_args,
                    cache_key: Some(cache_key),
                    snap_id: Some(&snap_id),
                    backends_used: vec![BackendKind::BasicEval],
                    inputs_doc,
                },
                e,
            );
        }
    };

    // 全対象が未観測により 0 ケースとなった場合は fail-closed Undetermined (exit 2)
    if suite.cases.is_empty() && !suite.missing_slots.is_empty() {
        let missing = slot_keys_to_missing_slots(ctx.ir, &snap_id, &suite.missing_slots);
        let next_actions: Vec<NextAction> = missing
            .iter()
            .map(|m| NextAction::RecordObservation {
                snapshot: m.snapshot.clone(),
                subject: m.subject.clone(),
                field: m.field.clone(),
                suggested_locations: m.suggested_locations.clone(),
                reason: format!(
                    "observe missing slot `{}.{}` before deriving Law test cases",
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
                detail: format!(
                    "cannot derive test cases on snapshot `{snap_id}`: {} slot(s) are unobserved",
                    missing.len()
                ),
                backends_used: vec![BackendKind::BasicEval],
                scope_kind: ProofScopeKind::BoundedModelCheck,
                vacuously_true_empty_fiber: false,
                missing_slots: missing,
                next_actions,
                inputs_doc,
                limit_info: None,
            },
        );
    }

    // `--from-diff` なし（または影響宣言あり）で対象 Law（required/指定 invariant・operation）が 0 件なら fail-closed Undetermined (exit 2)
    if diff_affected_decls.is_none() && target_invs.is_empty() && target_ops.is_empty() {
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "plan-obs",
                canonical_args,
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: format!(
                    "no applicable required invariants or operations to derive test cases on `{snap_id}`"
                ),
                backends_used: vec![BackendKind::BasicEval],
                scope_kind: ProofScopeKind::BoundedModelCheck,
                vacuously_true_empty_fiber: false,
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
                limit_info: None,
            },
        );
    }

    // 対象 Law があるのに 1 件も導出できず（かつ無界/非線形/未観測/予算超過の省略理由あり）なら fail-closed Undetermined (exit 2)
    if suite.cases.is_empty()
        && (!suite.omitted.is_empty() || suite.resource_limit_hit.is_some())
        && diff_affected_decls.as_ref().is_none_or(|a| !a.is_empty())
    {
        if let Some((limit_info, rdetail)) = suite.resource_limit_hit {
            let acts = crate::shigure_bridge::actions_for_undetermined(
                UndeterminedCode::ResourceLimitExceeded,
                Some(&limit_info),
                &rdetail,
            );
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "plan-obs",
                    canonical_args,
                    code: UndeterminedCode::ResourceLimitExceeded,
                    detail: rdetail,
                    backends_used: vec![BackendKind::BasicEval],
                    scope_kind: ProofScopeKind::BoundedModelCheck,
                    vacuously_true_empty_fiber: false,
                    missing_slots: slot_keys_to_missing_slots(
                        ctx.ir,
                        &snap_id,
                        &suite.missing_slots,
                    ),
                    next_actions: acts,
                    inputs_doc,
                    limit_info: Some(limit_info),
                },
            );
        }
        let unmodeled_note = if diff_unmodeled_paths.is_empty() {
            String::new()
        } else {
            format!(
                "; also {} unmodeled changed path(s) from `--from-diff`: {}",
                diff_unmodeled_paths.len(),
                diff_unmodeled_paths.join(", ")
            )
        };
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "plan-obs",
                canonical_args,
                code: UndeterminedCode::FiniteEnumerationOutOfScope,
                detail: format!(
                    "no concrete Law test cases could be deterministically derived on `{snap_id}` ({} omitted declaration(s): {}){unmodeled_note}",
                    suite.omitted.len(),
                    suite
                        .omitted
                        .iter()
                        .map(|o| format!("{} ({})", o.law_decl, o.reason_code))
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
                backends_used: vec![BackendKind::BasicEval],
                scope_kind: ProofScopeKind::BoundedModelCheck,
                vacuously_true_empty_fiber: false,
                missing_slots: slot_keys_to_missing_slots(ctx.ir, &snap_id, &suite.missing_slots),
                next_actions: Vec::new(),
                inputs_doc,
                limit_info: None,
            },
        );
    }

    let mut findings = Vec::new();
    for (ui, upath) in diff_unmodeled_paths.iter().enumerate() {
        findings.push(Finding {
            id: format!("plan-obs.test_cases.unmodeled.{ui}"),
            kind: FindingKind::VisibilityGap,
            severity: Severity::Warning,
            code: FindingCode::Domain(archsig_ir::DomainFindingCode::UnmodeledChangedPath),
            title: format!(
                "unmodeled changed path `{upath}` carried over from `--from-diff`; not covered by derived test cases"
            ),
            detail: WireJson::obj([
                ("path", WireJson::Str(upath.clone())),
                (
                    "detail",
                    WireJson::Str(format!(
                        "changed path `{upath}` has no anchor in `.archmap` and is outside the derived QA regression plan"
                    )),
                ),
            ]),
            locations: Vec::new(),
        });
    }

    let candidates: Vec<CandidateEntry> = suite
        .cases
        .iter()
        .enumerate()
        .map(|(i, tc)| tc.to_candidate_entry(i))
        .collect();

    let mut category_counts: BTreeMap<String, u64> = BTreeMap::new();
    for tc in &suite.cases {
        *category_counts.entry(tc.category.clone()).or_insert(0) += 1;
    }
    let cat_obj: BTreeMap<String, WireJson> = category_counts
        .into_iter()
        .map(|(k, v)| (k, WireJson::Nat(v)))
        .collect();

    let mut cert_pairs = vec![
        ("snapshot", WireJson::Str(snap_id.clone())),
        ("case_count", WireJson::Nat(suite.cases.len() as u64)),
        ("omitted_count", WireJson::Nat(suite.omitted.len() as u64)),
        (
            "evaluator_verified_all",
            WireJson::Bool(suite.cases.iter().all(|c| c.evaluator_verified)),
        ),
        ("category_counts", WireJson::Obj(cat_obj.into())),
        (
            "cases",
            WireJson::Arr(
                suite
                    .cases
                    .iter()
                    .map(DerivedTestCase::to_wire_json)
                    .collect(),
            ),
        ),
        (
            "omitted_cases",
            WireJson::Arr(
                suite
                    .omitted
                    .iter()
                    .map(OmittedTestCase::to_wire_json)
                    .collect(),
            ),
        ),
    ];
    if let Some(ref affected) = diff_affected_decls {
        cert_pairs.push((
            "from_diff",
            WireJson::Str(req.from_diff.clone().unwrap_or_default()),
        ));
        cert_pairs.push((
            "scoped_declarations",
            WireJson::Arr(affected.iter().cloned().map(WireJson::Str).collect()),
        ));
        cert_pairs.push((
            "matched_anchors",
            WireJson::Arr(
                diff_matched_anchors
                    .iter()
                    .cloned()
                    .map(WireJson::Str)
                    .collect(),
            ),
        ));
        cert_pairs.push((
            "unmodeled_paths",
            WireJson::Arr(
                diff_unmodeled_paths
                    .iter()
                    .cloned()
                    .map(WireJson::Str)
                    .collect(),
            ),
        ));
    }

    let mut certificates = BTreeMap::new();
    certificates.insert("test_cases".to_owned(), WireJson::obj(cert_pairs));

    let missing_slots = slot_keys_to_missing_slots(ctx.ir, &snap_id, &suite.missing_slots);
    let mut next_actions: Vec<NextAction> = missing_slots
        .iter()
        .map(|m| NextAction::RecordObservation {
            snapshot: m.snapshot.clone(),
            subject: m.subject.clone(),
            field: m.field.clone(),
            suggested_locations: m.suggested_locations.clone(),
            reason: if suite.omitted.is_empty() {
                format!(
                    "observe missing base snapshot slot `{}.{}` referenced by Law predicates",
                    m.subject, m.field
                )
            } else {
                format!(
                    "observe missing slot `{}.{}` to complete omitted test cases",
                    m.subject, m.field
                )
            },
        })
        .collect();
    if !suite.cases.is_empty() {
        let cov_cmd = match req.law_module.as_deref() {
            Some(lm) => {
                format!("archsig plan-obs --coverage --snapshot {snap_id} --law-module {lm}")
            }
            None => format!("archsig plan-obs --coverage --snapshot {snap_id}"),
        };
        next_actions.push(NextAction::RunCommand {
            command: cov_cmd,
            reason: "check specification observation coverage against derived test cases"
                .to_owned(),
        });
    }

    let summary = if let Some(ref raw_diff) = req.from_diff {
        format!(
            "plan-obs --test-cases --from-diff {raw_diff}: derived {} Evaluator-verified QA regression test case(s) ({} omitted, {} unmodeled path warning(s)) on `{snap_id}`",
            suite.cases.len(),
            suite.omitted.len(),
            diff_unmodeled_paths.len()
        )
    } else {
        format!(
            "plan-obs --test-cases: derived {} Evaluator-verified Law test case(s) ({} omitted) on `{snap_id}`",
            suite.cases.len(),
            suite.omitted.len()
        )
    };

    finalize_compute_outcome(
        ctx,
        Some(cache_key),
        ComputeOutcomeArgs {
            command: "plan-obs",
            canonical_args,
            verdict: Verdict::Established,
            interrupt_kind: None,
            summary,
            findings,
            candidates,
            missing_slots,
            next_actions,
            scope_kind: ProofScopeKind::BoundedModelCheck,
            backends_used: vec![BackendKind::BasicEval],
            applicability_satisfied: true,
            bounded: true,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: true,
            caveat: "deterministic Law-derived boundary/partition/guard/negative/sequence test cases verified by normal Evaluator; unbounded/unobserved predicates are reported in omitted_cases without fabrication".to_owned(),
            applicability_checks: Vec::new(),
            certificates,
            reevaluation_doc: WireJson::obj([
                ("checked", WireJson::Bool(true)),
                ("verified_cases", WireJson::Nat(suite.cases.len() as u64)),
            ]),
            inputs_doc,
        },
    )
}

pub(super) fn build_test_cases_inputs_doc(req: &PlanObsRequest, snap_id: Option<&str>) -> WireJson {
    WireJson::obj([
        ("mode", WireJson::Str("test_cases".to_owned())),
        (
            "snapshot",
            snap_id.map_or(WireJson::Null, |s| WireJson::Str(s.to_owned())),
        ),
        (
            "targets",
            WireJson::Arr(req.targets.iter().cloned().map(WireJson::Str).collect()),
        ),
        (
            "law_module",
            req.law_module
                .as_ref()
                .map_or(WireJson::Null, |m| WireJson::Str(m.clone())),
        ),
        (
            "from_diff",
            req.from_diff
                .as_ref()
                .map_or(WireJson::Null, |d| WireJson::Str(d.clone())),
        ),
        (
            "from_tla",
            req.from_tla
                .as_ref()
                .map_or(WireJson::Null, |t| WireJson::Str(t.clone())),
        ),
    ])
}

pub(super) type ExtractedPoint = (String, String, IrValue, &'static str);

pub(super) fn format_post_state_summary(post_map: &BTreeMap<(String, String), IrValue>) -> String {
    if post_map.is_empty() {
        return "unchanged".to_owned();
    }
    post_map
        .iter()
        .map(|((s, f), v)| format!("{s}.{f}={}", format_ir_value(v)))
        .collect::<Vec<_>>()
        .join(", ")
}

pub(super) fn subject_eval_env(snap_id: &str, sid: &str, pname: &str) -> BTreeMap<String, EvalVal> {
    BTreeMap::from([(
        pname.to_owned(),
        EvalVal::Known(IrValue::SubjectRef {
            snapshot: snap_id.to_owned(),
            subject: sid.to_owned(),
        }),
    )])
}

pub(super) fn snapshot_subject_display(
    snap: &IrSnapshot,
    sid: &str,
    ov: Option<&SnapshotOverlay>,
) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    if let Some(subj) = snap.subjects.get(sid) {
        for (fname, fstate) in &subj.fields {
            if let Some(o) = ov
                && let Some(entry) = o.get_override(sid, fname)
            {
                let disp = entry
                    .as_known()
                    .map_or_else(|| "<missing>".to_owned(), format_ir_value);
                out.insert(format!("{sid}.{fname}"), disp);
                continue;
            }
            match fstate {
                FieldState::Known { value, .. } => {
                    out.insert(format!("{sid}.{fname}"), format_ir_value(value));
                }
                FieldState::Missing { .. } => {
                    out.insert(format!("{sid}.{fname}"), "<missing>".to_owned());
                }
            }
        }
    }
    out
}

pub(super) fn collect_observed_slots_for_inv(
    snap: &IrSnapshot,
    sid: &str,
    inv: &IrInvariant,
    mutated_field: &str,
) -> Vec<String> {
    let mut slots = BTreeSet::new();
    slots.insert(format!("{sid}.{mutated_field}"));
    let subj_tq = snap.subjects.get(sid).map(|s| s.type_qname.as_str());
    for (tq, f) in &inv.support_fields {
        if subj_tq.is_none_or(|stq| type_qname_matches(tq, stq)) {
            slots.insert(format!("{sid}.{f}"));
        }
    }
    slots.into_iter().collect()
}

pub(super) fn collect_subject_anchors(
    ctx: &CompileCtx<'_>,
    subj: &archsig_ir::model::IrSubject,
) -> Vec<String> {
    let mut anchors = BTreeSet::new();
    if let Some(loc) = provenance_to_location(&subj.provenance) {
        anchors.insert(format!("{}:{}-{}", loc.path, loc.line_start, loc.line_end));
    }
    for fstate in subj.fields.values() {
        if let FieldState::Known { provenance, .. } = fstate
            && let Some(loc) = provenance_to_location(provenance)
        {
            anchors.insert(format!("{}:{}-{}", loc.path, loc.line_start, loc.line_end));
        }
    }
    if anchors.is_empty() {
        // Fallback: check origin table for any anchor on this subject's origin_id
        if let Some(loc) = ctx
            .ir
            .object_model
            .origins
            .get(&subj.provenance.origin_id)
            .and_then(provenance_to_location)
        {
            anchors.insert(format!("{}:{}-{}", loc.path, loc.line_start, loc.line_end));
        }
    }
    anchors.into_iter().collect()
}
