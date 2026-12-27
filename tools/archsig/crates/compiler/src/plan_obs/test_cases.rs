//! Group B7・B8・B10: `plan-obs --test-cases`（Law からの境界値・同値分割・ガード分岐・
//! 最小単独違反ネガティブケース・最小遷移列・`--from-diff`・`--from-tla`）。
//!
//! すべての生成ケースは通常 Evaluator (`evaluate_invariants` / `eval_expr`) で独立検算し、
//! 無界・非線形・未観測で境界点が一意に構成できないケースは仮生成せず `omitted_cases[]` または
//! `Undetermined` (exit 2) として fail-closed に報告する。

use crate::plan_obs::PlanObsRequest;
use crate::plan_obs::goal::type_qname_matches;
use crate::plan_obs::interp_lower::resolve_entity_type_name;
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, EvalErrorHandleArgs, UndeterminedOutcomeArgs,
    finalize_compute_outcome, finalize_undetermined_outcome, handle_eval_error,
    slot_keys_to_missing_slots,
};
use archsig_common::control::Checkpoint;
use archsig_eval::expr::{EvalCtx, eval_expr};
use archsig_eval::value_ops::{EvalTrace, format_ir_value};
use archsig_eval::verify_eval::{InvariantStatus, VerifyEvalOptions, evaluate_invariants};
use archsig_eval::{EvalVal, SlotKey, resolve_target_snapshot};
use archsig_ir::model::{FieldState, IrInvariant, IrOperation, IrRat, IrSnapshot, IrValue};
use archsig_ir::overlay::{SnapshotOverlay, encode_ir_value};
use archsig_ir::provenance::provenance_to_location;
use archsig_ir::store::{CommandCacheKey, HandleRef, load_evidence, load_handle_checked};
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, Finding, FindingCode, FindingKind, InvariantRole,
    IrError, IrResult, NextAction, ProofScopeKind, ResponseEnvelope, Severity, UndeterminedCode,
    Verdict, WireJson, WireJsonExt, resolve_named_decl,
};
use archsig_lang::ast::expr::{BinaryOp, UnaryOp};
use archsig_lang::check::schema::ResolvedType;
use archsig_lang::typed::{TypedExpr, TypedExprKind, TypedPattern, TypedPatternKind};
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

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
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    // 1. `--from-tla <tla-ingest-handle>` 経路（B8）
    if let Some(raw_tla) = &req.from_tla {
        return run_test_cases_from_tla(ctx, req, raw_tla, cache_key, canonical_args);
    }

    // 2. `--from-diff <diff-handle>` の読み込みと検証（B10）
    let mut diff_affected_decls: Option<BTreeSet<String>> = None;
    let mut diff_unmodeled_paths: Vec<String> = Vec::new();
    let mut diff_matched_anchors: Vec<String> = Vec::new();
    if let Some(raw_diff) = &req.from_diff {
        let Some(sd) = ctx.state_dir else {
            return Err(IrError::usage(
                "missing_state_dir",
                "`plan-obs --test-cases --from-diff` requires a persistent state directory",
            ));
        };
        let href = HandleRef::parse(raw_diff)?;
        let loaded = load_handle_checked(sd, &href, &ctx.ir.ir_digest)?;
        if loaded.stored.envelope.command != "diff" {
            return Err(IrError::usage(
                "invalid_handle",
                format!(
                    "`--from-diff {}` expects a `diff --impact` handle, got command `{}`",
                    href.handle, loaded.stored.envelope.command
                ),
            ));
        }
        let ev = load_evidence(sd, &href.handle)?;
        let Some(cone) = ev.certificates.get("invalidation_cone") else {
            return Err(IrError::usage(
                "invalid_handle",
                format!(
                    "`--from-diff {}` is not a `diff --impact` handle (missing `invalidation_cone` certificate)",
                    href.handle
                ),
            ));
        };
        let cone_obj = cone.as_obj("certificates.invalidation_cone")?;
        let mut affected = BTreeSet::new();
        if let Some(WireJson::Arr(decls)) = cone_obj.get("affected_law_decls") {
            for d in decls {
                if let WireJson::Str(s) = d {
                    affected.insert(s.clone());
                }
            }
        }
        if let Some(WireJson::Arr(unm)) = cone_obj.get("unmodeled_paths") {
            for u in unm {
                if let WireJson::Str(s) = u {
                    diff_unmodeled_paths.push(s.clone());
                }
            }
        }
        if let Some(WireJson::Arr(mat)) = cone_obj.get("matched_anchors") {
            for m in mat {
                if let WireJson::Str(s) = m {
                    diff_matched_anchors.push(s.clone());
                }
            }
        }
        diff_affected_decls = Some(affected);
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

/// `plan-obs --test-cases --from-tla <tla-ingest-handle>`（B8）。
fn run_test_cases_from_tla(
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
    let tlc_verdict = cert_obj
        .get("tlc_verdict")
        .and_then(|v| v.as_str("tlc_verdict").ok())
        .unwrap_or("unknown");
    let violated_law = cert_obj
        .get("violated_law")
        .and_then(|v| v.as_str("violated_law").ok())
        .map(str::to_owned);
    let violated_inv = cert_obj
        .get("violated_invariant")
        .and_then(|v| v.as_str("violated_invariant").ok())
        .map(str::to_owned);
    let violated_view = cert_obj
        .get("violated_view")
        .and_then(|v| v.as_str("violated_view").ok())
        .map(str::to_owned);
    let violated_prop = cert_obj
        .get("violated_property")
        .and_then(|v| v.as_str("violated_property").ok())
        .map(str::to_owned);
    let lasso_loop_start = cert_obj.get("lasso_loop_start").and_then(|v| match v {
        WireJson::Nat(n) => Some(*n),
        _ => None,
    });
    let lasso_back_op = cert_obj
        .get("archsig_lasso_back_operation")
        .and_then(|v| v.as_str("archsig_lasso_back_operation").ok())
        .map(str::to_owned);
    let lasso_back_action = cert_obj
        .get("lasso_back_action")
        .and_then(|v| v.as_str("lasso_back_action").ok())
        .map(str::to_owned);
    let ce_snap_id = cert_obj
        .get("snapshot_id")
        .and_then(|v| v.as_str("snapshot_id").ok())
        .map(str::to_owned);
    let ce_subject = cert_obj
        .get("counterexample_subject")
        .and_then(|v| v.as_str("counterexample_subject").ok())
        .map(str::to_owned);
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

    let inputs_doc = build_test_cases_inputs_doc(req, ce_snap_id.as_deref());

    if tlc_verdict != "counterexample_found"
        && tlc_verdict != "deadlock_found"
        && tlc_verdict != "liveness_violated"
    {
        let detail = if tlc_verdict == "bound_exceeded" {
            format!(
                "TLC handle `{}` stopped with `bound_exceeded` (TypeOK limit overflow, not a Law refutation); widen `--bound` and rerun TLC before deriving regression tests",
                href.handle
            )
        } else {
            format!(
                "TLC handle `{}` has verdict `{tlc_verdict}`; no counterexample trace available to convert into regression test case",
                href.handle
            )
        };
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "plan-obs",
                canonical_args,
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail,
                backends_used: vec![BackendKind::BasicEval, BackendKind::TlaBridge],
                scope_kind: ProofScopeKind::BoundedModelCheck,
                vacuously_true_empty_fiber: false,
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
                limit_info: None,
            },
        );
    }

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
        && let Some(sid_snap) = &ce_snap_id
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

    // Independent Evaluator verification on ingested counterexample snapshot (strict fail-closed)
    let mut eval_verified = false;
    let mut eval_violated = Vec::new();
    let mut eval_missing: BTreeSet<SlotKey> = BTreeSet::new();
    let mut unverified_reason: Option<String> = None;

    let Some(sid_snap) = ce_snap_id.as_deref() else {
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "plan-obs",
                canonical_args,
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: format!(
                    "TLC handle `{}` does not specify an ingested counterexample snapshot_id for independent Evaluator verification",
                    href.handle
                ),
                backends_used: vec![BackendKind::BasicEval, BackendKind::TlaBridge],
                scope_kind: ProofScopeKind::BoundedModelCheck,
                vacuously_true_empty_fiber: false,
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
                limit_info: None,
            },
        );
    };
    let Some(ce_snap) = ctx.ir.object_model.snapshots.get(sid_snap) else {
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "plan-obs",
                canonical_args,
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: format!(
                    "ingested TLC counterexample snapshot `{sid_snap}` from `{}` is not present in current IR; cannot independently verify",
                    href.handle
                ),
                backends_used: vec![BackendKind::BasicEval, BackendKind::TlaBridge],
                scope_kind: ProofScopeKind::BoundedModelCheck,
                vacuously_true_empty_fiber: false,
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
                limit_info: None,
            },
        );
    };

    let Some(ce_sid) = ce_subjects.first().map(String::as_str) else {
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "plan-obs",
                canonical_args,
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: format!(
                    "TLC handle `{}` does not specify `counterexample_subject` for independent Evaluator verification",
                    href.handle
                ),
                backends_used: vec![BackendKind::BasicEval, BackendKind::TlaBridge],
                scope_kind: ProofScopeKind::BoundedModelCheck,
                vacuously_true_empty_fiber: false,
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
                limit_info: None,
            },
        );
    };
    for sid in &ce_subjects {
        if !ce_snap.subjects.contains_key(sid) {
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "plan-obs",
                    canonical_args,
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail: format!(
                        "counterexample subject `{sid}` from `{}` is not present in snapshot `{sid_snap}`",
                        href.handle
                    ),
                    backends_used: vec![BackendKind::BasicEval, BackendKind::TlaBridge],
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
    let ce_subj = &ce_snap.subjects[ce_sid];

    if tlc_verdict == "counterexample_found" {
        let Some(vl) = violated_law.as_deref() else {
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "plan-obs",
                    canonical_args,
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail: format!(
                        "TLC handle `{}` does not map violated invariant to a known `violated_law` declaration",
                        href.handle
                    ),
                    backends_used: vec![BackendKind::BasicEval, BackendKind::TlaBridge],
                    scope_kind: ProofScopeKind::BoundedModelCheck,
                    vacuously_true_empty_fiber: false,
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                    limit_info: None,
                },
            );
        };
        let Some(inv_decl) = ctx.ir.constraint_system.invariants.get(vl) else {
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "plan-obs",
                    canonical_args,
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail: format!(
                        "violated Law `{vl}` from `{}` is not declared in current IR",
                        href.handle
                    ),
                    backends_used: vec![BackendKind::BasicEval, BackendKind::TlaBridge],
                    scope_kind: ProofScopeKind::BoundedModelCheck,
                    vacuously_true_empty_fiber: false,
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                    limit_info: None,
                },
            );
        };
        let mut bindings = BTreeMap::new();
        let mut excluded_opt: Option<BTreeSet<String>> = None;
        if inv_decl.entity_params.len() == 1
            && inv_decl.scalar_params.is_empty()
            && ce_subjects.len() == 1
            && resolve_entity_type_name(&inv_decl.entity_params[0].1)
                .is_some_and(|tq| type_qname_matches(&ce_subj.type_qname, tq))
        {
            bindings.insert(
                inv_decl.entity_params[0].0.clone(),
                (sid_snap.to_owned(), ce_sid.to_owned()),
            );
        } else if !inv_decl.entity_params.is_empty() && inv_decl.scalar_params.is_empty() {
            let ce_set: BTreeSet<&str> = ce_subjects.iter().map(String::as_str).collect();
            let excluded: BTreeSet<String> = ce_snap
                .subjects
                .keys()
                .filter(|k| !ce_set.contains(k.as_str()))
                .cloned()
                .collect();
            let all_params_covered = inv_decl.entity_params.iter().all(|(_, ty)| {
                resolve_entity_type_name(ty).is_some_and(|tq| {
                    ce_subjects
                        .iter()
                        .any(|sid| type_qname_matches(&ce_snap.subjects[sid].type_qname, tq))
                })
            });
            if !all_params_covered {
                return finalize_undetermined_outcome(
                    ctx,
                    Some(cache_key),
                    UndeterminedOutcomeArgs {
                        command: "plan-obs",
                        canonical_args,
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        detail: format!(
                            "violated Law `{vl}` parameter signature cannot be bound to counterexample subject(s) `[{}]`",
                            ce_subjects.join(", ")
                        ),
                        backends_used: vec![BackendKind::BasicEval, BackendKind::TlaBridge],
                        scope_kind: ProofScopeKind::BoundedModelCheck,
                        vacuously_true_empty_fiber: false,
                        missing_slots: Vec::new(),
                        next_actions: Vec::new(),
                        inputs_doc,
                        limit_info: None,
                    },
                );
            }
            if !excluded.is_empty() {
                excluded_opt = Some(excluded);
            }
        } else {
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "plan-obs",
                    canonical_args,
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail: format!(
                        "violated Law `{vl}` parameter signature cannot be bound uniquely to counterexample subject `{ce_sid}` (`{}`)",
                        ce_subj.type_qname
                    ),
                    backends_used: vec![BackendKind::BasicEval, BackendKind::TlaBridge],
                    scope_kind: ProofScopeKind::BoundedModelCheck,
                    vacuously_true_empty_fiber: false,
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                    limit_info: None,
                },
            );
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
                    eval_verified = true;
                } else if unverified_reason.is_none() {
                    unverified_reason = Some(format!(
                        "independent Evaluator did not reproduce `{vl}` violation on counterexample subject(s) `[{}]` in `{sid_snap}`",
                        ce_subjects.join(", ")
                    ));
                }
            }
            Err(e) => {
                return handle_eval_error(
                    ctx,
                    EvalErrorHandleArgs {
                        command: "plan-obs",
                        canonical_args,
                        cache_key: Some(cache_key),
                        snap_id: Some(sid_snap),
                        backends_used: vec![BackendKind::BasicEval, BackendKind::TlaBridge],
                        inputs_doc,
                    },
                    e,
                );
            }
        }
    } else if tlc_verdict == "liveness_violated" {
        let Some(vv) = violated_view.as_deref() else {
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "plan-obs",
                    canonical_args,
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail: format!(
                        "TLC liveness handle `{}` does not map violated property to a known `violated_view` declaration",
                        href.handle
                    ),
                    backends_used: vec![BackendKind::BasicEval, BackendKind::TlaBridge],
                    scope_kind: ProofScopeKind::BoundedModelCheck,
                    vacuously_true_empty_fiber: false,
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                    limit_info: None,
                },
            );
        };
        let Some(view_decl) = ctx.ir.visibility_cover.views.get(vv) else {
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "plan-obs",
                    canonical_args,
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail: format!(
                        "violated liveness view `{vv}` from `{}` is not declared in current IR",
                        href.handle
                    ),
                    backends_used: vec![BackendKind::BasicEval, BackendKind::TlaBridge],
                    scope_kind: ProofScopeKind::BoundedModelCheck,
                    vacuously_true_empty_fiber: false,
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                    limit_info: None,
                },
            );
        };
        let mut param_domains: Vec<Vec<String>> = Vec::with_capacity(view_decl.params.len());
        let mut sig_ok = true;
        for (_, pty) in &view_decl.params {
            let Some(tq) = resolve_entity_type_name(pty) else {
                sig_ok = false;
                break;
            };
            let matches: Vec<String> = ce_subjects
                .iter()
                .filter(|sid| type_qname_matches(&ce_snap.subjects[*sid].type_qname, tq))
                .cloned()
                .collect();
            if matches.is_empty() {
                sig_ok = false;
                break;
            }
            param_domains.push(matches);
        }
        if !sig_ok {
            unverified_reason = Some(format!(
                "liveness view `{vv}` parameter signature cannot be bound to counterexample subject(s) `[{}]`",
                ce_subjects.join(", ")
            ));
        } else {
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
                        return handle_eval_error(
                            ctx,
                            EvalErrorHandleArgs {
                                command: "plan-obs",
                                canonical_args,
                                cache_key: Some(cache_key),
                                snap_id: Some(sid_snap),
                                backends_used: vec![BackendKind::BasicEval, BackendKind::TlaBridge],
                                inputs_doc,
                            },
                            e,
                        );
                    }
                }
            }
            if any_false && !any_undet {
                eval_verified = true;
            } else if unverified_reason.is_none() {
                unverified_reason = Some(format!(
                    "independent Evaluator did not observe `{vv} == false` on lasso trace state in `{sid_snap}`"
                ));
            }
        }
    } else {
        // `deadlock_found`: verify via normal Evaluator that EVERY operation in `tla_law_mod`
        // touching ANY counterexample subject's entity type is single-entity and has a `when`
        // guard evaluating to false on EVERY matching counterexample subject.
        let tla_law_mod = cert_obj
            .get("law_module")
            .and_then(|v| v.as_str("law_module").ok());
        let ce_types: BTreeSet<&str> = ce_subjects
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
            unverified_reason = Some(format!(
                "no operation declared for `[{}]` to verify TLC deadlock on `{sid_snap}`",
                ce_types.into_iter().collect::<Vec<_>>().join(", ")
            ));
        } else {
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
                    let matches: Vec<String> = ce_subjects
                        .iter()
                        .filter(|sid| {
                            type_qname_matches(&ce_snap.subjects[*sid].type_qname, param_tq)
                        })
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
                                return crate::shigure_bridge::finalize_interrupted(
                                    ctx,
                                    "plan-obs",
                                    canonical_args,
                                    sig,
                                    "interrupted while checking multi-entity deadlock guards"
                                        .to_owned(),
                                    vec![BackendKind::BasicEval, BackendKind::TlaBridge],
                                    inputs_doc,
                                );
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
                                    return handle_eval_error(
                                        ctx,
                                        EvalErrorHandleArgs {
                                            command: "plan-obs",
                                            canonical_args,
                                            cache_key: Some(cache_key),
                                            snap_id: Some(sid_snap),
                                            backends_used: vec![
                                                BackendKind::BasicEval,
                                                BackendKind::TlaBridge,
                                            ],
                                            inputs_doc,
                                        },
                                        e,
                                    );
                                }
                            }
                        }
                    }
                }
            }
            if all_disabled && checked_any {
                eval_verified = true;
            }
        }
    }

    if !eval_verified {
        let missing = slot_keys_to_missing_slots(ctx.ir, sid_snap, &eval_missing);
        let code = if !missing.is_empty() {
            UndeterminedCode::UnobservedDependency
        } else {
            UndeterminedCode::ApplicabilityConditionNotMet
        };
        let next_actions: Vec<NextAction> = missing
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
                detail: unverified_reason.unwrap_or_else(|| {
                    format!(
                        "independent Evaluator could not verify TLC handle `{}` on `{sid_snap}`",
                        href.handle
                    )
                }),
                backends_used: vec![BackendKind::BasicEval, BackendKind::TlaBridge],
                scope_kind: ProofScopeKind::BoundedModelCheck,
                vacuously_true_empty_fiber: false,
                missing_slots: missing,
                next_actions,
                inputs_doc,
                limit_info: None,
            },
        );
    }

    let source_anchors: Vec<String> = loaded
        .stored
        .envelope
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

    let law_decl = if tlc_verdict == "liveness_violated" {
        violated_view
            .clone()
            .or_else(|| violated_prop.clone())
            .unwrap_or_else(|| format!("{tla_module}.liveness"))
    } else {
        violated_law
            .clone()
            .or_else(|| violated_inv.clone())
            .unwrap_or_else(|| format!("{tla_module}.deadlock"))
    };
    if let Some(k) = lasso_loop_start
        && let Some(back) = lasso_back_op.as_deref().or(lasso_back_action.as_deref())
    {
        when_steps.push(format!("Back to State {k} ({back})"));
    }
    let when_desc = if when_steps.is_empty() {
        format!(
            "evaluate initial TLC counterexample state from `{}`",
            href.handle
        )
    } else {
        when_steps.join(" -> ")
    };
    let then_detail = if tlc_verdict == "deadlock_found" {
        format!("reproduce TLC deadlock trace from `{}`", href.handle)
    } else if tlc_verdict == "liveness_violated" {
        let loop_note = lasso_loop_start
            .map(|k| format!(" (lasso loop back to State {k})"))
            .unwrap_or_default();
        format!(
            "reproduce TLC liveness lasso trace violating `{law_decl}`{loop_note} (from `{}`)",
            href.handle
        )
    } else {
        format!(
            "reproduce TLC counterexample violating `{law_decl}` (from `{}`)",
            href.handle
        )
    };

    let cases = [DerivedTestCase {
        id: "TC-TLA-01".to_owned(),
        category: "tla_counterexample_regression".to_owned(),
        law_decl,
        subject_id: ce_subject,
        given,
        given_overlay: BTreeMap::new(),
        when: when_desc,
        then_expected_verdict: "refuted".to_owned(),
        then_detail,
        violated_invariants: eval_violated,
        observed_slots: observed_slots_set.into_iter().collect(),
        source_anchors,
        evaluator_verified: eval_verified,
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
            ("from_tla", WireJson::Str(href.handle.clone())),
            ("tlc_verdict", WireJson::Str(tlc_verdict.to_owned())),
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
        "plan-obs --test-cases --from-tla {}: derived {} Evaluator-verified TLC counterexample regression test case(s) (tlc_verdict={tlc_verdict})",
        href.handle,
        cases.len()
    );

    finalize_compute_outcome(
        ctx,
        Some(cache_key),
        ComputeOutcomeArgs {
            command: "plan-obs",
            canonical_args,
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
            inputs_doc,
        },
    )
}

fn build_test_cases_inputs_doc(req: &PlanObsRequest, snap_id: Option<&str>) -> WireJson {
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

/// 統一 Law の `invariant required`・`operation` から決定論的にテストスイートを導出する（B7・B8・B9 共通核）。
type ExtractedPoint = (String, String, IrValue, &'static str);

pub(crate) fn derive_law_test_suite(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    snap: &IrSnapshot,
    target_invs: &[&IrInvariant],
    oracle_invs: &[&IrInvariant],
    target_ops: &[&IrOperation],
    all_subjects: bool,
) -> archsig_eval::EvalResult<DerivedTestSuite> {
    let mut cases: Vec<DerivedTestCase> = Vec::new();
    let mut omitted: Vec<OmittedTestCase> = Vec::new();
    let mut missing_slots: BTreeSet<SlotKey> = BTreeSet::new();
    let mut resource_limit_hit: Option<(archsig_ir::ResourceLimitInfo, String)> = None;
    let mut next_id_num: usize = 1;

    // 各不変条件ごとの境界候補値プール（B8 の最小単独違反探索にも再利用）
    type CandidatePoolEntry = ((String, String), IrValue, &'static str);
    let mut per_inv_candidates: BTreeMap<String, Vec<CandidatePoolEntry>> = BTreeMap::new();

    // --- 1. B7: 不変条件からの境界値（on-point / off-point）・同値分割（data enum / Bool） ---
    for inv in target_invs {
        ctx.control
            .checkpoint(Checkpoint::FiniteIteration)
            .map_err(|s| archsig_eval::EvalError::interrupted(s, "test-cases derivation"))?;
        if inv.entity_params.len() != 1 || !inv.scalar_params.is_empty() {
            omitted.push(OmittedTestCase {
                law_decl: inv.qname.clone(),
                category: "boundary_and_partition".to_owned(),
                reason_code: "multi_or_scalar_param_invariant".to_owned(),
                detail: format!(
                    "invariant `{}` takes {} entity param(s) and {} scalar param(s); single-entity boundary derivation skipped",
                    inv.qname,
                    inv.entity_params.len(),
                    inv.scalar_params.len()
                ),
            });
            continue;
        }
        let (pname, pty) = &inv.entity_params[0];
        let Some(ent_tq) = resolve_entity_type_name(pty) else {
            continue;
        };
        let matching_subjects: Vec<(&String, &archsig_ir::model::IrSubject)> = snap
            .subjects
            .iter()
            .filter(|(_, s)| type_qname_matches(&s.type_qname, ent_tq))
            .map(|(k, s)| (k, s.as_ref()))
            .collect();
        if matching_subjects.is_empty() {
            omitted.push(OmittedTestCase {
                law_decl: inv.qname.clone(),
                category: "boundary_and_partition".to_owned(),
                reason_code: "no_matching_subject".to_owned(),
                detail: format!(
                    "no subject of type `{ent_tq}` found in snapshot `{snap_id}` for `{}`",
                    inv.qname
                ),
            });
            continue;
        }
        let same_entity_invs = collect_relevant_invs_for_type(oracle_invs, ent_tq);
        let subjects_to_process: &[(&String, &archsig_ir::model::IrSubject)] = if all_subjects {
            &matching_subjects
        } else {
            &matching_subjects[..1]
        };
        let first_base_sid = matching_subjects[0].0;

        for &(base_sid, base_subj) in subjects_to_process {
            let anchors = collect_subject_anchors(ctx, base_subj);

            let mut extracted: Vec<ExtractedPoint> = Vec::new();
            let mut had_unbounded = false;
            let mut local_missing: BTreeSet<SlotKey> = BTreeSet::new();

            let init_env = subject_eval_env(snap_id, base_sid, pname);
            let init_let_deps = BTreeMap::new();
            extract_boundary_candidates_from_expr(
                ctx,
                snap_id,
                base_sid,
                base_subj,
                pname,
                &init_env,
                &init_let_deps,
                &inv.body,
                &mut extracted,
                &mut had_unbounded,
                &mut local_missing,
            )?;
            if let Some(w) = &inv.when_expr {
                extract_boundary_candidates_from_expr(
                    ctx,
                    snap_id,
                    base_sid,
                    base_subj,
                    pname,
                    &init_env,
                    &init_let_deps,
                    w,
                    &mut extracted,
                    &mut had_unbounded,
                    &mut local_missing,
                )?;
            }
            missing_slots.extend(local_missing.iter().cloned());

            if extracted.is_empty() {
                let reason_code = if !local_missing.is_empty() {
                    "unobserved_dependency"
                } else if had_unbounded {
                    "unbounded_or_nonlinear_predicate"
                } else {
                    "no_derivable_boundary"
                };
                omitted.push(OmittedTestCase {
                    law_decl: inv.qname.clone(),
                    category: "boundary_and_partition".to_owned(),
                    reason_code: reason_code.to_owned(),
                    detail: format!(
                        "could not uniquely derive concrete boundary points for `{}` on `{base_sid}` ({reason_code})",
                        inv.qname
                    ),
                });
                continue;
            } else if had_unbounded {
                omitted.push(OmittedTestCase {
                    law_decl: inv.qname.clone(),
                    category: "boundary_and_partition".to_owned(),
                    reason_code: "partial_unbounded_or_nonlinear_predicate".to_owned(),
                    detail: format!(
                        "invariant `{}` on `{base_sid}` contains additional unbounded/nonlinear sub-predicates whose boundary points were omitted without fabrication",
                        inv.qname
                    ),
                });
            }

            // 重複排除（(target_sid, field, val) 単位）
            let mut dedup: Vec<ExtractedPoint> = Vec::new();
            let mut seen: BTreeSet<(String, String, String)> = BTreeSet::new();
            for (tsid, fld, val, cat) in extracted {
                let key = (tsid.clone(), fld.clone(), format_ir_value(&val));
                if seen.insert(key) {
                    dedup.push((tsid, fld, val, cat));
                }
            }

            let inv_pool = per_inv_candidates.entry(inv.qname.clone()).or_default();
            for (target_sid, fld, val, cat) in dedup {
                if base_sid == first_base_sid {
                    inv_pool.push(((target_sid.clone(), fld.clone()), val.clone(), cat));
                }
                let mut ov = SnapshotOverlay::for_snapshot(snap_id);
                ov.insert_known((target_sid.clone(), fld.clone()), val.clone());

                let eval_out = evaluate_invariants_for_overlay(
                    ctx,
                    snap_id,
                    snap,
                    base_sid,
                    &same_entity_invs,
                    oracle_invs,
                    &ov,
                )?;
                let checked_inv_count = eval_out
                    .iter()
                    .map(|r| r.qname.as_str())
                    .collect::<BTreeSet<_>>()
                    .len();

                let mut undet_reason: Option<(&'static str, String)> = None;
                let mut violated_set = BTreeSet::new();
                for rec in &eval_out {
                    match &rec.status {
                        InvariantStatus::Refuted { .. } => {
                            violated_set.insert(rec.qname.clone());
                        }
                        InvariantStatus::Undetermined {
                            code,
                            limit_info,
                            detail,
                            missing_slots: ms,
                            ..
                        } => {
                            missing_slots.extend(ms.iter().cloned());
                            if *code == UndeterminedCode::ResourceLimitExceeded
                                && let Some(info) = limit_info
                                && resource_limit_hit.is_none()
                            {
                                resource_limit_hit = Some((info.clone(), detail.clone()));
                            }
                            if undet_reason.is_none() {
                                undet_reason = Some((code.as_str(), detail.clone()));
                            }
                        }
                        InvariantStatus::Established { .. } => {}
                    }
                }
                if let Some((rcode, rdetail)) = undet_reason {
                    omitted.push(OmittedTestCase {
                        law_decl: inv.qname.clone(),
                        category: cat.to_owned(),
                        reason_code: rcode.to_owned(),
                        detail: format!(
                            "candidate `{target_sid}.{fld}={}` could not be evaluated ({rcode}): {rdetail}",
                            format_ir_value(&val)
                        ),
                    });
                    continue;
                }

                let violated: Vec<String> = violated_set.into_iter().collect();
                let expected_verdict = if violated.is_empty() {
                    "established"
                } else {
                    "refuted"
                };
                let mut given = snapshot_subject_display(snap, base_sid, Some(&ov));
                if target_sid != *base_sid {
                    given.insert(format!("{target_sid}.{fld}"), format_ir_value(&val));
                }
                let mut given_ov = BTreeMap::new();
                given_ov.insert((target_sid.clone(), fld.clone()), val.clone());
                let mut obs_set: BTreeSet<String> = if target_sid == *base_sid {
                    collect_observed_slots_for_inv(snap, base_sid, inv, &fld)
                        .into_iter()
                        .collect()
                } else {
                    let mut s = BTreeSet::new();
                    s.insert(format!("{target_sid}.{fld}"));
                    for (tq, f) in &inv.support_fields {
                        if type_qname_matches(tq, &base_subj.type_qname) {
                            s.insert(format!("{base_sid}.{f}"));
                        }
                    }
                    s
                };
                obs_set.insert(format!("{target_sid}.{fld}"));
                let observed_slots: Vec<String> = obs_set.into_iter().collect();

                let id = format!("TC-{:02}", next_id_num);
                next_id_num += 1;
                cases.push(DerivedTestCase {
                    id,
                    category: cat.to_owned(),
                    law_decl: inv.qname.clone(),
                    subject_id: Some(base_sid.clone()),
                    given,
                    given_overlay: given_ov,
                    when: format!("set {target_sid}.{fld} = {}", format_ir_value(&val)),
                    then_expected_verdict: expected_verdict.to_owned(),
                    then_detail: if violated.is_empty() {
                        format!("all {checked_inv_count} checked invariant(s) on `{base_sid}` hold")
                    } else {
                        format!("violates: {}", violated.join(", "))
                    },
                    violated_invariants: violated,
                    observed_slots,
                    source_anchors: anchors.clone(),
                    evaluator_verified: true,
                });
            }
        }
    }

    // --- 2. B8: 各 `invariant required` をちょうど 1 つだけ破る最小ネガティブケース ---
    for inv in target_invs {
        ctx.control
            .checkpoint(Checkpoint::FiniteIteration)
            .map_err(|s| archsig_eval::EvalError::interrupted(s, "minimal negative derivation"))?;
        if inv.entity_params.len() != 1 || !inv.scalar_params.is_empty() {
            continue;
        }
        let (_, pty) = &inv.entity_params[0];
        let Some(ent_tq) = resolve_entity_type_name(pty) else {
            continue;
        };
        let Some((base_sid, base_subj)) = snap
            .subjects
            .iter()
            .find(|(_, s)| type_qname_matches(&s.type_qname, ent_tq))
        else {
            continue;
        };
        let anchors = collect_subject_anchors(ctx, base_subj);
        let same_entity_invs = collect_relevant_invs_for_type(oracle_invs, ent_tq);

        let pool = per_inv_candidates
            .get(&inv.qname)
            .cloned()
            .unwrap_or_default();

        // 1-slot minimal negative search first
        let mut found_neg: Option<BTreeMap<(String, String), IrValue>> = None;
        for ((s, f), val, _) in &pool {
            let mut ov = SnapshotOverlay::for_snapshot(snap_id);
            ov.insert_known((s.clone(), f.clone()), val.clone());
            if check_exclusive_violation(
                ctx,
                snap_id,
                snap,
                base_sid,
                &same_entity_invs,
                oracle_invs,
                &inv.qname,
                &ov,
            )? {
                let mut m = BTreeMap::new();
                m.insert((s.clone(), f.clone()), val.clone());
                found_neg = Some(m);
                break;
            }
        }
        // 2-slot minimal negative fallback (bounded over pool pairs on distinct fields)
        if found_neg.is_none() && pool.len() >= 2 {
            let cap = pool.len().min(16);
            'outer: for i in 0..cap {
                for j in (i + 1)..cap {
                    if pool[i].0 == pool[j].0 {
                        continue;
                    }
                    let mut ov = SnapshotOverlay::for_snapshot(snap_id);
                    ov.insert_known(pool[i].0.clone(), pool[i].1.clone());
                    ov.insert_known(pool[j].0.clone(), pool[j].1.clone());
                    if check_exclusive_violation(
                        ctx,
                        snap_id,
                        snap,
                        base_sid,
                        &same_entity_invs,
                        oracle_invs,
                        &inv.qname,
                        &ov,
                    )? {
                        let mut m = BTreeMap::new();
                        m.insert(pool[i].0.clone(), pool[i].1.clone());
                        m.insert(pool[j].0.clone(), pool[j].1.clone());
                        found_neg = Some(m);
                        break 'outer;
                    }
                }
            }
        }

        if let Some(neg_assigns) = found_neg {
            let mut ov = SnapshotOverlay::for_snapshot(snap_id);
            let mut when_parts = Vec::new();
            let mut obs_slots = BTreeSet::new();
            for ((s, f), v) in &neg_assigns {
                ov.insert_known((s.clone(), f.clone()), v.clone());
                when_parts.push(format!("{s}.{f} = {}", format_ir_value(v)));
                obs_slots.insert(format!("{s}.{f}"));
            }
            for (tq, fld) in &inv.support_fields {
                if type_qname_matches(tq, &base_subj.type_qname) {
                    obs_slots.insert(format!("{base_sid}.{fld}"));
                }
            }
            let mut given = snapshot_subject_display(snap, base_sid, Some(&ov));
            for ((s, f), v) in &neg_assigns {
                if s != base_sid {
                    given.insert(format!("{s}.{f}"), format_ir_value(v));
                }
            }
            let id = format!("TC-{:02}", next_id_num);
            next_id_num += 1;
            cases.push(DerivedTestCase {
                id,
                category: "minimal_negative".to_owned(),
                law_decl: inv.qname.clone(),
                subject_id: Some(base_sid.clone()),
                given,
                given_overlay: neg_assigns,
                when: format!("mutate {}", when_parts.join(", ")),
                then_expected_verdict: "refuted".to_owned(),
                then_detail: format!(
                    "exclusively violates `{}` on `{base_sid}` while all other checked invariants remain established",
                    inv.qname
                ),
                violated_invariants: vec![inv.qname.clone()],
                observed_slots: obs_slots.into_iter().collect(),
                source_anchors: anchors,
                evaluator_verified: true,
            });
        } else if !pool.is_empty() {
            omitted.push(OmittedTestCase {
                law_decl: inv.qname.clone(),
                category: "minimal_negative".to_owned(),
                reason_code: "no_exclusive_single_violation".to_owned(),
                detail: format!(
                    "could not isolate a single-invariant violation exclusively for `{}` within derived boundary pool",
                    inv.qname
                ),
            });
        }
    }

    // --- 3. B7 & B8: Operation `when` ガード通過／拒否＋最小遷移列 ---
    for op in target_ops {
        ctx.control
            .checkpoint(Checkpoint::FiniteIteration)
            .map_err(|s| archsig_eval::EvalError::interrupted(s, "operation guard derivation"))?;
        let ent_params: Vec<(&String, &str)> = op
            .params
            .iter()
            .filter_map(|(pn, pt)| resolve_entity_type_name(pt).map(|tq| (pn, tq)))
            .collect();
        let has_scalar = op.params.len() != ent_params.len();
        if ent_params.len() != 1 || has_scalar {
            omitted.push(OmittedTestCase {
                law_decl: op.qname.clone(),
                category: "operation_guard_and_transition".to_owned(),
                reason_code: "multi_or_scalar_param_operation".to_owned(),
                detail: format!(
                    "operation `{}` takes {} total param(s) ({} entity); single-entity operation derivation skipped",
                    op.qname,
                    op.params.len(),
                    ent_params.len()
                ),
            });
            continue;
        }
        let (op_pname, op_ent_tq) = ent_params[0];
        let matching_op_subjects: Vec<(&String, &archsig_ir::model::IrSubject)> = snap
            .subjects
            .iter()
            .filter(|(_, s)| type_qname_matches(&s.type_qname, op_ent_tq))
            .map(|(k, s)| (k, s.as_ref()))
            .collect();
        if matching_op_subjects.is_empty() {
            omitted.push(OmittedTestCase {
                law_decl: op.qname.clone(),
                category: "operation_guard_and_transition".to_owned(),
                reason_code: "no_matching_subject".to_owned(),
                detail: format!(
                    "no subject of type `{op_ent_tq}` found in snapshot `{snap_id}` for operation `{}`",
                    op.qname
                ),
            });
            continue;
        }
        let same_entity_invs = collect_relevant_invs_for_type(oracle_invs, op_ent_tq);
        let op_subjects: &[(&String, &archsig_ir::model::IrSubject)] = if all_subjects {
            &matching_op_subjects
        } else {
            &matching_op_subjects[..1]
        };

        for &(base_sid, base_subj) in op_subjects {
            let anchors = collect_subject_anchors(ctx, base_subj);

            let Some(when_expr) = &op.when_expr else {
                // ガードなし操作: スナップショット上で実行して事後状態を検算
                if let Some((post_ov, post_violated)) = simulate_operation_step(
                    ctx,
                    snap_id,
                    snap,
                    base_sid,
                    op,
                    op_pname,
                    None,
                    &same_entity_invs,
                    oracle_invs,
                    &mut missing_slots,
                )? {
                    let expected = if post_violated.is_empty() {
                        "established"
                    } else {
                        "refuted"
                    };
                    let given = snapshot_subject_display(snap, base_sid, None);
                    let post_summary = format_post_state_summary(&post_ov);
                    let obs_slots: Vec<String> = op
                        .mutated_fields
                        .iter()
                        .chain(op.read_fields.iter())
                        .filter(|(tq, _)| type_qname_matches(tq, &base_subj.type_qname))
                        .map(|(_, f)| format!("{base_sid}.{f}"))
                        .collect::<BTreeSet<_>>()
                        .into_iter()
                        .collect();
                    let id = format!("TC-{:02}", next_id_num);
                    next_id_num += 1;
                    cases.push(DerivedTestCase {
                        id,
                        category: "transition_sequence".to_owned(),
                        law_decl: op.qname.clone(),
                        subject_id: Some(base_sid.clone()),
                        given,
                        given_overlay: BTreeMap::new(),
                        when: format!("execute {}({base_sid})", op.name),
                        then_expected_verdict: expected.to_owned(),
                        then_detail: if post_violated.is_empty() {
                            format!(
                                "post-state ({post_summary}) after `{}` satisfies all checked invariants on `{base_sid}`",
                                op.qname
                            )
                        } else {
                            format!(
                                "post-state ({post_summary}) after `{}` violates: {}",
                                op.qname,
                                post_violated.join(", ")
                            )
                        },
                        violated_invariants: post_violated,
                        observed_slots: obs_slots,
                        source_anchors: anchors,
                        evaluator_verified: true,
                    });
                } else {
                    omitted.push(OmittedTestCase {
                        law_decl: op.qname.clone(),
                        category: "transition_sequence".to_owned(),
                        reason_code: "operation_step_undetermined".to_owned(),
                        detail: format!(
                            "unguarded operation `{}` could not be evaluated on `{snap_id}` due to unobserved or undetermined post-state",
                            op.qname
                        ),
                    });
                }
                continue;
            };

            // ガード付き操作: `when` 式から全関与スロットの境界点を抽出して guard_pass / guard_reject を導出
            let mut guard_cands: Vec<ExtractedPoint> = Vec::new();
            let mut had_unbounded = false;
            let mut local_missing = BTreeSet::new();
            let op_init_env = subject_eval_env(snap_id, base_sid, op_pname);
            let op_init_let_deps = BTreeMap::new();
            extract_boundary_candidates_from_expr(
                ctx,
                snap_id,
                base_sid,
                base_subj,
                op_pname,
                &op_init_env,
                &op_init_let_deps,
                when_expr,
                &mut guard_cands,
                &mut had_unbounded,
                &mut local_missing,
            )?;
            missing_slots.extend(local_missing.iter().cloned());

            // 関与スロット単位で guard_pass / guard_reject を追跡（複数条件ガードの残りフィールド欠落を防止）
            let mut guard_slots: BTreeSet<(String, String)> = BTreeSet::new();
            let mut pass_slots: BTreeSet<(String, String)> = BTreeSet::new();
            let mut reject_slots: BTreeSet<(String, String)> = BTreeSet::new();
            let mut any_pass_emitted = false;
            let mut any_reject_emitted = false;
            let mut had_undetermined_probe = false;

            // 導出した全重複排除済み境界・同値類候補を評価し、末尾のベーススナップショット自体は未到達時のフォールバックのみに使用する
            type GuardProbeOverlay = (Option<(String, String, IrValue)>, SnapshotOverlay);
            let mut probe_overlays: Vec<GuardProbeOverlay> = Vec::new();
            let mut seen_gc: BTreeSet<(String, String, String)> = BTreeSet::new();
            for (tsid, fld, val, _) in guard_cands {
                guard_slots.insert((tsid.clone(), fld.clone()));
                if seen_gc.insert((tsid.clone(), fld.clone(), format_ir_value(&val))) {
                    let mut ov = SnapshotOverlay::for_snapshot(snap_id);
                    ov.insert_known((tsid.clone(), fld.clone()), val.clone());
                    probe_overlays.push((Some((tsid, fld, val)), ov));
                }
            }
            probe_overlays.push((None, SnapshotOverlay::for_snapshot(snap_id)));

            for (mut_info, ov) in probe_overlays {
                let slot_key = mut_info.as_ref().map(|(ts, f, _)| (ts.clone(), f.clone()));
                let want_pass = match &slot_key {
                    Some(_) => true,
                    None => !any_pass_emitted,
                };
                let want_reject = match &slot_key {
                    Some(_) => true,
                    None => !any_reject_emitted,
                };
                if !want_pass && !want_reject {
                    continue;
                }

                let guard_res =
                    eval_operation_guard(ctx, snap_id, base_sid, op_pname, when_expr, &ov)?;
                match guard_res {
                    GuardEval::True if want_pass => {
                        if let Some((_post_ov, post_violated)) = simulate_operation_step(
                            ctx,
                            snap_id,
                            snap,
                            base_sid,
                            op,
                            op_pname,
                            Some(&ov),
                            &same_entity_invs,
                            oracle_invs,
                            &mut local_missing,
                        )? {
                            any_pass_emitted = true;
                            if let Some(k) = slot_key {
                                pass_slots.insert(k);
                            }
                            let mut given = snapshot_subject_display(snap, base_sid, Some(&ov));
                            let mut given_ov = BTreeMap::new();
                            let mut when_str = format!("execute {}({base_sid})", op.name);
                            let mut obs_set: BTreeSet<String> = op
                                .read_fields
                                .iter()
                                .chain(op.mutated_fields.iter())
                                .filter(|(tq, _)| type_qname_matches(tq, &base_subj.type_qname))
                                .map(|(_, f)| format!("{base_sid}.{f}"))
                                .collect();
                            if let Some((tsid, fld, val)) = mut_info {
                                if tsid != *base_sid {
                                    given.insert(format!("{tsid}.{fld}"), format_ir_value(&val));
                                }
                                obs_set.insert(format!("{tsid}.{fld}"));
                                when_str = format!(
                                    "set {tsid}.{fld} = {}; execute {}({base_sid})",
                                    format_ir_value(&val),
                                    op.name
                                );
                                given_ov.insert((tsid, fld), val);
                            }
                            let expected = if post_violated.is_empty() {
                                "established"
                            } else {
                                "refuted"
                            };
                            let id = format!("TC-{:02}", next_id_num);
                            next_id_num += 1;
                            cases.push(DerivedTestCase {
                                id,
                                category: "guard_pass".to_owned(),
                                law_decl: op.qname.clone(),
                                subject_id: Some(base_sid.clone()),
                                given,
                                given_overlay: given_ov,
                                when: when_str,
                                then_expected_verdict: expected.to_owned(),
                                then_detail: if post_violated.is_empty() {
                                    format!(
                                        "`{}` guard passes and post-state preserves all checked invariants on `{base_sid}`",
                                        op.qname
                                    )
                                } else {
                                    format!(
                                        "`{}` guard passes but post-state violates: {}",
                                        op.qname,
                                        post_violated.join(", ")
                                    )
                                },
                                violated_invariants: post_violated,
                                observed_slots: obs_set.into_iter().collect(),
                                source_anchors: anchors.clone(),
                                evaluator_verified: true,
                            });
                        } else {
                            had_undetermined_probe = true;
                        }
                    }
                    GuardEval::False if want_reject => {
                        any_reject_emitted = true;
                        if let Some(k) = slot_key {
                            reject_slots.insert(k);
                        }
                        let mut given = snapshot_subject_display(snap, base_sid, Some(&ov));
                        let mut given_ov = BTreeMap::new();
                        let mut when_str = format!("attempt {}({base_sid})", op.name);
                        let mut obs_set: BTreeSet<String> = op
                            .read_fields
                            .iter()
                            .filter(|(tq, _)| type_qname_matches(tq, &base_subj.type_qname))
                            .map(|(_, f)| format!("{base_sid}.{f}"))
                            .collect();
                        if let Some((tsid, fld, val)) = mut_info {
                            if tsid != *base_sid {
                                given.insert(format!("{tsid}.{fld}"), format_ir_value(&val));
                            }
                            obs_set.insert(format!("{tsid}.{fld}"));
                            when_str = format!(
                                "set {tsid}.{fld} = {}; attempt {}({base_sid})",
                                format_ir_value(&val),
                                op.name
                            );
                            given_ov.insert((tsid, fld), val);
                        }
                        let id = format!("TC-{:02}", next_id_num);
                        next_id_num += 1;
                        cases.push(DerivedTestCase {
                            id,
                            category: "guard_reject".to_owned(),
                            law_decl: op.qname.clone(),
                            subject_id: Some(base_sid.clone()),
                            given,
                            given_overlay: given_ov,
                            when: when_str,
                            then_expected_verdict: "guard_rejected".to_owned(),
                            then_detail: format!(
                                "`{}` `when` guard evaluates to false; operation must be rejected",
                                op.qname
                            ),
                            violated_invariants: Vec::new(),
                            observed_slots: obs_set.into_iter().collect(),
                            source_anchors: anchors.clone(),
                            evaluator_verified: true,
                        });
                    }
                    GuardEval::Missing(ms) => {
                        had_undetermined_probe = true;
                        local_missing.extend(ms);
                    }
                    _ => {}
                }
            }
            missing_slots.extend(local_missing.iter().cloned());

            let unreached_guard_slots: Vec<String> = guard_slots
                .iter()
                .filter(|k| !pass_slots.contains(*k) || !reject_slots.contains(*k))
                .map(|(s, f)| format!("{s}.{f}"))
                .collect();
            if !any_pass_emitted
                || !any_reject_emitted
                || !unreached_guard_slots.is_empty()
                || had_unbounded
                || had_undetermined_probe
            {
                let missing_kind = match (any_pass_emitted, any_reject_emitted) {
                    (false, false) => "guard_pass_and_reject",
                    (false, true) => "guard_pass",
                    (true, false) => "guard_reject",
                    (true, true) if !unreached_guard_slots.is_empty() => {
                        "guard_partial_field_coverage"
                    }
                    (true, true) if had_undetermined_probe => "guard_partial_undetermined_probe",
                    (true, true) => "guard_partial_unbounded_predicate",
                };
                let reason_code = if !local_missing.is_empty() {
                    "unobserved_dependency"
                } else if had_undetermined_probe {
                    "operation_step_undetermined"
                } else if had_unbounded
                    && any_pass_emitted
                    && any_reject_emitted
                    && unreached_guard_slots.is_empty()
                {
                    "partial_unbounded_or_nonlinear_predicate"
                } else if had_unbounded {
                    "unbounded_or_nonlinear_predicate"
                } else {
                    "guard_branch_not_reached"
                };
                let slot_note = if unreached_guard_slots.is_empty() {
                    String::new()
                } else {
                    format!(" [slots: {}]", unreached_guard_slots.join(", "))
                };
                omitted.push(OmittedTestCase {
                    law_decl: op.qname.clone(),
                    category: missing_kind.to_owned(),
                    reason_code: reason_code.to_owned(),
                    detail: format!(
                        "could not derive `{missing_kind}` case for guarded operation `{}` on `{base_sid}` ({reason_code}){slot_note}",
                        op.qname
                    ),
                });
            }
        }
    }

    // --- 4. B8: 操作列 BFS による最小到達遷移列（最大 3 ステップ、状態上限 64） ---
    derive_minimal_transition_sequences(
        ctx,
        snap_id,
        snap,
        target_ops,
        oracle_invs,
        &mut cases,
        &mut missing_slots,
        &mut next_id_num,
    )?;

    Ok(DerivedTestSuite {
        cases,
        omitted,
        missing_slots,
        resource_limit_hit,
    })
}

fn format_post_state_summary(post_map: &BTreeMap<(String, String), IrValue>) -> String {
    if post_map.is_empty() {
        return "unchanged".to_owned();
    }
    post_map
        .iter()
        .map(|((s, f), v)| format!("{s}.{f}={}", format_ir_value(v)))
        .collect::<Vec<_>>()
        .join(", ")
}

pub(crate) enum GuardEval {
    True,
    False,
    Missing(BTreeSet<SlotKey>),
}

fn subject_eval_env(snap_id: &str, sid: &str, pname: &str) -> BTreeMap<String, EvalVal> {
    BTreeMap::from([(
        pname.to_owned(),
        EvalVal::Known(IrValue::SubjectRef {
            snapshot: snap_id.to_owned(),
            subject: sid.to_owned(),
        }),
    )])
}

fn collect_relevant_invs_for_type<'a>(
    oracle_invs: &[&'a IrInvariant],
    ent_tq: &str,
) -> Vec<&'a IrInvariant> {
    oracle_invs
        .iter()
        .copied()
        .filter(|inv| {
            inv.entity_params.is_empty()
                || inv.entity_params.iter().any(|(_, ty)| {
                    resolve_entity_type_name(ty).is_some_and(|tq| type_qname_matches(tq, ent_tq))
                })
                || inv
                    .support_fields
                    .iter()
                    .any(|(tq, _)| type_qname_matches(tq, ent_tq))
        })
        .collect()
}

pub(crate) fn evaluate_entity_invariants_for_subject(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    sid: &str,
    invs: &[&IrInvariant],
    overlay: Option<&SnapshotOverlay>,
) -> archsig_eval::EvalResult<Vec<archsig_eval::verify_eval::InvariantEvalOutcome>> {
    let subj_type = ctx
        .ir
        .object_model
        .snapshots
        .get(snap_id)
        .and_then(|s| s.subjects.get(sid))
        .map(|s| s.type_qname.as_str())
        .unwrap_or("");
    let mut out = Vec::with_capacity(invs.len());
    for inv in invs {
        let matching_params: Vec<&str> = inv
            .entity_params
            .iter()
            .filter_map(|(pn, ty)| {
                resolve_entity_type_name(ty)
                    .filter(|tq| type_qname_matches(tq, subj_type))
                    .map(|_| pn.as_str())
            })
            .collect();
        if matching_params.is_empty() {
            // `Ref<T>` 経由の他エンティティ不変条件または 0 引数全称不変条件
            let recs = evaluate_invariants(
                ctx.ir,
                &VerifyEvalOptions {
                    snapshot: Some(snap_id.to_owned()),
                    targets: vec![inv.qname.clone()],
                    bindings: BTreeMap::new(),
                    overlay: overlay.cloned(),
                    excluded_subjects: None,
                },
                Some(ctx.control),
            )?;
            out.extend(recs);
        } else if matching_params.len() == 1 {
            // 単一エンティティ不変条件（完全束縛）または複数エンティティ不変条件（対象引数のみ部分束縛）
            let mut bindings = BTreeMap::new();
            bindings.insert(
                matching_params[0].to_owned(),
                (snap_id.to_owned(), sid.to_owned()),
            );
            let recs = evaluate_invariants(
                ctx.ir,
                &VerifyEvalOptions {
                    snapshot: Some(snap_id.to_owned()),
                    targets: vec![inv.qname.clone()],
                    bindings,
                    overlay: overlay.cloned(),
                    excluded_subjects: None,
                },
                Some(ctx.control),
            )?;
            out.extend(recs);
        } else {
            // 同一エンティティ型の引数を複数持つ不変条件（例: `(a: Account, b: Account)`）:
            // 各引数位置へ `sid` を部分束縛した結果を Refuted > Undetermined > Established で統合する。
            let mut merged: Option<archsig_eval::verify_eval::InvariantEvalOutcome> = None;
            let mut merged_missing: BTreeSet<SlotKey> = BTreeSet::new();
            for pname in matching_params {
                let mut bindings = BTreeMap::new();
                bindings.insert(pname.to_owned(), (snap_id.to_owned(), sid.to_owned()));
                let recs = evaluate_invariants(
                    ctx.ir,
                    &VerifyEvalOptions {
                        snapshot: Some(snap_id.to_owned()),
                        targets: vec![inv.qname.clone()],
                        bindings,
                        overlay: overlay.cloned(),
                        excluded_subjects: None,
                    },
                    Some(ctx.control),
                )?;
                for rec in recs {
                    if let InvariantStatus::Undetermined {
                        missing_slots: ms, ..
                    } = &rec.status
                    {
                        merged_missing.extend(ms.iter().cloned());
                    }
                    let replace = match (&merged, &rec.status) {
                        (None, _) => true,
                        (Some(cur), InvariantStatus::Refuted { .. }) => {
                            !matches!(cur.status, InvariantStatus::Refuted { .. })
                        }
                        (Some(cur), InvariantStatus::Undetermined { .. }) => {
                            matches!(cur.status, InvariantStatus::Established { .. })
                        }
                        (Some(_), InvariantStatus::Established { .. }) => false,
                    };
                    if replace {
                        merged = Some(rec);
                    }
                }
            }
            if let Some(mut final_rec) = merged {
                if let InvariantStatus::Undetermined {
                    ref mut missing_slots,
                    ..
                } = final_rec.status
                {
                    missing_slots.extend(merged_missing);
                }
                out.push(final_rec);
            }
        }
    }
    Ok(out)
}

pub(crate) fn eval_operation_guard(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    sid: &str,
    pname: &str,
    when_expr: &TypedExpr,
    overlay: &SnapshotOverlay,
) -> archsig_eval::EvalResult<GuardEval> {
    let ev_ctx = EvalCtx {
        ir: ctx.ir,
        snapshot_id: snap_id,
        overlay: Some(overlay),
        post_overlay: None,
        control: Some(ctx.control),
        excluded_subjects: None,
    };
    let env = subject_eval_env(snap_id, sid, pname);
    let mut trace = EvalTrace::default();
    match eval_expr(&ev_ctx, when_expr, &env, &mut trace, 0)? {
        EvalVal::Known(IrValue::Bool(true)) => Ok(GuardEval::True),
        EvalVal::Known(IrValue::Bool(false)) => Ok(GuardEval::False),
        EvalVal::Unknown { missing_slots } => Ok(GuardEval::Missing(missing_slots)),
        EvalVal::Known(other) => Err(archsig_eval::EvalError::invalid(format!(
            "operation `when` guard evaluated to non-Bool value `{}`",
            format_ir_value(&other)
        ))),
    }
}

type SlotAssignMap = BTreeMap<(String, String), IrValue>;
type OpSimOutcome = (SlotAssignMap, Vec<String>);

fn type_contains_ref_or_entity(ty: &ResolvedType) -> bool {
    match ty {
        ResolvedType::Ref(_) | ResolvedType::Entity(_) | ResolvedType::Owned { .. } => true,
        ResolvedType::Tuple(items) => items.iter().any(type_contains_ref_or_entity),
        ResolvedType::List(inner) | ResolvedType::Set(inner) | ResolvedType::Option(inner) => {
            type_contains_ref_or_entity(inner)
        }
        ResolvedType::Map(k, v) => type_contains_ref_or_entity(k) || type_contains_ref_or_entity(v),
        ResolvedType::Fn { params, ret } => {
            params.iter().any(type_contains_ref_or_entity) || type_contains_ref_or_entity(ret)
        }
        ResolvedType::Unit
        | ResolvedType::Bool
        | ResolvedType::Text
        | ResolvedType::Z
        | ResolvedType::Q
        | ResolvedType::Fp(_)
        | ResolvedType::Data(_)
        | ResolvedType::Arrow(_) => false,
    }
}

fn expr_may_reference_other_subjects(ctx: &CompileCtx<'_>, expr: &TypedExpr, depth: usize) -> bool {
    if depth >= 8 {
        return true;
    }
    match &expr.kind {
        TypedExprKind::Quant { .. } | TypedExprKind::OwnedAll { .. } => true,
        TypedExprKind::FnCall { .. } => true,
        TypedExprKind::ViewCall { view_qname, args } => {
            if args
                .iter()
                .any(|a| expr_may_reference_other_subjects(ctx, a, depth + 1))
            {
                return true;
            }
            match ctx.ir.visibility_cover.views.get(view_qname) {
                Some(v) => expr_may_reference_other_subjects(ctx, &v.body, depth + 1),
                None => true,
            }
        }
        TypedExprKind::FieldAccess { target, .. } => {
            type_contains_ref_or_entity(&expr.ty)
                || expr_may_reference_other_subjects(ctx, target, depth + 1)
        }
        TypedExprKind::Some(inner)
        | TypedExprKind::Count(inner)
        | TypedExprKind::Sum(inner)
        | TypedExprKind::Rem { expr: inner, .. }
        | TypedExprKind::TupleIndex { target: inner, .. }
        | TypedExprKind::Pow { base: inner, .. }
        | TypedExprKind::Unary { expr: inner, .. } => {
            expr_may_reference_other_subjects(ctx, inner, depth + 1)
        }
        TypedExprKind::Ctor { args, .. }
        | TypedExprKind::Tuple(args)
        | TypedExprKind::ListLit(args)
        | TypedExprKind::SetLit(args) => args
            .iter()
            .any(|a| expr_may_reference_other_subjects(ctx, a, depth + 1)),
        TypedExprKind::ListComp {
            elem, iter, filter, ..
        }
        | TypedExprKind::SetComp {
            elem, iter, filter, ..
        } => {
            expr_may_reference_other_subjects(ctx, elem, depth + 1)
                || expr_may_reference_other_subjects(ctx, iter, depth + 1)
                || filter
                    .as_ref()
                    .is_some_and(|f| expr_may_reference_other_subjects(ctx, f, depth + 1))
        }
        TypedExprKind::Index { target, index } => {
            expr_may_reference_other_subjects(ctx, target, depth + 1)
                || expr_may_reference_other_subjects(ctx, index, depth + 1)
        }
        TypedExprKind::Binary { lhs, rhs, .. } => {
            expr_may_reference_other_subjects(ctx, lhs, depth + 1)
                || expr_may_reference_other_subjects(ctx, rhs, depth + 1)
        }
        TypedExprKind::Let { value, body, .. } => {
            expr_may_reference_other_subjects(ctx, value, depth + 1)
                || expr_may_reference_other_subjects(ctx, body, depth + 1)
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_may_reference_other_subjects(ctx, cond, depth + 1)
                || expr_may_reference_other_subjects(ctx, then_branch, depth + 1)
                || expr_may_reference_other_subjects(ctx, else_branch, depth + 1)
        }
        TypedExprKind::Match { scrutinee, arms } => {
            expr_may_reference_other_subjects(ctx, scrutinee, depth + 1)
                || arms
                    .iter()
                    .any(|arm| expr_may_reference_other_subjects(ctx, &arm.body, depth + 1))
        }
        TypedExprKind::Unit
        | TypedExprKind::Bool(_)
        | TypedExprKind::String(_)
        | TypedExprKind::Int(_)
        | TypedExprKind::Rat { .. }
        | TypedExprKind::Fp { .. }
        | TypedExprKind::None
        | TypedExprKind::Var(_) => false,
    }
}

fn invariant_may_reference_other_subjects(ctx: &CompileCtx<'_>, inv: &IrInvariant) -> bool {
    if inv.entity_params.len() != 1 {
        return true;
    }
    for (sup_tq, sup_fld) in &inv.support_fields {
        let is_ref_field = ctx
            .ir
            .object_model
            .entities
            .iter()
            .find(|(k, _)| type_qname_matches(k, sup_tq))
            .and_then(|(_, ent)| ent.fields.iter().find(|f| f.name == *sup_fld))
            .is_some_and(|f| type_contains_ref_or_entity(&f.ty));
        if is_ref_field {
            return true;
        }
    }
    expr_may_reference_other_subjects(ctx, &inv.body, 0)
        || inv
            .when_expr
            .as_ref()
            .is_some_and(|w| expr_may_reference_other_subjects(ctx, w, 0))
}

fn evaluate_invariants_for_overlay(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    snap: &IrSnapshot,
    base_sid: &str,
    same_entity_invs: &[&IrInvariant],
    oracle_invs: &[&IrInvariant],
    ov: &SnapshotOverlay,
) -> archsig_eval::EvalResult<Vec<archsig_eval::verify_eval::InvariantEvalOutcome>> {
    let mut eval_out = Vec::new();
    let mut global_evaluated: BTreeSet<&str> = BTreeSet::new();
    let mut local_base: Vec<&IrInvariant> = Vec::new();

    for &inv in same_entity_invs {
        if invariant_may_reference_other_subjects(ctx, inv) {
            if global_evaluated.insert(inv.qname.as_str()) {
                let recs = evaluate_invariants(
                    ctx.ir,
                    &VerifyEvalOptions {
                        snapshot: Some(snap_id.to_owned()),
                        targets: vec![inv.qname.clone()],
                        bindings: BTreeMap::new(),
                        overlay: Some(ov.clone()),
                        excluded_subjects: None,
                    },
                    Some(ctx.control),
                )?;
                eval_out.extend(recs);
            }
        } else {
            local_base.push(inv);
        }
    }
    if !local_base.is_empty() {
        let base_out =
            evaluate_entity_invariants_for_subject(ctx, snap_id, base_sid, &local_base, Some(ov))?;
        eval_out.extend(base_out);
    }

    let mut other_sids: BTreeSet<&str> = BTreeSet::new();
    for (tsid, _) in ov.override_keys() {
        if tsid != base_sid {
            other_sids.insert(tsid.as_str());
        }
    }
    for tsid in other_sids {
        if let Some(ref_subj) = snap.subjects.get(tsid) {
            let ref_invs = collect_relevant_invs_for_type(oracle_invs, &ref_subj.type_qname);
            let mut local_ref: Vec<&IrInvariant> = Vec::new();
            for inv in ref_invs {
                if invariant_may_reference_other_subjects(ctx, inv) {
                    if global_evaluated.insert(inv.qname.as_str()) {
                        let recs = evaluate_invariants(
                            ctx.ir,
                            &VerifyEvalOptions {
                                snapshot: Some(snap_id.to_owned()),
                                targets: vec![inv.qname.clone()],
                                bindings: BTreeMap::new(),
                                overlay: Some(ov.clone()),
                                excluded_subjects: None,
                            },
                            Some(ctx.control),
                        )?;
                        eval_out.extend(recs);
                    }
                } else {
                    local_ref.push(inv);
                }
            }
            if !local_ref.is_empty() {
                let ref_out = evaluate_entity_invariants_for_subject(
                    ctx,
                    snap_id,
                    tsid,
                    &local_ref,
                    Some(ov),
                )?;
                eval_out.extend(ref_out);
            }
        }
    }
    Ok(eval_out)
}

#[allow(clippy::too_many_arguments)]
fn simulate_operation_step(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    snap: &IrSnapshot,
    sid: &str,
    op: &IrOperation,
    pname: &str,
    pre_overlay: Option<&SnapshotOverlay>,
    same_entity_invs: &[&IrInvariant],
    oracle_invs: &[&IrInvariant],
    missing_slots: &mut BTreeSet<SlotKey>,
) -> archsig_eval::EvalResult<Option<OpSimOutcome>> {
    let ev_ctx = EvalCtx {
        ir: ctx.ir,
        snapshot_id: snap_id,
        overlay: pre_overlay,
        post_overlay: None,
        control: Some(ctx.control),
        excluded_subjects: None,
    };
    let env = subject_eval_env(snap_id, sid, pname);
    let mut post_ov = pre_overlay
        .cloned()
        .unwrap_or_else(|| SnapshotOverlay::for_snapshot(snap_id));
    let mut post_map = BTreeMap::new();
    for pa in &op.post_assigns {
        let mut trace = EvalTrace::default();
        match eval_expr(&ev_ctx, &pa.value, &env, &mut trace, 0)? {
            EvalVal::Known(val) => {
                post_ov.insert_known((sid.to_owned(), pa.field.clone()), val.clone());
                post_map.insert((sid.to_owned(), pa.field.clone()), val);
            }
            EvalVal::Unknown { missing_slots: ms } => {
                missing_slots.extend(ms);
                return Ok(None);
            }
        }
    }
    let eval_out = evaluate_invariants_for_overlay(
        ctx,
        snap_id,
        snap,
        sid,
        same_entity_invs,
        oracle_invs,
        &post_ov,
    )?;
    let mut violated_set = BTreeSet::new();
    for rec in &eval_out {
        match &rec.status {
            InvariantStatus::Refuted { .. } => {
                violated_set.insert(rec.qname.clone());
            }
            InvariantStatus::Undetermined {
                missing_slots: ms, ..
            } => {
                missing_slots.extend(ms.iter().cloned());
                return Ok(None);
            }
            InvariantStatus::Established { .. } => {}
        }
    }
    Ok(Some((post_map, violated_set.into_iter().collect())))
}

#[allow(clippy::too_many_arguments)]
fn derive_minimal_transition_sequences(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    snap: &IrSnapshot,
    target_ops: &[&IrOperation],
    target_invs: &[&IrInvariant],
    cases: &mut Vec<DerivedTestCase>,
    missing_slots: &mut BTreeSet<SlotKey>,
    next_id_num: &mut usize,
) -> archsig_eval::EvalResult<()> {
    // 同一エンティティ上の単一エンティティ操作群で 2 ステップ以上の到達遷移列（またはガード遷移到達）を探索
    let mut ops_by_ent: BTreeMap<String, Vec<(&IrOperation, &str)>> = BTreeMap::new();
    for op in target_ops {
        if op.params.len() == 1
            && let Some(tq) = resolve_entity_type_name(&op.params[0].1)
        {
            ops_by_ent
                .entry(tq.to_owned())
                .or_default()
                .push((op, op.params[0].0.as_str()));
        }
    }
    for (ent_tq, ops) in ops_by_ent {
        if ops.len() < 2 {
            continue;
        }
        let Some((base_sid, base_subj)) = snap
            .subjects
            .iter()
            .find(|(_, s)| type_qname_matches(&s.type_qname, &ent_tq))
        else {
            continue;
        };
        let anchors = collect_subject_anchors(ctx, base_subj);
        let same_entity_invs = collect_relevant_invs_for_type(target_invs, &ent_tq);
        let init_ov = SnapshotOverlay::for_snapshot(snap_id);
        let mut queue: VecDeque<(SnapshotOverlay, Vec<String>, SlotAssignMap)> = VecDeque::new();
        let mut visited: BTreeSet<String> = BTreeSet::new();
        let init_key = overlay_state_key(snap, base_sid, &init_ov);
        visited.insert(init_key);
        queue.push_back((init_ov, Vec::new(), BTreeMap::new()));

        let mut covered_multi_step = false;
        let max_states = 64usize;
        let max_depth = 3usize;
        while let Some((cur_ov, path, acc_post)) = queue.pop_front() {
            ctx.control
                .checkpoint(Checkpoint::FiniteIteration)
                .map_err(|s| {
                    archsig_eval::EvalError::interrupted(s, "transition sequence derivation")
                })?;
            if path.len() >= max_depth || visited.len() >= max_states || covered_multi_step {
                break;
            }
            for &(op, pname) in &ops {
                if let Some(w) = &op.when_expr {
                    match eval_operation_guard(ctx, snap_id, base_sid, pname, w, &cur_ov)? {
                        GuardEval::True => {}
                        GuardEval::False => continue,
                        GuardEval::Missing(ms) => {
                            missing_slots.extend(ms);
                            continue;
                        }
                    }
                }
                let Some((post_map, post_violated)) = simulate_operation_step(
                    ctx,
                    snap_id,
                    snap,
                    base_sid,
                    op,
                    pname,
                    Some(&cur_ov),
                    &same_entity_invs,
                    target_invs,
                    missing_slots,
                )?
                else {
                    continue;
                };
                let mut next_ov = cur_ov.clone();
                let mut next_acc_post = acc_post.clone();
                for ((s, f), v) in &post_map {
                    next_ov.insert_known((s.clone(), f.clone()), v.clone());
                    next_acc_post.insert((s.clone(), f.clone()), v.clone());
                }
                let mut next_path = path.clone();
                next_path.push(op.name.clone());
                let skey = overlay_state_key(snap, base_sid, &next_ov);
                if next_path.len() >= 2 && !covered_multi_step {
                    covered_multi_step = true;
                    let given = snapshot_subject_display(snap, base_sid, None);
                    let post_summary = format_post_state_summary(&next_acc_post);
                    let expected = if post_violated.is_empty() {
                        "established"
                    } else {
                        "refuted"
                    };
                    let obs_slots: Vec<String> = next_acc_post
                        .keys()
                        .map(|(s, f)| format!("{s}.{f}"))
                        .collect();
                    let id = format!("TC-{:02}", *next_id_num);
                    *next_id_num += 1;
                    cases.push(DerivedTestCase {
                        id,
                        category: "transition_sequence".to_owned(),
                        law_decl: op.qname.clone(),
                        subject_id: Some(base_sid.clone()),
                        given,
                        given_overlay: BTreeMap::new(),
                        when: format!("sequence [{}] on {base_sid}", next_path.join(" -> ")),
                        then_expected_verdict: expected.to_owned(),
                        then_detail: if post_violated.is_empty() {
                            format!(
                                "multi-step sequence [{}] (post: {post_summary}) final post-state satisfies all checked invariants on `{base_sid}`",
                                next_path.join(" -> ")
                            )
                        } else {
                            format!(
                                "multi-step sequence [{}] (post: {post_summary}) violates: {}",
                                next_path.join(" -> "),
                                post_violated.join(", ")
                            )
                        },
                        violated_invariants: post_violated,
                        observed_slots: obs_slots,
                        source_anchors: anchors.clone(),
                        evaluator_verified: true,
                    });
                    break;
                }
                if visited.insert(skey) && visited.len() < max_states {
                    queue.push_back((next_ov, next_path, next_acc_post));
                }
            }
        }
    }
    Ok(())
}

fn overlay_state_key(snap: &IrSnapshot, sid: &str, ov: &SnapshotOverlay) -> String {
    let disp = snapshot_subject_display(snap, sid, Some(ov));
    disp.into_iter()
        .map(|(k, v)| format!("{k}={v}"))
        .collect::<Vec<_>>()
        .join(";")
}

#[allow(clippy::too_many_arguments)]
fn check_exclusive_violation(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    snap: &IrSnapshot,
    sid: &str,
    same_entity_invs: &[&IrInvariant],
    oracle_invs: &[&IrInvariant],
    target_inv_qname: &str,
    ov: &SnapshotOverlay,
) -> archsig_eval::EvalResult<bool> {
    let eval_out = evaluate_invariants_for_overlay(
        ctx,
        snap_id,
        snap,
        sid,
        same_entity_invs,
        oracle_invs,
        ov,
    )?;
    let mut target_refuted = false;
    for rec in &eval_out {
        if rec.qname == target_inv_qname {
            if matches!(rec.status, InvariantStatus::Refuted { .. }) {
                target_refuted = true;
            } else {
                return Ok(false);
            }
        } else if !matches!(rec.status, InvariantStatus::Established { .. }) {
            return Ok(false);
        }
    }
    Ok(target_refuted)
}

#[derive(Clone, Debug, Default)]
struct ExprParamDeps {
    fields: BTreeSet<String>,
    opaque: bool,
}

#[allow(clippy::too_many_arguments)]
fn extract_boundary_candidates_from_expr(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    sid: &str,
    subj: &archsig_ir::model::IrSubject,
    pname: &str,
    local_env: &BTreeMap<String, EvalVal>,
    let_deps: &BTreeMap<String, ExprParamDeps>,
    expr: &TypedExpr,
    out: &mut Vec<ExtractedPoint>,
    had_unbounded: &mut bool,
    missing_slots: &mut BTreeSet<SlotKey>,
) -> archsig_eval::EvalResult<()> {
    match &expr.kind {
        TypedExprKind::Binary { op, lhs, rhs } => match op {
            BinaryOp::And | BinaryOp::Or | BinaryOp::Implies => {
                extract_boundary_candidates_from_expr(
                    ctx,
                    snap_id,
                    sid,
                    subj,
                    pname,
                    local_env,
                    let_deps,
                    lhs,
                    out,
                    had_unbounded,
                    missing_slots,
                )?;
                extract_boundary_candidates_from_expr(
                    ctx,
                    snap_id,
                    sid,
                    subj,
                    pname,
                    local_env,
                    let_deps,
                    rhs,
                    out,
                    had_unbounded,
                    missing_slots,
                )?;
            }
            BinaryOp::Eq
            | BinaryOp::NotEq
            | BinaryOp::Lt
            | BinaryOp::LtEq
            | BinaryOp::Gt
            | BinaryOp::GtEq
                if !try_extract_atomic_comparison(
                    ctx,
                    snap_id,
                    sid,
                    subj,
                    pname,
                    local_env,
                    let_deps,
                    *op,
                    lhs,
                    rhs,
                    out,
                    had_unbounded,
                    missing_slots,
                )? =>
            {
                *had_unbounded = true;
            }
            BinaryOp::In => {
                *had_unbounded = true;
            }
            _ => {}
        },
        TypedExprKind::Unary {
            op: UnaryOp::Not,
            expr: inner,
        } => {
            extract_boundary_candidates_from_expr(
                ctx,
                snap_id,
                sid,
                subj,
                pname,
                local_env,
                let_deps,
                inner,
                out,
                had_unbounded,
                missing_slots,
            )?;
        }
        TypedExprKind::FieldAccess {
            target,
            field,
            primed: false,
            ..
        } if matches!(&target.kind, TypedExprKind::Var(v) if v == pname) => {
            // Bare Bool field predicate (e.g., `a.enabled`)
            if matches!(expr.ty, ResolvedType::Bool) {
                if matches!(subj.fields.get(field), Some(FieldState::Missing { .. })) {
                    missing_slots.insert(SlotKey::new(snap_id, sid, field));
                }
                out.push((
                    sid.to_owned(),
                    field.clone(),
                    IrValue::Bool(true),
                    "boundary_on_point",
                ));
                out.push((
                    sid.to_owned(),
                    field.clone(),
                    IrValue::Bool(false),
                    "boundary_off_point",
                ));
            }
        }
        TypedExprKind::FieldAccess {
            target,
            field,
            primed: false,
            ..
        } if matches!(expr.ty, ResolvedType::Bool) => {
            if let TypedExprKind::FieldAccess {
                target: root_target,
                field: ref_fld,
                primed: false,
                ..
            } = &target.kind
                && matches!(&root_target.kind, TypedExprKind::Var(v) if v == pname)
            {
                match resolve_ref_subject_id(subj, ref_fld, snap_id) {
                    RefSubjectLookup::Found(ref_sid) => {
                        if ctx
                            .ir
                            .object_model
                            .snapshots
                            .get(snap_id)
                            .and_then(|sn| sn.subjects.get(&ref_sid))
                            .and_then(|rs| rs.fields.get(field))
                            .is_some_and(|fs| matches!(fs, FieldState::Missing { .. }))
                        {
                            missing_slots.insert(SlotKey::new(snap_id, &ref_sid, field));
                        }
                        out.push((
                            ref_sid.clone(),
                            field.clone(),
                            IrValue::Bool(true),
                            "boundary_on_point",
                        ));
                        out.push((
                            ref_sid,
                            field.clone(),
                            IrValue::Bool(false),
                            "boundary_off_point",
                        ));
                    }
                    RefSubjectLookup::Missing => {
                        missing_slots.insert(SlotKey::new(snap_id, sid, ref_fld));
                    }
                    RefSubjectLookup::Other => {
                        *had_unbounded = true;
                    }
                }
            } else {
                *had_unbounded = true;
            }
        }
        TypedExprKind::Match { scrutinee, arms } => {
            if let TypedExprKind::FieldAccess {
                target,
                field,
                primed: false,
                ..
            } = &scrutinee.kind
                && matches!(&target.kind, TypedExprKind::Var(v) if v == pname)
                && let ResolvedType::Data(dq) = &scrutinee.ty
                && let Some(data_decl) = ctx.ir.object_model.data_types.get(dq)
            {
                if matches!(subj.fields.get(field), Some(FieldState::Missing { .. })) {
                    missing_slots.insert(SlotKey::new(snap_id, sid, field));
                }
                for ctor in &data_decl.ctors {
                    if ctor.args.is_empty() {
                        out.push((
                            sid.to_owned(),
                            field.clone(),
                            IrValue::Ctor {
                                path: ctor.qname.clone(),
                                args: Vec::new(),
                            },
                            "enum_partition",
                        ));
                    } else {
                        *had_unbounded = true;
                    }
                }
            } else {
                *had_unbounded = true;
            }
            for arm in arms {
                let mut pat_vars = BTreeSet::new();
                collect_pattern_vars(&arm.pattern, &mut pat_vars);
                if pat_vars.is_empty() {
                    extract_boundary_candidates_from_expr(
                        ctx,
                        snap_id,
                        sid,
                        subj,
                        pname,
                        local_env,
                        let_deps,
                        &arm.body,
                        out,
                        had_unbounded,
                        missing_slots,
                    )?;
                } else {
                    *had_unbounded = true;
                    if pat_vars.contains(pname) {
                        continue;
                    }
                    let mut child_env = local_env.clone();
                    let mut child_let_deps = let_deps.clone();
                    for v in &pat_vars {
                        child_env.remove(v);
                        child_let_deps.remove(v);
                    }
                    extract_boundary_candidates_from_expr(
                        ctx,
                        snap_id,
                        sid,
                        subj,
                        pname,
                        &child_env,
                        &child_let_deps,
                        &arm.body,
                        out,
                        had_unbounded,
                        missing_slots,
                    )?;
                }
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            extract_boundary_candidates_from_expr(
                ctx,
                snap_id,
                sid,
                subj,
                pname,
                local_env,
                let_deps,
                cond,
                out,
                had_unbounded,
                missing_slots,
            )?;
            extract_boundary_candidates_from_expr(
                ctx,
                snap_id,
                sid,
                subj,
                pname,
                local_env,
                let_deps,
                then_branch,
                out,
                had_unbounded,
                missing_slots,
            )?;
            extract_boundary_candidates_from_expr(
                ctx,
                snap_id,
                sid,
                subj,
                pname,
                local_env,
                let_deps,
                else_branch,
                out,
                had_unbounded,
                missing_slots,
            )?;
        }
        TypedExprKind::Let { name, value, body } => {
            if name == pname {
                *had_unbounded = true;
            } else {
                let mut child_env = local_env.clone();
                let mut child_let_deps = let_deps.clone();
                let val_deps =
                    collect_expr_param_deps_root(ctx, &subj.type_qname, pname, let_deps, value);
                match eval_side_expr(ctx, snap_id, local_env, value, missing_slots)? {
                    Some(val) => {
                        child_env.insert(name.clone(), EvalVal::Known(val));
                        child_let_deps.insert(name.clone(), val_deps);
                    }
                    None => {
                        child_env.remove(name);
                        child_let_deps.remove(name);
                        *had_unbounded = true;
                    }
                }
                extract_boundary_candidates_from_expr(
                    ctx,
                    snap_id,
                    sid,
                    subj,
                    pname,
                    &child_env,
                    &child_let_deps,
                    body,
                    out,
                    had_unbounded,
                    missing_slots,
                )?;
            }
        }
        TypedExprKind::ViewCall { view_qname, args } => {
            if args.len() == 1
                && let TypedExprKind::Var(arg_var) = &args[0].kind
                && arg_var == pname
                && let Some(vdecl) = ctx.ir.visibility_cover.views.get(view_qname)
                && vdecl.params.len() == 1
            {
                let v_pname = &vdecl.params[0].0;
                let mut child_env = local_env.clone();
                if let Some(pv) = local_env.get(pname).cloned() {
                    child_env.insert(v_pname.clone(), pv);
                }
                extract_boundary_candidates_from_expr(
                    ctx,
                    snap_id,
                    sid,
                    subj,
                    v_pname,
                    &child_env,
                    &BTreeMap::new(),
                    &vdecl.body,
                    out,
                    had_unbounded,
                    missing_slots,
                )?;
            } else if matches!(expr.ty, ResolvedType::Bool) {
                *had_unbounded = true;
            }
        }
        TypedExprKind::Quant { .. } => {
            *had_unbounded = true;
        }
        TypedExprKind::Bool(_) => {}
        _ => {
            if matches!(expr.ty, ResolvedType::Bool) {
                *had_unbounded = true;
            }
        }
    }
    Ok(())
}

enum RefSubjectLookup {
    Found(String),
    Missing,
    Other,
}

fn resolve_ref_subject_id(
    subj: &archsig_ir::model::IrSubject,
    ref_fld: &str,
    snap_id: &str,
) -> RefSubjectLookup {
    match subj.fields.get(ref_fld) {
        Some(FieldState::Known { value, .. }) => match value.resolve_self_snap(snap_id).as_ref() {
            IrValue::SubjectRef { snapshot, subject } if snapshot == snap_id => {
                RefSubjectLookup::Found(subject.clone())
            }
            _ => RefSubjectLookup::Other,
        },
        Some(FieldState::Missing { .. }) => RefSubjectLookup::Missing,
        None => RefSubjectLookup::Other,
    }
}

fn match_one_hop_ref_field<'a>(expr: &'a TypedExpr, pname: &str) -> Option<(&'a str, &'a str)> {
    if let TypedExprKind::FieldAccess {
        target: inner_target,
        field: ref_target_fld,
        primed: false,
        ..
    } = &expr.kind
        && let TypedExprKind::FieldAccess {
            target: root_target,
            field: ref_fld,
            primed: false,
            ..
        } = &inner_target.kind
        && matches!(&root_target.kind, TypedExprKind::Var(v) if v == pname)
    {
        return Some((ref_fld.as_str(), ref_target_fld.as_str()));
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn try_extract_atomic_comparison(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    sid: &str,
    subj: &archsig_ir::model::IrSubject,
    pname: &str,
    local_env: &BTreeMap<String, EvalVal>,
    let_deps: &BTreeMap<String, ExprParamDeps>,
    op: BinaryOp,
    lhs: &TypedExpr,
    rhs: &TypedExpr,
    out: &mut Vec<ExtractedPoint>,
    had_unbounded: &mut bool,
    missing_slots: &mut BTreeSet<SlotKey>,
) -> archsig_eval::EvalResult<bool> {
    let flip = |b: BinaryOp| match b {
        BinaryOp::Lt => BinaryOp::Gt,
        BinaryOp::LtEq => BinaryOp::GtEq,
        BinaryOp::Gt => BinaryOp::Lt,
        BinaryOp::GtEq => BinaryOp::LtEq,
        other => other,
    };

    let mut case_a_skip_field: Option<&str> = None;
    let mut case_a_derived = false;

    // Case A: direct `p.field <op> rhs` or `lhs <op> p.field`
    if let Some((fld, eff_op, self_expr, other_expr)) = match (&lhs.kind, &rhs.kind) {
        (
            TypedExprKind::FieldAccess {
                target,
                field,
                primed: false,
                ..
            },
            _,
        ) if matches!(&target.kind, TypedExprKind::Var(v) if v == pname) => {
            Some((field.as_str(), op, lhs, rhs))
        }
        (
            _,
            TypedExprKind::FieldAccess {
                target,
                field,
                primed: false,
                ..
            },
        ) if matches!(&target.kind, TypedExprKind::Var(v) if v == pname) => {
            Some((field.as_str(), flip(op), rhs, lhs))
        }
        _ => None,
    } {
        // Case A1: 1-hop `Ref<T>` comparison `p.fld <op> p.ref_fld.ref_target_fld`
        if let Some((ref_fld, ref_target_fld)) = match_one_hop_ref_field(other_expr, pname) {
            if matches!(subj.fields.get(fld), Some(FieldState::Missing { .. })) {
                missing_slots.insert(SlotKey::new(snap_id, sid, fld));
            }
            match resolve_ref_subject_id(subj, ref_fld, snap_id) {
                RefSubjectLookup::Found(ref_sid) if ref_sid != sid => {
                    let before_len = out.len();
                    let other_val =
                        eval_side_expr(ctx, snap_id, local_env, other_expr, missing_slots)?;
                    let self_val =
                        eval_side_expr(ctx, snap_id, local_env, self_expr, missing_slots)?;
                    if let Some(ref ov) = other_val {
                        push_boundary_points_for_val(ctx, sid, fld, eff_op, ov, out, had_unbounded);
                    }
                    if let Some(ref sv) = self_val {
                        push_boundary_points_for_val(
                            ctx,
                            &ref_sid,
                            ref_target_fld,
                            flip(eff_op),
                            sv,
                            out,
                            had_unbounded,
                        );
                    }
                    return Ok(out.len() > before_len);
                }
                RefSubjectLookup::Missing => {
                    missing_slots.insert(SlotKey::new(snap_id, sid, ref_fld));
                    return Ok(false);
                }
                _ => {
                    return Ok(false);
                }
            }
        }

        // Case A2: `p.fld <op> other_expr` where `other_expr` does NOT depend on `fld` and is not opaque.
        // If `other_expr` depends on other fields of `p` (e.g., `o.amount <= o.limit`), do NOT early-return:
        // extract `fld` here and fall through to Case B so every other participating field is also extracted.
        let other_deps =
            collect_expr_param_deps_root(ctx, &subj.type_qname, pname, let_deps, other_expr);
        if !other_deps.opaque && !other_deps.fields.contains(fld) {
            if matches!(subj.fields.get(fld), Some(FieldState::Missing { .. })) {
                missing_slots.insert(SlotKey::new(snap_id, sid, fld));
            }
            let val = eval_side_expr(ctx, snap_id, local_env, other_expr, missing_slots)?;
            if let Some(bound_val) = val {
                let before_len = out.len();
                push_boundary_points_for_val(ctx, sid, fld, eff_op, &bound_val, out, had_unbounded);
                let derived_here = out.len() > before_len;
                if other_deps.fields.is_empty() {
                    return Ok(derived_here);
                }
                // Direct non-numeric two-field comparison `p.fld == p.fld2` (Bool / Data enum / Str):
                // extract both sides symmetrically and return.
                if let TypedExprKind::FieldAccess {
                    target: ot,
                    field: other_fld,
                    primed: false,
                    ..
                } = &other_expr.kind
                    && matches!(&ot.kind, TypedExprKind::Var(v) if v == pname)
                    && !matches!(bound_val, IrValue::Int(_) | IrValue::Rat(_))
                {
                    if let Some(self_val) =
                        eval_side_expr(ctx, snap_id, local_env, self_expr, missing_slots)?
                    {
                        push_boundary_points_for_val(
                            ctx,
                            sid,
                            other_fld,
                            flip(eff_op),
                            &self_val,
                            out,
                            had_unbounded,
                        );
                    }
                    return Ok(out.len() > before_len);
                }
                if derived_here {
                    case_a_skip_field = Some(fld);
                    case_a_derived = true;
                }
            } else if other_deps.fields.is_empty() {
                return Ok(false);
            }
        }
    } else if let Some(((ref_fld, ref_target_fld), eff_op, other_expr)) = match (
        match_one_hop_ref_field(lhs, pname),
        match_one_hop_ref_field(rhs, pname),
    ) {
        (Some(rf), None) => Some((rf, op, rhs)),
        (None, Some(rf)) => Some((rf, flip(op), lhs)),
        _ => None,
    } {
        // Case A3: 1-hop `Ref<T>` field compared against a constant / field-free expression (e.g., `o.acct.balance >= 0`)
        let other_deps =
            collect_expr_param_deps_root(ctx, &subj.type_qname, pname, let_deps, other_expr);
        if !other_deps.opaque && other_deps.fields.is_empty() {
            match resolve_ref_subject_id(subj, ref_fld, snap_id) {
                RefSubjectLookup::Found(ref_sid) => {
                    if ctx
                        .ir
                        .object_model
                        .snapshots
                        .get(snap_id)
                        .and_then(|sn| sn.subjects.get(&ref_sid))
                        .and_then(|rs| rs.fields.get(ref_target_fld))
                        .is_some_and(|fs| matches!(fs, FieldState::Missing { .. }))
                    {
                        missing_slots.insert(SlotKey::new(snap_id, &ref_sid, ref_target_fld));
                    }
                    if let Some(bound_val) =
                        eval_side_expr(ctx, snap_id, local_env, other_expr, missing_slots)?
                    {
                        let before_len = out.len();
                        push_boundary_points_for_val(
                            ctx,
                            &ref_sid,
                            ref_target_fld,
                            eff_op,
                            &bound_val,
                            out,
                            had_unbounded,
                        );
                        return Ok(out.len() > before_len);
                    }
                    return Ok(false);
                }
                RefSubjectLookup::Missing => {
                    missing_slots.insert(SlotKey::new(snap_id, sid, ref_fld));
                    return Ok(false);
                }
                RefSubjectLookup::Other => {
                    return Ok(false);
                }
            }
        }
    }

    // Case B: syntactically affine 1D form in each participating field `p.fld` (including self-referential affine forms like `i.x <= 10 - i.x`
    // and multi-field linear comparisons like `o.amount <= o.limit` or `o.amount <= o.limit - o.fee`),
    // rejecting nonlinear forms (`i.x == i.x * i.x`), opaque `pname` calls, and stale `let`-bound dependencies on `fld`.
    let lhs_deps = collect_expr_param_deps_root(ctx, &subj.type_qname, pname, let_deps, lhs);
    let rhs_deps = collect_expr_param_deps_root(ctx, &subj.type_qname, pname, let_deps, rhs);
    if lhs_deps.opaque || rhs_deps.opaque {
        if case_a_derived {
            *had_unbounded = true;
            return Ok(true);
        }
        return Ok(false);
    }
    let mut touched_fields = lhs_deps.fields;
    touched_fields.extend(rhs_deps.fields);
    if touched_fields.is_empty() {
        return Ok(case_a_derived);
    }

    let mut derived_any = case_a_derived;
    let mut skipped_non_affine = false;
    for fld in &touched_fields {
        if case_a_skip_field == Some(fld.as_str()) {
            continue;
        }
        if !is_syntactically_affine_in_field(ctx, &subj.type_qname, lhs, pname, fld, let_deps)
            || !is_syntactically_affine_in_field(ctx, &subj.type_qname, rhs, pname, fld, let_deps)
        {
            skipped_non_affine = true;
            continue;
        }
        let l_opt = eval_side_expr(ctx, snap_id, local_env, lhs, missing_slots)?;
        let r_opt = eval_side_expr(ctx, snap_id, local_env, rhs, missing_slots)?;
        if let (Some(lhs_val), Some(rhs_val)) = (l_opt, r_opt)
            && let Some(FieldState::Known { value: cur_f, .. }) = subj.fields.get(fld)
        {
            match (cur_f, &lhs_val, &rhs_val) {
                (IrValue::Int(cur_i), IrValue::Int(li), IrValue::Int(ri)) => {
                    let one = BigInt::from(1);
                    let f0 = li - ri;
                    let mut ov_step = SnapshotOverlay::for_snapshot(snap_id);
                    ov_step.insert_known((sid.to_owned(), fld.clone()), IrValue::Int(cur_i + &one));
                    let s_l = eval_side_expr_with_ov(
                        ctx,
                        snap_id,
                        local_env,
                        lhs,
                        Some(&ov_step),
                        missing_slots,
                    )?;
                    let s_r = eval_side_expr_with_ov(
                        ctx,
                        snap_id,
                        local_env,
                        rhs,
                        Some(&ov_step),
                        missing_slots,
                    )?;
                    let (Some(IrValue::Int(sl)), Some(IrValue::Int(sr))) = (s_l, s_r) else {
                        skipped_non_affine = true;
                        continue;
                    };
                    let f1 = sl - sr;
                    let slope = &f1 - &f0;
                    let zero = BigInt::from(0);
                    if slope == zero || (&f0 % &slope) != zero {
                        skipped_non_affine = true;
                        continue;
                    }
                    let target_i = cur_i - (&f0 / &slope);
                    let mut ov = SnapshotOverlay::for_snapshot(snap_id);
                    ov.insert_known(
                        (sid.to_owned(), fld.clone()),
                        IrValue::Int(target_i.clone()),
                    );
                    let ev_l = eval_side_expr_with_ov(
                        ctx,
                        snap_id,
                        local_env,
                        lhs,
                        Some(&ov),
                        missing_slots,
                    )?;
                    let ev_r = eval_side_expr_with_ov(
                        ctx,
                        snap_id,
                        local_env,
                        rhs,
                        Some(&ov),
                        missing_slots,
                    )?;
                    if ev_l.is_some() && ev_l == ev_r {
                        let mut ov_probe = SnapshotOverlay::for_snapshot(snap_id);
                        ov_probe.insert_known(
                            (sid.to_owned(), fld.clone()),
                            IrValue::Int(&target_i + &one),
                        );
                        let p_l = eval_side_expr_with_ov(
                            ctx,
                            snap_id,
                            local_env,
                            lhs,
                            Some(&ov_probe),
                            missing_slots,
                        )?;
                        let p_r = eval_side_expr_with_ov(
                            ctx,
                            snap_id,
                            local_env,
                            rhs,
                            Some(&ov_probe),
                            missing_slots,
                        )?;
                        if let (Some(IrValue::Int(pl)), Some(IrValue::Int(pr))) = (p_l, p_r) {
                            let eff_op = match pl.cmp(&pr) {
                                std::cmp::Ordering::Greater => op,
                                std::cmp::Ordering::Less => flip(op),
                                std::cmp::Ordering::Equal => {
                                    skipped_non_affine = true;
                                    continue;
                                }
                            };
                            push_int_boundaries(sid, fld, eff_op, &target_i, out);
                            derived_any = true;
                        } else {
                            skipped_non_affine = true;
                        }
                    } else {
                        skipped_non_affine = true;
                    }
                }
                (IrValue::Rat(cur_q), IrValue::Rat(lq), IrValue::Rat(rq)) => {
                    let one = IrRat::from_int(BigInt::from(1));
                    let Some(f0) = sub_ir_rat(lq, rq) else {
                        skipped_non_affine = true;
                        continue;
                    };
                    let Some(step_q) = cur_q.checked_add(&one) else {
                        skipped_non_affine = true;
                        continue;
                    };
                    let mut ov_step = SnapshotOverlay::for_snapshot(snap_id);
                    ov_step.insert_known((sid.to_owned(), fld.clone()), IrValue::Rat(step_q));
                    let s_l = eval_side_expr_with_ov(
                        ctx,
                        snap_id,
                        local_env,
                        lhs,
                        Some(&ov_step),
                        missing_slots,
                    )?;
                    let s_r = eval_side_expr_with_ov(
                        ctx,
                        snap_id,
                        local_env,
                        rhs,
                        Some(&ov_step),
                        missing_slots,
                    )?;
                    let (Some(IrValue::Rat(sl)), Some(IrValue::Rat(sr))) = (s_l, s_r) else {
                        skipped_non_affine = true;
                        continue;
                    };
                    let Some(f1) = sub_ir_rat(&sl, &sr) else {
                        skipped_non_affine = true;
                        continue;
                    };
                    let Some(slope) = sub_ir_rat(&f1, &f0) else {
                        skipped_non_affine = true;
                        continue;
                    };
                    let Some(delta) = div_ir_rat(&f0, &slope) else {
                        skipped_non_affine = true;
                        continue;
                    };
                    let Some(target_q) = sub_ir_rat(cur_q, &delta) else {
                        skipped_non_affine = true;
                        continue;
                    };
                    let mut ov = SnapshotOverlay::for_snapshot(snap_id);
                    ov.insert_known(
                        (sid.to_owned(), fld.clone()),
                        IrValue::Rat(target_q.clone()),
                    );
                    let ev_l = eval_side_expr_with_ov(
                        ctx,
                        snap_id,
                        local_env,
                        lhs,
                        Some(&ov),
                        missing_slots,
                    )?;
                    let ev_r = eval_side_expr_with_ov(
                        ctx,
                        snap_id,
                        local_env,
                        rhs,
                        Some(&ov),
                        missing_slots,
                    )?;
                    if ev_l.is_some()
                        && ev_l == ev_r
                        && let Some(probe_q) = target_q.checked_add(&one)
                    {
                        let mut ov_probe = SnapshotOverlay::for_snapshot(snap_id);
                        ov_probe.insert_known((sid.to_owned(), fld.clone()), IrValue::Rat(probe_q));
                        let p_l = eval_side_expr_with_ov(
                            ctx,
                            snap_id,
                            local_env,
                            lhs,
                            Some(&ov_probe),
                            missing_slots,
                        )?;
                        let p_r = eval_side_expr_with_ov(
                            ctx,
                            snap_id,
                            local_env,
                            rhs,
                            Some(&ov_probe),
                            missing_slots,
                        )?;
                        if let (Some(IrValue::Rat(pl)), Some(IrValue::Rat(pr))) = (p_l, p_r) {
                            let eff_op = match pl.cmp(&pr) {
                                std::cmp::Ordering::Greater => op,
                                std::cmp::Ordering::Less => flip(op),
                                std::cmp::Ordering::Equal => {
                                    skipped_non_affine = true;
                                    continue;
                                }
                            };
                            push_rat_boundaries(sid, fld, eff_op, &target_q, out);
                            derived_any = true;
                        } else {
                            skipped_non_affine = true;
                        }
                    } else {
                        skipped_non_affine = true;
                    }
                }
                _ => {
                    skipped_non_affine = true;
                }
            }
        }
    }
    if skipped_non_affine {
        *had_unbounded = true;
    }
    Ok(derived_any)
}

fn sub_ir_rat(a: &IrRat, b: &IrRat) -> Option<IrRat> {
    let neg_b = IrRat::try_new(-b.num(), b.den().clone())?;
    a.checked_add(&neg_b)
}

fn div_ir_rat(a: &IrRat, b: &IrRat) -> Option<IrRat> {
    IrRat::try_new(a.num() * b.den(), a.den() * b.num())
}

fn push_boundary_points_for_val(
    ctx: &CompileCtx<'_>,
    target_sid: &str,
    fld: &str,
    op: BinaryOp,
    bound_val: &IrValue,
    out: &mut Vec<ExtractedPoint>,
    had_unbounded: &mut bool,
) {
    match bound_val {
        IrValue::Int(n) => push_int_boundaries(target_sid, fld, op, n, out),
        IrValue::Rat(q) => push_rat_boundaries(target_sid, fld, op, q, out),
        IrValue::Bool(b) => {
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Bool(*b),
                "boundary_on_point",
            ));
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Bool(!b),
                "boundary_off_point",
            ));
        }
        IrValue::Ctor { path, .. } => {
            // Data enum: emit ALL nullary constructors of this data type for full equivalence partitioning!
            let data_qname = path.rsplit_once('.').map(|(d, _)| d).unwrap_or("");
            if let Some(dd) = ctx.ir.object_model.data_types.get(data_qname) {
                for ctor in &dd.ctors {
                    if ctor.args.is_empty() {
                        out.push((
                            target_sid.to_owned(),
                            fld.to_owned(),
                            IrValue::Ctor {
                                path: ctor.qname.clone(),
                                args: Vec::new(),
                            },
                            "enum_partition",
                        ));
                    } else {
                        *had_unbounded = true;
                    }
                }
            } else {
                out.push((
                    target_sid.to_owned(),
                    fld.to_owned(),
                    bound_val.clone(),
                    "enum_partition",
                ));
            }
        }
        IrValue::Str(s) => {
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Str(s.clone()),
                "boundary_on_point",
            ));
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Str(format!("{s}_off")),
                "boundary_off_point",
            ));
        }
        _ => {}
    }
}

fn push_int_boundaries(
    target_sid: &str,
    fld: &str,
    op: BinaryOp,
    c: &BigInt,
    out: &mut Vec<ExtractedPoint>,
) {
    let one = BigInt::from(1);
    match op {
        BinaryOp::LtEq => {
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Int(c.clone()),
                "boundary_on_point",
            ));
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Int(c + &one),
                "boundary_off_point",
            ));
        }
        BinaryOp::Lt => {
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Int(c - &one),
                "boundary_on_point",
            ));
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Int(c.clone()),
                "boundary_off_point",
            ));
        }
        BinaryOp::GtEq => {
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Int(c.clone()),
                "boundary_on_point",
            ));
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Int(c - &one),
                "boundary_off_point",
            ));
        }
        BinaryOp::Gt => {
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Int(c + &one),
                "boundary_on_point",
            ));
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Int(c.clone()),
                "boundary_off_point",
            ));
        }
        BinaryOp::Eq | BinaryOp::NotEq => {
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Int(c.clone()),
                "boundary_on_point",
            ));
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Int(c + &one),
                "boundary_off_point",
            ));
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Int(c - &one),
                "boundary_off_point",
            ));
        }
        _ => {}
    }
}

fn push_rat_boundaries(
    target_sid: &str,
    fld: &str,
    op: BinaryOp,
    c: &IrRat,
    out: &mut Vec<ExtractedPoint>,
) {
    let one = IrRat::from_int(BigInt::from(1));
    let plus_one = c.checked_add(&one).unwrap_or_else(|| c.clone());
    let minus_one = sub_ir_rat(c, &one).unwrap_or_else(|| c.clone());
    match op {
        BinaryOp::LtEq => {
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Rat(c.clone()),
                "boundary_on_point",
            ));
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Rat(plus_one),
                "boundary_off_point",
            ));
        }
        BinaryOp::Lt => {
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Rat(minus_one),
                "boundary_on_point",
            ));
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Rat(c.clone()),
                "boundary_off_point",
            ));
        }
        BinaryOp::GtEq => {
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Rat(c.clone()),
                "boundary_on_point",
            ));
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Rat(minus_one),
                "boundary_off_point",
            ));
        }
        BinaryOp::Gt => {
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Rat(plus_one),
                "boundary_on_point",
            ));
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Rat(c.clone()),
                "boundary_off_point",
            ));
        }
        BinaryOp::Eq | BinaryOp::NotEq => {
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Rat(c.clone()),
                "boundary_on_point",
            ));
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Rat(plus_one),
                "boundary_off_point",
            ));
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Rat(minus_one),
                "boundary_off_point",
            ));
        }
        _ => {}
    }
}

fn collect_pattern_vars(pat: &TypedPattern, out: &mut BTreeSet<String>) {
    match &pat.kind {
        TypedPatternKind::Var(v) => {
            out.insert(v.clone());
        }
        TypedPatternKind::Some(inner) => collect_pattern_vars(inner, out),
        TypedPatternKind::Tuple(items) => {
            for item in items {
                collect_pattern_vars(item, out);
            }
        }
        TypedPatternKind::Ctor { args, .. } => {
            for arg in args {
                collect_pattern_vars(arg, out);
            }
        }
        TypedPatternKind::Wildcard
        | TypedPatternKind::Unit
        | TypedPatternKind::Bool(_)
        | TypedPatternKind::String(_)
        | TypedPatternKind::Int(_)
        | TypedPatternKind::Rat { .. }
        | TypedPatternKind::Fp { .. }
        | TypedPatternKind::None => {}
    }
}

fn expr_has_only_bound_vars(expr: &TypedExpr, bound: &BTreeSet<String>) -> bool {
    match &expr.kind {
        TypedExprKind::Unit
        | TypedExprKind::Bool(_)
        | TypedExprKind::String(_)
        | TypedExprKind::Int(_)
        | TypedExprKind::Rat { .. }
        | TypedExprKind::Fp { .. }
        | TypedExprKind::None => true,
        TypedExprKind::Var(name) => bound.contains(name),
        TypedExprKind::Some(inner)
        | TypedExprKind::OwnedAll { owner: inner, .. }
        | TypedExprKind::Count(inner)
        | TypedExprKind::Sum(inner)
        | TypedExprKind::Rem { expr: inner, .. }
        | TypedExprKind::FieldAccess { target: inner, .. }
        | TypedExprKind::TupleIndex { target: inner, .. }
        | TypedExprKind::Pow { base: inner, .. }
        | TypedExprKind::Unary { expr: inner, .. } => expr_has_only_bound_vars(inner, bound),
        TypedExprKind::ViewCall { args, .. }
        | TypedExprKind::Ctor { args, .. }
        | TypedExprKind::Tuple(args)
        | TypedExprKind::ListLit(args)
        | TypedExprKind::SetLit(args) => args.iter().all(|a| expr_has_only_bound_vars(a, bound)),
        TypedExprKind::FnCall { callee, args } => {
            expr_has_only_bound_vars(callee, bound)
                && args.iter().all(|a| expr_has_only_bound_vars(a, bound))
        }
        TypedExprKind::Index { target, index } => {
            expr_has_only_bound_vars(target, bound) && expr_has_only_bound_vars(index, bound)
        }
        TypedExprKind::Binary { lhs, rhs, .. } => {
            expr_has_only_bound_vars(lhs, bound) && expr_has_only_bound_vars(rhs, bound)
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_has_only_bound_vars(cond, bound)
                && expr_has_only_bound_vars(then_branch, bound)
                && expr_has_only_bound_vars(else_branch, bound)
        }
        TypedExprKind::Let { name, value, body } => {
            if !expr_has_only_bound_vars(value, bound) {
                return false;
            }
            let mut inner_bound = bound.clone();
            inner_bound.insert(name.clone());
            expr_has_only_bound_vars(body, &inner_bound)
        }
        TypedExprKind::ListComp {
            elem,
            var,
            iter,
            filter,
            ..
        }
        | TypedExprKind::SetComp {
            elem,
            var,
            iter,
            filter,
            ..
        } => {
            if !expr_has_only_bound_vars(iter, bound) {
                return false;
            }
            let mut inner_bound = bound.clone();
            inner_bound.insert(var.clone());
            expr_has_only_bound_vars(elem, &inner_bound)
                && filter
                    .as_deref()
                    .is_none_or(|f| expr_has_only_bound_vars(f, &inner_bound))
        }
        TypedExprKind::Match { scrutinee, arms } => {
            if !expr_has_only_bound_vars(scrutinee, bound) {
                return false;
            }
            arms.iter().all(|arm| {
                let mut inner_bound = bound.clone();
                collect_pattern_vars(&arm.pattern, &mut inner_bound);
                expr_has_only_bound_vars(&arm.body, &inner_bound)
            })
        }
        TypedExprKind::Quant {
            var, domain, body, ..
        } => {
            let domain_ok = match domain {
                archsig_lang::typed::TypedQuantDomain::Collection(e) => {
                    expr_has_only_bound_vars(e, bound)
                }
                archsig_lang::typed::TypedQuantDomain::Type(_) => true,
            };
            if !domain_ok {
                return false;
            }
            let mut inner_bound = bound.clone();
            inner_bound.insert(var.clone());
            expr_has_only_bound_vars(body, &inner_bound)
        }
    }
}

fn eval_side_expr(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    local_env: &BTreeMap<String, EvalVal>,
    expr: &TypedExpr,
    missing_slots: &mut BTreeSet<SlotKey>,
) -> archsig_eval::EvalResult<Option<IrValue>> {
    eval_side_expr_with_ov(ctx, snap_id, local_env, expr, None, missing_slots)
}

fn eval_side_expr_with_ov(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    local_env: &BTreeMap<String, EvalVal>,
    expr: &TypedExpr,
    overlay: Option<&SnapshotOverlay>,
    missing_slots: &mut BTreeSet<SlotKey>,
) -> archsig_eval::EvalResult<Option<IrValue>> {
    let bound_vars: BTreeSet<String> = local_env.keys().cloned().collect();
    if !expr_has_only_bound_vars(expr, &bound_vars) {
        return Ok(None);
    }
    let ev_ctx = EvalCtx {
        ir: ctx.ir,
        snapshot_id: snap_id,
        overlay,
        post_overlay: None,
        control: Some(ctx.control),
        excluded_subjects: None,
    };
    let mut trace = EvalTrace::default();
    match eval_expr(&ev_ctx, expr, local_env, &mut trace, 0)? {
        EvalVal::Known(v) => Ok(Some(v)),
        EvalVal::Unknown { missing_slots: ms } => {
            missing_slots.extend(ms);
            Ok(None)
        }
    }
}

fn collect_expr_param_deps_root(
    ctx: &CompileCtx<'_>,
    subj_type_qname: &str,
    pname: &str,
    let_deps: &BTreeMap<String, ExprParamDeps>,
    expr: &TypedExpr,
) -> ExprParamDeps {
    let mut out = ExprParamDeps::default();
    let entity_vars = BTreeSet::from([pname.to_owned()]);
    collect_expr_param_deps(
        ctx,
        subj_type_qname,
        &entity_vars,
        let_deps,
        expr,
        &mut out,
        0,
    );
    out
}

fn collect_expr_param_deps(
    ctx: &CompileCtx<'_>,
    subj_type_qname: &str,
    entity_vars: &BTreeSet<String>,
    let_deps: &BTreeMap<String, ExprParamDeps>,
    expr: &TypedExpr,
    out: &mut ExprParamDeps,
    depth: usize,
) {
    match &expr.kind {
        TypedExprKind::Unit
        | TypedExprKind::Bool(_)
        | TypedExprKind::String(_)
        | TypedExprKind::Int(_)
        | TypedExprKind::Rat { .. }
        | TypedExprKind::Fp { .. }
        | TypedExprKind::None => {}
        TypedExprKind::Var(v) => {
            if let Some(d) = let_deps.get(v) {
                out.fields.extend(d.fields.iter().cloned());
                out.opaque |= d.opaque;
            } else if entity_vars.contains(v) {
                out.opaque = true;
            }
        }
        TypedExprKind::FieldAccess {
            target,
            field,
            primed,
            owner_type_qname,
        } => {
            if !*primed && matches!(&target.kind, TypedExprKind::Var(v) if entity_vars.contains(v))
            {
                out.fields.insert(field.clone());
            } else {
                if type_qname_matches(owner_type_qname, subj_type_qname) {
                    out.opaque = true;
                }
                collect_expr_param_deps(
                    ctx,
                    subj_type_qname,
                    entity_vars,
                    let_deps,
                    target,
                    out,
                    depth,
                );
            }
        }
        TypedExprKind::Some(inner)
        | TypedExprKind::OwnedAll { owner: inner, .. }
        | TypedExprKind::Count(inner)
        | TypedExprKind::Sum(inner)
        | TypedExprKind::Rem { expr: inner, .. }
        | TypedExprKind::TupleIndex { target: inner, .. }
        | TypedExprKind::Pow { base: inner, .. }
        | TypedExprKind::Unary { expr: inner, .. } => {
            collect_expr_param_deps(
                ctx,
                subj_type_qname,
                entity_vars,
                let_deps,
                inner,
                out,
                depth,
            );
        }
        TypedExprKind::ViewCall { view_qname, args } => {
            if depth < 8
                && let Some(view_decl) = ctx.ir.visibility_cover.views.get(view_qname)
                && view_decl.params.len() == args.len()
            {
                let mut child_entity_vars = BTreeSet::new();
                let mut child_let_deps = BTreeMap::new();
                for ((vp_name, _), arg) in view_decl.params.iter().zip(args) {
                    if matches!(&arg.kind, TypedExprKind::Var(v) if entity_vars.contains(v)) {
                        child_entity_vars.insert(vp_name.clone());
                    } else {
                        let mut arg_deps = ExprParamDeps::default();
                        collect_expr_param_deps(
                            ctx,
                            subj_type_qname,
                            entity_vars,
                            let_deps,
                            arg,
                            &mut arg_deps,
                            depth + 1,
                        );
                        out.fields.extend(arg_deps.fields.iter().cloned());
                        out.opaque |= arg_deps.opaque;
                        child_let_deps.insert(vp_name.clone(), arg_deps);
                    }
                }
                collect_expr_param_deps(
                    ctx,
                    subj_type_qname,
                    &child_entity_vars,
                    &child_let_deps,
                    &view_decl.body,
                    out,
                    depth + 1,
                );
            } else {
                out.opaque = true;
                for a in args {
                    collect_expr_param_deps(
                        ctx,
                        subj_type_qname,
                        entity_vars,
                        let_deps,
                        a,
                        out,
                        depth,
                    );
                }
            }
        }
        TypedExprKind::Ctor { args, .. }
        | TypedExprKind::Tuple(args)
        | TypedExprKind::ListLit(args)
        | TypedExprKind::SetLit(args) => {
            for a in args {
                collect_expr_param_deps(ctx, subj_type_qname, entity_vars, let_deps, a, out, depth);
            }
        }
        TypedExprKind::FnCall { callee, args } => {
            collect_expr_param_deps(
                ctx,
                subj_type_qname,
                entity_vars,
                let_deps,
                callee,
                out,
                depth,
            );
            for a in args {
                collect_expr_param_deps(ctx, subj_type_qname, entity_vars, let_deps, a, out, depth);
            }
        }
        TypedExprKind::Index { target, index } => {
            collect_expr_param_deps(
                ctx,
                subj_type_qname,
                entity_vars,
                let_deps,
                target,
                out,
                depth,
            );
            collect_expr_param_deps(
                ctx,
                subj_type_qname,
                entity_vars,
                let_deps,
                index,
                out,
                depth,
            );
        }
        TypedExprKind::Binary { lhs, rhs, .. } => {
            collect_expr_param_deps(ctx, subj_type_qname, entity_vars, let_deps, lhs, out, depth);
            collect_expr_param_deps(ctx, subj_type_qname, entity_vars, let_deps, rhs, out, depth);
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_expr_param_deps(
                ctx,
                subj_type_qname,
                entity_vars,
                let_deps,
                cond,
                out,
                depth,
            );
            collect_expr_param_deps(
                ctx,
                subj_type_qname,
                entity_vars,
                let_deps,
                then_branch,
                out,
                depth,
            );
            collect_expr_param_deps(
                ctx,
                subj_type_qname,
                entity_vars,
                let_deps,
                else_branch,
                out,
                depth,
            );
        }
        TypedExprKind::Let { name, value, body } => {
            let mut val_deps = ExprParamDeps::default();
            collect_expr_param_deps(
                ctx,
                subj_type_qname,
                entity_vars,
                let_deps,
                value,
                &mut val_deps,
                depth,
            );
            out.fields.extend(val_deps.fields.iter().cloned());
            out.opaque |= val_deps.opaque;
            let mut child_entity_vars = entity_vars.clone();
            child_entity_vars.remove(name);
            let mut child_let_deps = let_deps.clone();
            child_let_deps.insert(name.clone(), val_deps);
            collect_expr_param_deps(
                ctx,
                subj_type_qname,
                &child_entity_vars,
                &child_let_deps,
                body,
                out,
                depth,
            );
        }
        TypedExprKind::ListComp {
            elem,
            var,
            iter,
            filter,
            ..
        }
        | TypedExprKind::SetComp {
            elem,
            var,
            iter,
            filter,
            ..
        } => {
            let mut iter_deps = ExprParamDeps::default();
            collect_expr_param_deps(
                ctx,
                subj_type_qname,
                entity_vars,
                let_deps,
                iter,
                &mut iter_deps,
                depth,
            );
            out.fields.extend(iter_deps.fields.iter().cloned());
            out.opaque |= iter_deps.opaque;
            let mut child_entity_vars = entity_vars.clone();
            child_entity_vars.remove(var);
            let mut child_let_deps = let_deps.clone();
            child_let_deps.insert(var.clone(), iter_deps);
            collect_expr_param_deps(
                ctx,
                subj_type_qname,
                &child_entity_vars,
                &child_let_deps,
                elem,
                out,
                depth,
            );
            if let Some(f) = filter {
                collect_expr_param_deps(
                    ctx,
                    subj_type_qname,
                    &child_entity_vars,
                    &child_let_deps,
                    f,
                    out,
                    depth,
                );
            }
        }
        TypedExprKind::Match { scrutinee, arms } => {
            let mut scrut_deps = ExprParamDeps::default();
            collect_expr_param_deps(
                ctx,
                subj_type_qname,
                entity_vars,
                let_deps,
                scrutinee,
                &mut scrut_deps,
                depth,
            );
            out.fields.extend(scrut_deps.fields.iter().cloned());
            out.opaque |= scrut_deps.opaque;
            for arm in arms {
                let mut pat_vars = BTreeSet::new();
                collect_pattern_vars(&arm.pattern, &mut pat_vars);
                let mut child_entity_vars = entity_vars.clone();
                let mut child_let_deps = let_deps.clone();
                for v in &pat_vars {
                    child_entity_vars.remove(v);
                    child_let_deps.insert(v.clone(), scrut_deps.clone());
                }
                collect_expr_param_deps(
                    ctx,
                    subj_type_qname,
                    &child_entity_vars,
                    &child_let_deps,
                    &arm.body,
                    out,
                    depth,
                );
            }
        }
        TypedExprKind::Quant {
            var, domain, body, ..
        } => {
            let mut dom_deps = ExprParamDeps::default();
            match domain {
                archsig_lang::typed::TypedQuantDomain::Collection(e) => {
                    collect_expr_param_deps(
                        ctx,
                        subj_type_qname,
                        entity_vars,
                        let_deps,
                        e,
                        &mut dom_deps,
                        depth,
                    );
                }
                archsig_lang::typed::TypedQuantDomain::Type(_) => {
                    dom_deps.opaque = true;
                }
            }
            out.fields.extend(dom_deps.fields.iter().cloned());
            out.opaque |= dom_deps.opaque;
            let mut child_entity_vars = entity_vars.clone();
            child_entity_vars.remove(var);
            let mut child_let_deps = let_deps.clone();
            child_let_deps.insert(var.clone(), dom_deps);
            collect_expr_param_deps(
                ctx,
                subj_type_qname,
                &child_entity_vars,
                &child_let_deps,
                body,
                out,
                depth,
            );
        }
    }
}

fn is_syntactically_affine_in_field(
    ctx: &CompileCtx<'_>,
    subj_type_qname: &str,
    expr: &TypedExpr,
    pname: &str,
    fld: &str,
    let_deps: &BTreeMap<String, ExprParamDeps>,
) -> bool {
    let deps = collect_expr_param_deps_root(ctx, subj_type_qname, pname, let_deps, expr);
    if !deps.opaque && !deps.fields.contains(fld) {
        return true;
    }
    match &expr.kind {
        TypedExprKind::FieldAccess {
            target,
            field,
            primed: false,
            ..
        } if matches!(&target.kind, TypedExprKind::Var(v) if v == pname) && field == fld => true,
        TypedExprKind::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => is_syntactically_affine_in_field(ctx, subj_type_qname, inner, pname, fld, let_deps),
        TypedExprKind::Binary {
            op: BinaryOp::Add | BinaryOp::Sub,
            lhs,
            rhs,
        } => {
            is_syntactically_affine_in_field(ctx, subj_type_qname, lhs, pname, fld, let_deps)
                && is_syntactically_affine_in_field(ctx, subj_type_qname, rhs, pname, fld, let_deps)
        }
        TypedExprKind::Binary {
            op: BinaryOp::Mul,
            lhs,
            rhs,
        } => {
            let l_deps = collect_expr_param_deps_root(ctx, subj_type_qname, pname, let_deps, lhs);
            let r_deps = collect_expr_param_deps_root(ctx, subj_type_qname, pname, let_deps, rhs);
            (!l_deps.opaque
                && l_deps.fields.is_empty()
                && is_syntactically_affine_in_field(
                    ctx,
                    subj_type_qname,
                    rhs,
                    pname,
                    fld,
                    let_deps,
                ))
                || (!r_deps.opaque
                    && r_deps.fields.is_empty()
                    && is_syntactically_affine_in_field(
                        ctx,
                        subj_type_qname,
                        lhs,
                        pname,
                        fld,
                        let_deps,
                    ))
        }
        _ => false,
    }
}

fn snapshot_subject_display(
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

fn collect_observed_slots_for_inv(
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

fn collect_subject_anchors(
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
