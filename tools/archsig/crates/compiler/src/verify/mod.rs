//! Stage B-1 パス 1 `verify` 全 4 経路ディスパッチャ（`computations.md §2.1`）。
//!
//! 経路 1: 基本 Evaluator / `--eval` / `--bind` / `--on <handle>#<idx>`
//! 経路 2: `partial`（欠測スロット検出時の三値論理・超評価・MUS 抽出）
//! 経路 3: `safe_scheme`（`--all-words`・`--dual-probe`・`--param-val`）
//! 経路 4: `open_repair`（`--closed-scope --expose ... --change ...`）

pub(crate) mod incremental;
pub(crate) mod open_domain;
pub(crate) mod open_domain_scan;
pub(crate) mod open_repair;
pub(crate) mod open_repair_complex;
pub(crate) mod partial;
pub(crate) mod partial_lower;
pub(crate) mod safe_scheme;
pub(crate) mod safe_scheme_control;
pub(crate) mod safe_scheme_control_replay;
pub(crate) mod safe_scheme_control_spec;
pub(crate) mod safe_scheme_control_specialize;
pub(crate) mod safe_scheme_realization;

use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, EvalErrorHandleArgs, actions_for_undetermined, eval_err_to_ir,
    finalize_compute_outcome, finalize_interrupted, handle_eval_error, make_cache_key,
    try_load_cached_compute,
};
use crate::verify::incremental::{
    EvalDigestContext, IncrementalPlan, IncrementalVerifyArgs, InheritedStatus,
    PerInvariantOutcomeRecord, build_verify_outcomes_certificate, plan_incremental_verify,
};
use crate::verify::open_repair::run_verify_open_repair;
use crate::verify::partial::{PartialVerifyArgs, run_verify_partial_with_jobs};
use crate::verify::safe_scheme::run_verify_safe_scheme;
pub use archsig_eval::ViolationLimit;
use archsig_eval::{
    DEFAULT_MAX_VIOLATIONS, EvalError, EvalResult, EvalVal, InvariantEvalOutcome, InvariantStatus,
    VerifyEvalOptions, evaluate_invariants_with_limit, evaluate_view, format_ir_value,
    resolve_invariant, resolve_target_snapshot, slot_key_to_ir_type,
};
use archsig_ir::{
    BackendKind, EvidenceDoc, Finding, FindingCode, FindingKind, InvariantRole, IrError, IrResult,
    MissingSlot, ProofScopeKind, ResponseEnvelope, Severity, Verdict, WireJson, WireJsonExt,
    extract_overlay_from_handle,
};
use std::collections::BTreeMap;

/// `archsig verify` 実行モード（排他 4 モード）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VerifyMode {
    Invariants {
        violation_limit: Option<ViolationLimit>,
    },
    EvalView {
        view: String,
    },
    SafeScheme {
        entity: Option<String>,
        param_vals: BTreeMap<String, String>,
        dual_probe: bool,
    },
    ClosedScope {
        exposes: Vec<String>,
        change: Option<String>,
    },
}

impl Default for VerifyMode {
    fn default() -> Self {
        Self::Invariants {
            violation_limit: None,
        }
    }
}

/// `archsig verify` 実行要求。
#[derive(Clone, Debug, Default)]
pub struct VerifyRequest {
    pub snapshot: Option<String>,
    pub law_module: Option<String>,
    pub targets: Vec<String>,
    pub ops: Vec<String>,
    pub bindings: BTreeMap<String, (String, String)>,
    pub on_handle: Option<String>,
    pub from_diff: Option<String>,
    pub baseline_handle: Option<String>,
    pub include_optional: bool,
    pub mode: VerifyMode,
}

impl VerifyRequest {
    pub fn canonical_args(&self, snap_id: &str) -> String {
        let (
            eval_view,
            all_words,
            entity,
            param_vals,
            dual_probe,
            closed_scope,
            exposes,
            change,
            violation_limit,
        ) = match &self.mode {
            VerifyMode::Invariants { violation_limit } => (
                None,
                false,
                None,
                None,
                false,
                false,
                &[][..],
                None,
                *violation_limit,
            ),
            VerifyMode::EvalView { view } => (
                Some(view.as_str()),
                false,
                None,
                None,
                false,
                false,
                &[][..],
                None,
                None,
            ),
            VerifyMode::SafeScheme {
                entity,
                param_vals,
                dual_probe,
            } => (
                None,
                true,
                entity.as_deref(),
                Some(param_vals),
                *dual_probe,
                false,
                &[][..],
                None,
                None,
            ),
            VerifyMode::ClosedScope { exposes, change } => (
                None,
                false,
                None,
                None,
                false,
                true,
                exposes.as_slice(),
                change.as_deref(),
                None,
            ),
        };
        let mut pairs = vec![
            ("snapshot", WireJson::Str(snap_id.to_owned())),
            (
                "targets",
                WireJson::Arr(self.targets.iter().cloned().map(WireJson::Str).collect()),
            ),
            (
                "eval",
                eval_view.map_or(WireJson::Null, |v| WireJson::Str(v.to_owned())),
            ),
            (
                "bindings",
                WireJson::Obj(
                    self.bindings
                        .iter()
                        .map(|(k, (s, sub))| (k.clone(), WireJson::Str(format!("@{s}/{sub}"))))
                        .collect(),
                ),
            ),
            (
                "on",
                self.on_handle
                    .as_ref()
                    .map_or(WireJson::Null, |h| WireJson::Str(h.clone())),
            ),
            ("all_words", WireJson::Bool(all_words)),
            (
                "entity",
                entity.map_or(WireJson::Null, |e| WireJson::Str(e.to_owned())),
            ),
            (
                "param_vals",
                WireJson::Obj(
                    param_vals
                        .into_iter()
                        .flatten()
                        .map(|(k, v)| (k.clone(), WireJson::Str(v.clone())))
                        .collect(),
                ),
            ),
            ("dual_probe", WireJson::Bool(dual_probe)),
            ("closed_scope", WireJson::Bool(closed_scope)),
            (
                "exposes",
                WireJson::Arr(exposes.iter().cloned().map(WireJson::Str).collect()),
            ),
            (
                "change",
                change.map_or(WireJson::Null, |c| WireJson::Str(c.to_owned())),
            ),
        ];
        if !self.ops.is_empty() {
            let mut norm_ops: Vec<String> = self.ops.clone();
            norm_ops.sort();
            norm_ops.dedup();
            pairs.push((
                "ops",
                WireJson::Arr(norm_ops.into_iter().map(WireJson::Str).collect()),
            ));
        }
        if let Some(lm) = &self.law_module {
            pairs.push(("law_module", WireJson::Str(lm.clone())));
        }
        if let Some(fd) = &self.from_diff {
            pairs.push(("from_diff", WireJson::Str(fd.clone())));
        }
        if let Some(bl) = &self.baseline_handle {
            pairs.push(("baseline", WireJson::Str(bl.clone())));
        }
        match violation_limit {
            Some(ViolationLimit::All) => {
                pairs.push(("all_violations", WireJson::Bool(true)));
            }
            Some(ViolationLimit::UpTo(mv)) => {
                pairs.push(("max_violations", WireJson::Nat(mv as u64)));
            }
            Some(ViolationLimit::FirstOnly) | None => {}
        }
        if self.include_optional {
            pairs.push(("include_optional", WireJson::Bool(true)));
        }
        WireJson::obj(pairs).to_canonical_json_line()
    }
}

/// 統一 IR を受け取り、`verify` 全 4 経路のうち該当経路を自動選択・計算して封筒と証跡を返す。
pub fn compile_and_run_verify(
    ctx: &CompileCtx<'_>,
    req: &VerifyRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    compile_and_run_verify_with_jobs(ctx, req, 1)
}

/// `--jobs` ワーカー数を指定して `verify` を実行する（標準評価経路は単発解決済み `overlay` を共有し二重計算なしに並列化）。
pub fn compile_and_run_verify_with_jobs(
    ctx: &CompileCtx<'_>,
    req: &VerifyRequest,
    jobs: usize,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    archsig_shigure::control::run_with_context(&ctx.ir.limits, ctx.control, || {
        compile_and_run_verify_with_jobs_inner(ctx, req, jobs)
    })
}

fn validate_and_normalize_verify_request(
    ctx: &CompileCtx<'_>,
    req: &VerifyRequest,
) -> IrResult<VerifyRequest> {
    if !req.ops.is_empty() && !matches!(req.mode, VerifyMode::SafeScheme { .. }) {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--op` on `archsig verify` requires `--all-words`",
        ));
    }
    if req.baseline_handle.is_some() && req.from_diff.is_none() {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--baseline` on `archsig verify` requires `--from-diff <diff-handle>`",
        ));
    }
    if req.from_diff.is_some()
        && (!matches!(req.mode, VerifyMode::Invariants { .. }) || req.on_handle.is_some())
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--from-diff` on `archsig verify` cannot be combined with `--eval`, `--all-words`, `--closed-scope`, or `--on`",
        ));
    }
    if req.include_optional && !matches!(req.mode, VerifyMode::Invariants { .. }) {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--include-optional` on `archsig verify` cannot be combined with `--eval`, `--all-words`, or `--closed-scope`",
        ));
    }
    let mut eff_req = req.clone();
    if let Some(lm) = eff_req.law_module.clone() {
        crate::shigure_bridge::validate_law_module_exists(ctx.ir, &lm)?;
        match &mut eff_req.mode {
            VerifyMode::EvalView { view } => {
                if !view.contains('.')
                    && ctx
                        .ir
                        .visibility_cover
                        .views
                        .contains_key(&format!("{lm}.{view}"))
                {
                    *view = format!("{lm}.{view}");
                }
            }
            VerifyMode::ClosedScope { exposes, change } => {
                for e in exposes.iter_mut() {
                    if !e.contains('.')
                        && ctx
                            .ir
                            .visibility_cover
                            .exposes
                            .contains_key(&format!("{lm}.{e}"))
                    {
                        *e = format!("{lm}.{e}");
                    }
                }
                if let Some(c) = change.as_mut()
                    && !c.contains('.')
                    && ctx
                        .ir
                        .change_model
                        .changes
                        .contains_key(&format!("{lm}.{c}"))
                {
                    *c = format!("{lm}.{c}");
                }
                eff_req.targets = crate::shigure_bridge::resolve_law_module_targets(
                    ctx.ir,
                    &lm,
                    &eff_req.targets,
                )?;
            }
            VerifyMode::Invariants { .. } | VerifyMode::SafeScheme { .. } => {
                eff_req.targets = crate::shigure_bridge::resolve_law_module_targets(
                    ctx.ir,
                    &lm,
                    &eff_req.targets,
                )?;
            }
        }
    }
    Ok(eff_req)
}

enum PreloadedVerifyHandle {
    None,
    Overlay(archsig_ir::SnapshotOverlay),
    Realization(
        String,
        Box<archsig_ir::minimal_realization::PersistedMinimalRealization>,
    ),
}

fn preload_verify_handle(
    ctx: &CompileCtx<'_>,
    req: &VerifyRequest,
) -> IrResult<PreloadedVerifyHandle> {
    let Some(raw_href) = &req.on_handle else {
        return Ok(PreloadedVerifyHandle::None);
    };
    let Some(sd) = ctx.state_dir else {
        return Err(IrError::usage(
            "missing_state_dir",
            "`--on <handle>` requires a persistent state directory",
        ));
    };
    let (href, loaded, mr_opt) =
        archsig_ir::load_minimal_realization_opt(sd, raw_href, &ctx.ir.ir_digest)?;
    if let Some(mr) = mr_opt {
        if !matches!(req.mode, VerifyMode::SafeScheme { .. }) {
            return Err(IrError::usage(
                "invalid_handle_mode",
                format!(
                    "minimal realization handle `{raw_href}` from `plan-obs --from-trace` requires `--all-words` on `archsig verify`"
                ),
            ));
        }
        if req.snapshot.is_some() {
            return Err(IrError::usage(
                "conflicting_flags",
                "cannot combine `--snapshot` with a minimal-realization `--on <handle>`",
            ));
        }
        return Ok(PreloadedVerifyHandle::Realization(
            href.handle.clone(),
            Box::new(mr),
        ));
    }
    let extracted = archsig_ir::extract_handle_assignments(&loaded, &href)?;
    if !extracted.has_assignments_field || extracted.candidate_kind == "pareto_point" {
        return Err(IrError::invalid(
            "empty_candidate",
            format!(
                "handle `{raw_href}` (kind `{}`) has no concrete field assignments to verify; synthesize concrete assignments first (e.g. via `archsig solve --from {raw_href}` or `archsig solve --change ...`)",
                extracted.candidate_kind
            ),
        ));
    }
    Ok(PreloadedVerifyHandle::Overlay(extract_overlay_from_handle(
        &loaded, &href,
    )?))
}

fn evaluate_verify_invariants(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    eval_target_names: &[String],
    opts: &VerifyEvalOptions,
    jobs: usize,
    violation_limit: ViolationLimit,
) -> EvalResult<Vec<InvariantEvalOutcome>> {
    if eval_target_names.is_empty() {
        return Ok(Vec::new());
    }
    if jobs <= 1 {
        return evaluate_invariants_with_limit(ctx.ir, opts, Some(ctx.control), 1, violation_limit);
    }
    if eval_target_names.len() == 1 {
        return evaluate_invariants_with_limit(
            ctx.ir,
            opts,
            Some(ctx.control),
            jobs,
            violation_limit,
        );
    }
    let inner_jobs = (jobs / eval_target_names.len()).max(1);
    let results = crate::parallel_pool::run_parallel_indexed(
        eval_target_names,
        jobs,
        ctx.control,
        |_idx, tgt, worker_ctrl| {
            let sub_opts = VerifyEvalOptions {
                snapshot: Some(snap_id.to_owned()),
                targets: vec![tgt.clone()],
                bindings: opts.bindings.clone(),
                overlay: opts.overlay.clone(),
                excluded_subjects: opts.excluded_subjects.clone(),
            };
            evaluate_invariants_with_limit(
                ctx.ir,
                &sub_opts,
                Some(worker_ctrl),
                inner_jobs,
                violation_limit,
            )
        },
        || Err(EvalError::Ir("verify worker panicked".to_owned())),
    );
    let mut merged = Vec::with_capacity(eval_target_names.len());
    for r in results {
        merged.extend(r?);
    }
    Ok(merged)
}

struct VerifyOutcomeAggregate {
    violation_findings: Vec<(String, Finding)>,
    violation_totals_by_inv: BTreeMap<String, (usize, usize, bool)>,
    non_missing_undet_findings: Vec<Finding>,
    coexisting_missing_slots: std::collections::BTreeSet<archsig_eval::SlotKey>,
    has_missing: bool,
    checked_total: usize,
    not_applicable_total: usize,
    inherited_not_applicable_total: usize,
    inv_eval_docs: Vec<WireJson>,
    outcome_records: Vec<PerInvariantOutcomeRecord>,
}

struct AggregateVerifyInputs<'a> {
    ctx: &'a CompileCtx<'a>,
    req: &'a VerifyRequest,
    snap_id: &'a str,
    target_names: &'a [String],
    violation_limit: ViolationLimit,
    digest_ctx: Option<&'a EvalDigestContext<'a>>,
    incremental_plan: Option<&'a IncrementalPlan>,
    eval_by_qname: &'a BTreeMap<String, &'a InvariantEvalOutcome>,
}

fn aggregate_verify_outcomes(inp: AggregateVerifyInputs<'_>) -> VerifyOutcomeAggregate {
    let mut agg = VerifyOutcomeAggregate {
        violation_findings: Vec::new(),
        violation_totals_by_inv: BTreeMap::new(),
        non_missing_undet_findings: Vec::new(),
        coexisting_missing_slots: std::collections::BTreeSet::new(),
        has_missing: false,
        checked_total: 0,
        not_applicable_total: 0,
        inherited_not_applicable_total: 0,
        inv_eval_docs: Vec::new(),
        outcome_records: Vec::with_capacity(inp.target_names.len()),
    };

    for (idx, qname) in inp.target_names.iter().enumerate() {
        if let Some(inh) = inp.incremental_plan.and_then(|p| p.inherited.get(qname)) {
            match inh.status {
                InheritedStatus::Established | InheritedStatus::NotApplicable => {
                    agg.checked_total += inh.checked_tuples;
                    agg.not_applicable_total += inh.not_applicable_tuples;
                    agg.inherited_not_applicable_total += inh.not_applicable_tuples;
                    agg.inv_eval_docs.push(WireJson::obj([
                        ("invariant", WireJson::Str(inh.qname.clone())),
                        ("status", WireJson::Str(inh.status.as_str().to_owned())),
                        ("checked_tuples", WireJson::Nat(inh.checked_tuples as u64)),
                        (
                            "not_applicable_tuples",
                            WireJson::Nat(inh.not_applicable_tuples as u64),
                        ),
                    ]));
                    agg.outcome_records
                        .push(PerInvariantOutcomeRecord::from_inherited(inh));
                }
                InheritedStatus::Refuted => {
                    agg.violation_totals_by_inv.insert(
                        inh.qname.clone(),
                        (inh.findings.len(), inh.total_violations, inh.truncated),
                    );
                    agg.inv_eval_docs.push(WireJson::obj([
                        ("invariant", WireJson::Str(inh.qname.clone())),
                        ("status", WireJson::Str("refuted".to_owned())),
                        (
                            "reported_violations",
                            WireJson::Nat(inh.findings.len() as u64),
                        ),
                        (
                            "total_violations",
                            WireJson::Nat(inh.total_violations as u64),
                        ),
                        ("truncated", WireJson::Bool(inh.truncated)),
                    ]));
                    let mut rekeyed = Vec::with_capacity(inh.findings.len());
                    for (v_idx, orig_f) in inh.findings.iter().enumerate() {
                        let mut f = orig_f.clone();
                        f.id = if inh.findings.len() == 1 {
                            format!("f_viol_{idx}")
                        } else {
                            format!("f_viol_{idx}_{v_idx}")
                        };
                        rekeyed.push(f.clone());
                        agg.violation_findings.push((inh.qname.clone(), f));
                    }
                    let mut rec = PerInvariantOutcomeRecord::from_inherited(inh);
                    rec.findings = rekeyed;
                    agg.outcome_records.push(rec);
                }
                InheritedStatus::UndeterminedMissing | InheritedStatus::UndeterminedOther => {}
            }
            continue;
        }

        let Some(&out) = inp.eval_by_qname.get(qname) else {
            continue;
        };
        let mut findings_for_inv = Vec::new();
        match &out.status {
            InvariantStatus::Established {
                checked_tuples,
                not_applicable_tuples,
            } => {
                agg.checked_total += checked_tuples;
                agg.not_applicable_total += not_applicable_tuples;
                let st = if *checked_tuples == 0 && *not_applicable_tuples > 0 {
                    "not_applicable"
                } else {
                    "established"
                };
                agg.inv_eval_docs.push(WireJson::obj([
                    ("invariant", WireJson::Str(out.qname.clone())),
                    ("status", WireJson::Str(st.to_owned())),
                    ("checked_tuples", WireJson::Nat(*checked_tuples as u64)),
                    (
                        "not_applicable_tuples",
                        WireJson::Nat(*not_applicable_tuples as u64),
                    ),
                ]));
            }
            InvariantStatus::Refuted {
                violations,
                total_violations,
                truncated,
                missing_slots,
                ..
            } => {
                agg.coexisting_missing_slots
                    .extend(missing_slots.iter().cloned());
                agg.violation_totals_by_inv.insert(
                    out.qname.clone(),
                    (violations.len(), *total_violations, *truncated),
                );
                agg.inv_eval_docs.push(WireJson::obj([
                    ("invariant", WireJson::Str(out.qname.clone())),
                    ("status", WireJson::Str("refuted".to_owned())),
                    (
                        "reported_violations",
                        WireJson::Nat(violations.len() as u64),
                    ),
                    ("total_violations", WireJson::Nat(*total_violations as u64)),
                    ("truncated", WireJson::Bool(*truncated)),
                ]));
                for (v_idx, v) in violations.iter().enumerate() {
                    let formatted_bindings: BTreeMap<String, String> = v
                        .bindings
                        .iter()
                        .map(|(k, val)| (k.clone(), format_ir_value(val)))
                        .collect();
                    let fid = if violations.len() == 1 {
                        format!("f_viol_{idx}")
                    } else {
                        format!("f_viol_{idx}_{v_idx}")
                    };
                    let f = Finding {
                        id: fid,
                        kind: FindingKind::Violation,
                        severity: Severity::Blocking,
                        code: FindingCode::Domain(archsig_ir::DomainFindingCode::InvariantViolated),
                        title: v.detail.clone(),
                        detail: archsig_ir::finding_detail::invariant_violated_detail_with_counts(
                            &out.qname,
                            &formatted_bindings,
                            &v.detail,
                            v_idx,
                            *total_violations,
                            *truncated,
                        ),
                        locations: v.locations.clone(),
                    };
                    findings_for_inv.push(f.clone());
                    agg.violation_findings.push((out.qname.clone(), f));
                }
            }
            InvariantStatus::Undetermined {
                code,
                missing_slots,
                detail,
                locations,
                limit_info,
            } => {
                if *code == archsig_ir::UndeterminedCode::UnobservedDependency
                    || !missing_slots.is_empty()
                {
                    agg.has_missing = true;
                    agg.coexisting_missing_slots
                        .extend(missing_slots.iter().cloned());
                } else {
                    let detail_doc = if let Some(info) = limit_info {
                        archsig_ir::finding_detail::undetermined_detail_with_extras(
                            *code,
                            detail,
                            &[
                                ("invariant", WireJson::Str(out.qname.clone())),
                                ("limit_name", WireJson::Str(info.limit_name.clone())),
                                ("limit", WireJson::Nat(info.limit)),
                                ("observed", WireJson::Nat(info.observed)),
                            ],
                        )
                    } else if *code
                        == archsig_ir::UndeterminedCode::GuardedOperationRequiresModelCheck
                    {
                        archsig_ir::finding_detail::guarded_ops_detail(
                            detail,
                            crate::shigure_bridge::collect_ir_guarded_operations_in_module(
                                inp.ctx.ir,
                                inp.req.law_module.as_deref(),
                            ),
                            Some(inp.snap_id),
                        )
                    } else {
                        archsig_ir::finding_detail::undetermined_detail_with_extras(
                            *code,
                            detail,
                            &[("invariant", WireJson::Str(out.qname.clone()))],
                        )
                    };
                    agg.non_missing_undet_findings.push(Finding {
                        id: format!("f_undet_{idx}"),
                        kind: FindingKind::UndeterminedReason,
                        severity: Severity::Blocking,
                        code: FindingCode::Undetermined(*code),
                        title: detail.clone(),
                        detail: detail_doc,
                        locations: locations.clone(),
                    });
                }
            }
        }
        if let Some(dctx) = inp.digest_ctx {
            agg.outcome_records
                .push(PerInvariantOutcomeRecord::from_eval_outcome_with_ctx(
                    dctx,
                    inp.snap_id,
                    inp.violation_limit,
                    out,
                    findings_for_inv,
                ));
        }
    }
    agg
}

fn collect_non_missing_undet_actions(
    eval_res: &[InvariantEvalOutcome],
    optional_target_names: &[String],
) -> Vec<archsig_ir::NextAction> {
    let opt_set: std::collections::BTreeSet<&str> =
        optional_target_names.iter().map(String::as_str).collect();
    let mut actions = Vec::new();
    for out in eval_res {
        if opt_set.contains(out.qname.as_str()) {
            continue;
        }
        if let InvariantStatus::Undetermined {
            code,
            limit_info,
            missing_slots,
            detail,
            ..
        } = &out.status
            && *code != archsig_ir::UndeterminedCode::UnobservedDependency
            && missing_slots.is_empty()
        {
            if *code == archsig_ir::UndeterminedCode::ResourceLimitExceeded {
                actions.extend(actions_for_undetermined(*code, limit_info.as_ref(), detail));
            } else if actions.is_empty() {
                actions.extend(actions_for_undetermined(*code, None, detail));
            }
        }
    }
    actions
}

struct VerifyCertAttachCtx<'a> {
    snap_id: &'a str,
    bindings: &'a BTreeMap<String, (String, String)>,
    violation_limit: ViolationLimit,
    has_overlay: bool,
    outcome_records: &'a [PerInvariantOutcomeRecord],
    incremental_plan: Option<&'a IncrementalPlan>,
    total_targets: usize,
    optional_cert_opt: Option<&'a WireJson>,
}

impl VerifyCertAttachCtx<'_> {
    fn attach(&self, certs: &mut BTreeMap<String, WireJson>, verdict: Verdict) {
        if !self.has_overlay {
            certs.insert(
                "verify_outcomes".to_owned(),
                build_verify_outcomes_certificate(
                    self.snap_id,
                    self.bindings,
                    self.violation_limit,
                    verdict,
                    self.outcome_records,
                ),
            );
        }
        if let Some(plan) = self.incremental_plan {
            certs.insert(
                "incremental_verify".to_owned(),
                plan.to_certificate_wire_json(self.total_targets),
            );
        }
        if let Some(opt_cert) = self.optional_cert_opt {
            certs.insert("optional_invariants".to_owned(), opt_cert.clone());
        }
    }
}

struct FinalizeVerifyRefutedArgs<'a> {
    ctx: &'a CompileCtx<'a>,
    snap_id: &'a str,
    canon: &'a str,
    eff_cache_key: Option<&'a archsig_ir::store::CommandCacheKey>,
    violation_limit: ViolationLimit,
    include_optional: bool,
    preserved_findings: Vec<Finding>,
    ref_report: crate::verify::open_domain::OpenDomainReport,
    violation_totals_by_inv: &'a BTreeMap<String, (usize, usize, bool)>,
    coexisting_missing_slots: &'a std::collections::BTreeSet<archsig_eval::SlotKey>,
    optional_warning_findings: Vec<Finding>,
    cert_ctx: &'a VerifyCertAttachCtx<'a>,
}

fn finalize_verify_refuted(
    args: FinalizeVerifyRefutedArgs<'_>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let FinalizeVerifyRefutedArgs {
        ctx,
        snap_id,
        canon,
        eff_cache_key,
        violation_limit,
        include_optional,
        mut preserved_findings,
        ref_report,
        violation_totals_by_inv,
        coexisting_missing_slots,
        optional_warning_findings,
        cert_ctx,
    } = args;

    let mut certificates = BTreeMap::new();
    let mut backends_used = vec![BackendKind::BasicEval];
    let mut checks = Vec::new();
    let preserved_inv_names: std::collections::BTreeSet<String> = preserved_findings
        .iter()
        .filter_map(|f| {
            f.detail
                .as_obj("verify.finding.detail")
                .ok()
                .and_then(|o| o.get("invariant"))
                .and_then(|v| match v {
                    WireJson::Str(s) => Some(s.clone()),
                    _ => None,
                })
        })
        .collect();
    let mut total_violations_sum = 0usize;
    let mut any_truncated = false;
    let mut inv_summary_docs = Vec::new();
    for inv_name in &preserved_inv_names {
        if let Some(&(rep, tot, trunc)) = violation_totals_by_inv.get(inv_name) {
            total_violations_sum += tot;
            any_truncated |= trunc;
            inv_summary_docs.push(WireJson::obj([
                ("invariant", WireJson::Str(inv_name.clone())),
                ("reported_violations", WireJson::Nat(rep as u64)),
                ("total_violations", WireJson::Nat(tot as u64)),
                ("truncated", WireJson::Bool(trunc)),
            ]));
        }
    }
    if total_violations_sum < preserved_findings.len() {
        total_violations_sum = preserved_findings.len();
    }
    let max_per_inv_wire = match violation_limit {
        ViolationLimit::All => WireJson::Null,
        ViolationLimit::UpTo(n) => WireJson::Nat(n as u64),
        ViolationLimit::FirstOnly => WireJson::Nat(1),
    };
    certificates.insert(
        "verify_violations".to_owned(),
        WireJson::obj([
            ("max_violations_per_invariant", max_per_inv_wire),
            (
                "reported_violations",
                WireJson::Nat(preserved_findings.len() as u64),
            ),
            (
                "total_violations",
                WireJson::Nat(total_violations_sum as u64),
            ),
            ("truncated", WireJson::Bool(any_truncated)),
            ("invariants", WireJson::Arr(inv_summary_docs)),
        ]),
    );
    cert_ctx.attach(&mut certificates, Verdict::Refuted);
    let caveat = if ref_report.has_any_forall {
        certificates.insert(
            "open_domain".to_owned(),
            ref_report.to_certificate_wire_json(true),
        );
        backends_used.push(BackendKind::Partial);
        checks = ref_report.checks;
        "concrete counterexample verified by Strong Kleene evaluator (open-domain refutation preserved)"
            .to_owned()
    } else {
        "concrete counterexample verified by Strong Kleene evaluator".to_owned()
    };
    let summary = if any_truncated {
        format!(
            "{} of {} invariant violation(s) shown on snapshot `{snap_id}` (truncated; pass `--max-violations <N>` or `--all-violations`): {}",
            preserved_findings.len(),
            total_violations_sum,
            preserved_findings[0].title
        )
    } else {
        format!(
            "{} invariant violation(s) found on snapshot `{snap_id}`: {}",
            total_violations_sum, preserved_findings[0].title
        )
    };
    let (mslots, next_actions) = if coexisting_missing_slots.is_empty() {
        (Vec::new(), Vec::new())
    } else {
        let mslots = crate::shigure_bridge::slot_keys_to_missing_slots(
            ctx.ir,
            snap_id,
            coexisting_missing_slots,
        );
        let slot_strs: Vec<String> = mslots
            .iter()
            .map(|m| format!("{}.{}", m.subject, m.field))
            .collect();
        let detail_msg = format!(
            "{} unobserved slot(s) also detected alongside concrete violation(s) on snapshot `{snap_id}`",
            mslots.len()
        );
        preserved_findings.push(Finding {
            id: "f_coexisting_unobserved".to_owned(),
            kind: FindingKind::UndeterminedReason,
            severity: Severity::Warning,
            code: FindingCode::Undetermined(archsig_ir::UndeterminedCode::UnobservedDependency),
            title: detail_msg.clone(),
            detail: archsig_ir::finding_detail::unobserved_dependency_detail(
                detail_msg,
                slot_strs,
                &[("snapshot", WireJson::Str(snap_id.to_owned()))],
            ),
            locations: Vec::new(),
        });
        let acts = vec![archsig_ir::NextAction::RunCommand {
            command: format!("archsig plan-obs --snapshot {snap_id}"),
            reason: "plan minimal observations for unobserved slots detected alongside refutation"
                .to_owned(),
        }];
        (mslots, acts)
    };
    preserved_findings.extend(optional_warning_findings);
    finalize_compute_outcome(
        ctx,
        eff_cache_key,
        ComputeOutcomeArgs {
            command: "verify",
            canonical_args: canon,
            verdict: Verdict::Refuted,
            interrupt_kind: None,
            summary,
            findings: preserved_findings,
            candidates: Vec::new(),
            missing_slots: mslots,
            next_actions,
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used,
            applicability_satisfied: true,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: true,
            caveat,
            applicability_checks: checks,
            certificates,
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
            inputs_doc: verify_inputs_doc(snap_id, include_optional),
        },
    )
}

struct FinalizeVerifyEstablishedArgs<'a> {
    ctx: &'a CompileCtx<'a>,
    snap_id: &'a str,
    canon: &'a str,
    eff_cache_key: Option<&'a archsig_ir::store::CommandCacheKey>,
    include_optional: bool,
    target_names: &'a [String],
    checked_total: usize,
    not_applicable_total: usize,
    inv_eval_docs: Vec<WireJson>,
    optional_warning_findings: Vec<Finding>,
    cert_ctx: &'a VerifyCertAttachCtx<'a>,
}

fn finalize_verify_established(
    args: FinalizeVerifyEstablishedArgs<'_>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let FinalizeVerifyEstablishedArgs {
        ctx,
        snap_id,
        canon,
        eff_cache_key,
        include_optional,
        target_names,
        checked_total,
        not_applicable_total,
        inv_eval_docs,
        optional_warning_findings,
        cert_ctx,
    } = args;

    let mut certificates = BTreeMap::new();
    certificates.insert(
        "ground_eval".to_owned(),
        WireJson::obj([
            ("checked_tuples", WireJson::Nat(checked_total as u64)),
            (
                "not_applicable_tuples",
                WireJson::Nat(not_applicable_total as u64),
            ),
            ("invariants", WireJson::Arr(inv_eval_docs)),
        ]),
    );
    let target_invs: Vec<&archsig_ir::IrInvariant> = target_names
        .iter()
        .filter_map(|qname| ctx.ir.constraint_system.invariants.get(qname))
        .collect();
    let open_report =
        crate::verify::open_domain::evaluate_open_domain_coverage(ctx, snap_id, &target_invs)?;
    if let Some((sig, detail)) = open_report.interrupted {
        return finalize_interrupted(
            ctx,
            "verify",
            canon,
            sig,
            detail,
            vec![BackendKind::BasicEval, BackendKind::Partial],
            verify_inputs_doc(snap_id, include_optional),
        );
    }
    if open_report.undetermined.is_some()
        || (open_report.has_type_wide_forall && !open_report.all_covered)
    {
        cert_ctx.attach(&mut certificates, Verdict::Undetermined);
        return crate::verify::open_domain::finalize_open_domain_undetermined_with_extra(
            ctx,
            crate::verify::open_domain::OpenDomainUndetArgs {
                snap_id,
                canonical_args: canon,
                cache_key: eff_cache_key,
                open_report,
                certificates,
                extra_checks: Vec::new(),
                backends_used: vec![BackendKind::BasicEval, BackendKind::Partial],
                missing_slots: Vec::new(),
                extra_findings: optional_warning_findings,
                extra_next_actions: Vec::new(),
                include_optional,
            },
        );
    }
    let mut backends_used = vec![BackendKind::BasicEval];
    let mut checks = Vec::new();
    if open_report.has_any_forall {
        certificates.insert(
            "open_domain".to_owned(),
            open_report.to_certificate_wire_json(false),
        );
        backends_used.push(BackendKind::Partial);
        checks = open_report.checks;
    }
    cert_ctx.attach(&mut certificates, Verdict::Established);
    let opt_suffix = if optional_warning_findings.is_empty() {
        String::new()
    } else {
        format!(
            " (with {} optional advisory warning(s))",
            optional_warning_findings.len()
        )
    };
    let summary = if not_applicable_total > 0 {
        format!(
            "all {} invariant(s) established on `{snap_id}` ({checked_total} assignment tuple(s) checked, {not_applicable_total} not_applicable){opt_suffix}",
            target_names.len()
        )
    } else {
        format!(
            "all {} invariant(s) established on `{snap_id}` ({checked_total} assignment tuple(s) checked){opt_suffix}",
            target_names.len()
        )
    };
    finalize_compute_outcome(
        ctx,
        eff_cache_key,
        ComputeOutcomeArgs {
            command: "verify",
            canonical_args: canon,
            verdict: Verdict::Established,
            interrupt_kind: None,
            summary,
            findings: optional_warning_findings,
            candidates: Vec::new(),
            missing_slots: Vec::new(),
            next_actions: Vec::new(),
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used,
            applicability_satisfied: true,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: true,
            caveat: "all ground subjects verified on typed snapshot model".to_owned(),
            applicability_checks: checks,
            certificates,
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
            inputs_doc: verify_inputs_doc(snap_id, include_optional),
        },
    )
}

fn compile_and_run_verify_with_jobs_inner(
    ctx: &CompileCtx<'_>,
    req: &VerifyRequest,
    jobs: usize,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let eff_req = validate_and_normalize_verify_request(ctx, req)?;
    let req = &eff_req;

    let mut overlay = match preload_verify_handle(ctx, req)? {
        PreloadedVerifyHandle::None => None,
        PreloadedVerifyHandle::Overlay(ov) => Some(ov),
        PreloadedVerifyHandle::Realization(hid, mr) => {
            let canon = req.canonical_args(&format!("realization:{}", mr.trace_id));
            let cache_key = make_cache_key(ctx, "verify", &canon);
            if let Some(hit) = try_load_cached_compute(ctx, &cache_key)? {
                return Ok(hit);
            }
            return crate::verify::safe_scheme_realization::run_verify_safe_scheme_on_realization(
                ctx,
                &mr,
                &hid,
                &canon,
                Some(&cache_key),
                req,
            );
        }
    };

    let effective_snap_opt = req
        .snapshot
        .as_deref()
        .or_else(|| overlay.as_ref().and_then(|o| o.snapshot_id.as_deref()));
    let snap_id = resolve_target_snapshot(ctx.ir, effective_snap_opt).map_err(eval_err_to_ir)?;

    if let Some(ov) = overlay.as_mut() {
        if ov.snapshot_id.as_deref().is_some_and(|s| s != snap_id) {
            let hraw = req.on_handle.as_deref().unwrap_or("");
            crate::plan_obs::hankel_handle::validate_overlay_for_target_snapshot(
                ctx.ir, &snap_id, ov, hraw,
            )?;
        }
        ov.snapshot_id = Some(snap_id.clone());
    }

    let canon = req.canonical_args(&snap_id);
    let cache_key = make_cache_key(ctx, "verify", &canon);
    if req.from_diff.is_none()
        && let Some(hit) = try_load_cached_compute(ctx, &cache_key)?
    {
        return Ok(hit);
    }

    let violation_limit = match &req.mode {
        VerifyMode::SafeScheme { .. } => {
            if let Some(ov) = overlay.as_ref() {
                let synth_ir =
                    crate::plan_obs::hankel_handle::apply_overlay_to_ir(ctx.ir, &snap_id, ov);
                let mut sub_ctx = *ctx;
                sub_ctx.ir = &synth_ir;
                return run_verify_safe_scheme(&sub_ctx, &snap_id, &canon, Some(&cache_key), req);
            }
            return run_verify_safe_scheme(ctx, &snap_id, &canon, Some(&cache_key), req);
        }
        VerifyMode::ClosedScope { .. } => {
            return run_verify_open_repair(ctx, &snap_id, &canon, Some(&cache_key), req);
        }
        VerifyMode::EvalView { view } => {
            return run_verify_eval_view(
                ctx,
                &snap_id,
                view,
                &VerifyEvalOptions {
                    snapshot: Some(snap_id.clone()),
                    targets: req.targets.clone(),
                    bindings: req.bindings.clone(),
                    overlay,
                    excluded_subjects: None,
                },
                &canon,
                Some(&cache_key),
            );
        }
        VerifyMode::Invariants {
            violation_limit: Some(ViolationLimit::UpTo(0)),
        } => {
            return Err(IrError::usage(
                "invalid_flag_value",
                "`--max-violations` must be >= 1",
            ));
        }
        VerifyMode::Invariants { violation_limit } => {
            violation_limit.unwrap_or(ViolationLimit::UpTo(DEFAULT_MAX_VIOLATIONS))
        }
    };

    let has_overlay = overlay.is_some();
    let target_names: Vec<String> = if req.targets.is_empty() && req.law_module.is_none() {
        ctx.ir
            .constraint_system
            .invariants
            .values()
            .filter(|i| i.role == InvariantRole::Required)
            .map(|i| i.qname.clone())
            .collect()
    } else {
        let mut deduped = Vec::with_capacity(req.targets.len());
        let mut seen = std::collections::BTreeSet::new();
        for t in &req.targets {
            let inv = resolve_invariant(ctx.ir, t).map_err(eval_err_to_ir)?;
            if seen.insert(inv.qname.clone()) {
                deduped.push(inv.qname.clone());
            }
        }
        deduped
    };

    let digest_ctx = (!has_overlay).then(|| EvalDigestContext::new(ctx.ir, &req.bindings));

    let incremental_plan: Option<IncrementalPlan> = if let Some(raw_diff) = &req.from_diff {
        let Some(sd) = ctx.state_dir else {
            return Err(IrError::usage(
                "missing_state_dir",
                "`--from-diff <handle>` requires a persistent state directory",
            ));
        };
        let dctx = digest_ctx
            .as_ref()
            .expect("from_diff is mutually exclusive with --on overlay");
        Some(plan_incremental_verify(IncrementalVerifyArgs {
            ir: ctx.ir,
            digest_ctx: dctx,
            state_dir: sd,
            snap_id: &snap_id,
            violation_limit,
            target_names: &target_names,
            raw_diff_href: raw_diff,
            explicit_baseline: req.baseline_handle.as_deref(),
        })?)
    } else {
        None
    };

    let optional_target_names: Vec<String> = if req.include_optional {
        let req_set: std::collections::BTreeSet<&str> =
            target_names.iter().map(String::as_str).collect();
        ctx.ir
            .constraint_system
            .invariants
            .values()
            .filter(|i| i.role == InvariantRole::Optional)
            .filter(|i| req.law_module.as_deref().is_none_or(|lm| i.module == lm))
            .filter(|i| !req_set.contains(i.qname.as_str()))
            .map(|i| i.qname.clone())
            .collect()
    } else {
        Vec::new()
    };

    let eval_target_names: Vec<String> = {
        let mut names = match &incremental_plan {
            Some(plan) => plan.reverify_invariants.clone(),
            None => target_names.clone(),
        };
        names.extend(optional_target_names.iter().cloned());
        names
    };
    let opts = VerifyEvalOptions {
        snapshot: Some(snap_id.clone()),
        targets: if incremental_plan.is_none()
            && req.targets.is_empty()
            && req.law_module.is_none()
            && optional_target_names.is_empty()
        {
            Vec::new()
        } else {
            eval_target_names.clone()
        },
        bindings: req.bindings.clone(),
        overlay,
        excluded_subjects: None,
    };

    let eval_res = match evaluate_verify_invariants(
        ctx,
        &snap_id,
        &eval_target_names,
        &opts,
        jobs,
        violation_limit,
    ) {
        Ok(r) => r,
        Err(e @ (EvalError::Interrupted { .. } | EvalError::Undetermined { .. })) => {
            return handle_eval_error(
                ctx,
                EvalErrorHandleArgs {
                    command: "verify",
                    canonical_args: &canon,
                    cache_key: if incremental_plan.is_some() {
                        None
                    } else {
                        Some(&cache_key)
                    },
                    snap_id: Some(&snap_id),
                    backends_used: vec![BackendKind::BasicEval],
                    inputs_doc: verify_inputs_doc(&snap_id, req.include_optional),
                },
                e,
            );
        }
        Err(e) => return Err(eval_err_to_ir(e)),
    };

    let eval_by_qname: BTreeMap<String, &InvariantEvalOutcome> = eval_res
        .iter()
        .map(|out| (out.qname.clone(), out))
        .collect();

    // 1. 具体的な違反・欠測・非欠測 Undetermined を `target_names` 順で集計する。
    let mut agg = aggregate_verify_outcomes(AggregateVerifyInputs {
        ctx,
        req,
        snap_id: &snap_id,
        target_names: &target_names,
        violation_limit,
        digest_ctx: digest_ctx.as_ref(),
        incremental_plan: incremental_plan.as_ref(),
        eval_by_qname: &eval_by_qname,
    });

    // 1b. `--include-optional` 指定時、`invariant optional` を非ブロッキング警告として集計する（#8591, R8 Minor-2）。
    let (optional_warning_findings, optional_cert_opt) = match collect_optional_invariant_warnings(
        ctx,
        &snap_id,
        req.law_module.as_deref(),
        req.include_optional,
        &optional_target_names,
        &eval_by_qname,
    )? {
        OptionalAuditStep::Interrupted(sig, detail) => {
            return finalize_interrupted(
                ctx,
                "verify",
                &canon,
                sig,
                detail,
                vec![BackendKind::BasicEval, BackendKind::Partial],
                verify_inputs_doc(&snap_id, true),
            );
        }
        OptionalAuditStep::Done { findings, cert } => (findings, cert),
    };

    let eff_cache_key = if incremental_plan.is_some() {
        None
    } else {
        Some(&cache_key)
    };
    let cert_ctx = VerifyCertAttachCtx {
        snap_id: &snap_id,
        bindings: &req.bindings,
        violation_limit,
        has_overlay,
        outcome_records: &agg.outcome_records,
        incremental_plan: incremental_plan.as_ref(),
        total_targets: target_names.len(),
        optional_cert_opt: optional_cert_opt.as_ref(),
    };

    let mut unpreserved_open_refutation: Option<crate::verify::open_domain::OpenDomainReport> =
        None;
    if !agg.violation_findings.is_empty() {
        match crate::verify::open_domain::filter_open_domain_preserved_refutations(
            ctx,
            &snap_id,
            agg.violation_findings,
        )? {
            crate::verify::open_domain::OpenDomainRefutationFilter::Interrupted(sig, detail) => {
                return finalize_interrupted(
                    ctx,
                    "verify",
                    &canon,
                    sig,
                    detail,
                    vec![BackendKind::BasicEval, BackendKind::Partial],
                    verify_inputs_doc(&snap_id, req.include_optional),
                );
            }
            crate::verify::open_domain::OpenDomainRefutationFilter::AllUnpreserved { report } => {
                if agg.has_missing {
                    unpreserved_open_refutation = Some(report);
                } else {
                    let extra_actions =
                        collect_non_missing_undet_actions(&eval_res, &optional_target_names);
                    let mut certs = BTreeMap::new();
                    cert_ctx.attach(&mut certs, Verdict::Undetermined);
                    let mut extra_f = agg.non_missing_undet_findings;
                    extra_f.extend(optional_warning_findings);
                    return crate::verify::open_domain::finalize_open_domain_undetermined_with_extra(
                        ctx,
                        crate::verify::open_domain::OpenDomainUndetArgs {
                            snap_id: &snap_id,
                            canonical_args: &canon,
                            cache_key: eff_cache_key,
                            open_report: report,
                            certificates: certs,
                            extra_checks: Vec::new(),
                            backends_used: vec![BackendKind::BasicEval, BackendKind::Partial],
                            missing_slots: Vec::new(),
                            extra_findings: extra_f,
                            extra_next_actions: extra_actions,
                            include_optional: req.include_optional,
                        },
                    );
                }
            }
            crate::verify::open_domain::OpenDomainRefutationFilter::Preserved {
                findings,
                report,
            } => {
                return finalize_verify_refuted(FinalizeVerifyRefutedArgs {
                    ctx,
                    snap_id: &snap_id,
                    canon: &canon,
                    eff_cache_key,
                    violation_limit,
                    include_optional: req.include_optional,
                    preserved_findings: findings,
                    ref_report: report,
                    violation_totals_by_inv: &agg.violation_totals_by_inv,
                    coexisting_missing_slots: &agg.coexisting_missing_slots,
                    optional_warning_findings,
                    cert_ctx: &cert_ctx,
                });
            }
        }
    }

    // 2. 欠測依存が残る場合は `partial`（経路 2）へ引き継ぐ。
    if agg.has_missing {
        let mut extra_certs = BTreeMap::new();
        cert_ctx.attach(&mut extra_certs, Verdict::Undetermined);
        let ordered_target_invs: Vec<&archsig_ir::IrInvariant> = target_names
            .iter()
            .filter_map(|qname| ctx.ir.constraint_system.invariants.get(qname))
            .collect();
        let opt_set: std::collections::BTreeSet<&str> =
            optional_target_names.iter().map(String::as_str).collect();
        let req_eval_res: Vec<InvariantEvalOutcome> = eval_res
            .iter()
            .filter(|out| !opt_set.contains(out.qname.as_str()))
            .cloned()
            .collect();
        return run_verify_partial_with_jobs(
            ctx,
            PartialVerifyArgs {
                snap_id: &snap_id,
                canonical_args: &canon,
                cache_key: eff_cache_key,
                eval_outcomes: &req_eval_res,
                all_target_invs: ordered_target_invs,
                extra_not_applicable: agg.inherited_not_applicable_total,
                extra_certificates: extra_certs,
                opts: &opts,
                non_missing_undet: &agg.non_missing_undet_findings,
                optional_warnings: &optional_warning_findings,
                include_optional: req.include_optional,
                unpreserved_open_refutation,
                jobs,
            },
        );
    }

    // 2b. 欠測以外の Undetermined を返す。
    if !agg.non_missing_undet_findings.is_empty() {
        let first_summary = agg.non_missing_undet_findings[0].title.clone();
        let next_actions = collect_non_missing_undet_actions(&eval_res, &optional_target_names);
        let mut certificates = BTreeMap::new();
        cert_ctx.attach(&mut certificates, Verdict::Undetermined);
        agg.non_missing_undet_findings
            .extend(optional_warning_findings);
        return finalize_compute_outcome(
            ctx,
            eff_cache_key,
            ComputeOutcomeArgs {
                command: "verify",
                canonical_args: &canon,
                verdict: Verdict::Undetermined,
                interrupt_kind: None,
                summary: first_summary,
                findings: agg.non_missing_undet_findings,
                candidates: Vec::new(),
                missing_slots: Vec::new(),
                next_actions,
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                backends_used: vec![BackendKind::BasicEval],
                applicability_satisfied: false,
                bounded: false,
                vacuously_true_empty_fiber: false,
                reevaluation_verified: false,
                caveat:
                    "invariant outside finite ground evaluator scope or resource limit exceeded"
                        .to_owned(),
                applicability_checks: Vec::new(),
                certificates,
                reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
                inputs_doc: verify_inputs_doc(&snap_id, req.include_optional),
            },
        );
    }

    // 3. すべて成立（型全体全称の開領域網羅を検査）
    finalize_verify_established(FinalizeVerifyEstablishedArgs {
        ctx,
        snap_id: &snap_id,
        canon: &canon,
        eff_cache_key,
        include_optional: req.include_optional,
        target_names: &target_names,
        checked_total: agg.checked_total,
        not_applicable_total: agg.not_applicable_total,
        inv_eval_docs: agg.inv_eval_docs,
        optional_warning_findings,
        cert_ctx: &cert_ctx,
    })
}

fn verify_inputs_doc(snap_id: &str, include_optional: bool) -> WireJson {
    if include_optional {
        WireJson::obj([
            ("snapshot", WireJson::Str(snap_id.to_owned())),
            ("include_optional", WireJson::Bool(true)),
        ])
    } else {
        WireJson::obj([("snapshot", WireJson::Str(snap_id.to_owned()))])
    }
}

enum OptionalAuditStep {
    Interrupted(archsig_common::control::Signal, String),
    Done {
        findings: Vec<Finding>,
        cert: Option<WireJson>,
    },
}

fn collect_optional_invariant_warnings(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    law_module: Option<&str>,
    include_optional: bool,
    optional_target_names: &[String],
    eval_by_qname: &BTreeMap<String, &InvariantEvalOutcome>,
) -> IrResult<OptionalAuditStep> {
    let mut optional_warning_findings: Vec<Finding> = Vec::new();
    let mut optional_eval_docs: Vec<WireJson> = Vec::new();
    let mut optional_violated_invs = 0usize;
    let mut optional_undet_invs = 0usize;

    for (opt_idx, qname) in optional_target_names.iter().enumerate() {
        let Some(&out) = eval_by_qname.get(qname) else {
            continue;
        };
        match &out.status {
            InvariantStatus::Established {
                checked_tuples,
                not_applicable_tuples,
            } => {
                let opt_open_uncovered = ctx
                    .ir
                    .constraint_system
                    .invariants
                    .get(qname)
                    .map(|inv| {
                        crate::verify::open_domain::evaluate_open_domain_coverage(
                            ctx,
                            snap_id,
                            &[inv],
                        )
                    })
                    .transpose()?;
                if let Some(opt_open) = opt_open_uncovered {
                    if let Some((sig, detail)) = opt_open.interrupted {
                        return Ok(OptionalAuditStep::Interrupted(sig, detail));
                    }
                    if let Some((code, limit_info, detail)) = opt_open.undetermined {
                        optional_undet_invs += 1;
                        optional_eval_docs.push(WireJson::obj([
                            ("invariant", WireJson::Str(out.qname.clone())),
                            ("role", WireJson::Str("optional".to_owned())),
                            ("status", WireJson::Str("warning_undetermined".to_owned())),
                            ("code", WireJson::Str(code.as_str().to_owned())),
                        ]));
                        let detail_doc = if let Some(info) = &limit_info {
                            archsig_ir::finding_detail::undetermined_detail_with_extras(
                                code,
                                &detail,
                                &[
                                    ("invariant", WireJson::Str(out.qname.clone())),
                                    ("role", WireJson::Str("optional".to_owned())),
                                    ("limit_name", WireJson::Str(info.limit_name.clone())),
                                    ("limit", WireJson::Nat(info.limit)),
                                    ("observed", WireJson::Nat(info.observed)),
                                ],
                            )
                        } else {
                            archsig_ir::finding_detail::undetermined_detail_with_extras(
                                code,
                                &detail,
                                &[
                                    ("invariant", WireJson::Str(out.qname.clone())),
                                    ("role", WireJson::Str("optional".to_owned())),
                                ],
                            )
                        };
                        optional_warning_findings.push(Finding {
                            id: format!("f_opt_open_{opt_idx}"),
                            kind: FindingKind::UndeterminedReason,
                            severity: Severity::Warning,
                            code: FindingCode::Undetermined(code),
                            title: format!("[optional] {detail}"),
                            detail: detail_doc,
                            locations: Vec::new(),
                        });
                    } else if opt_open.has_type_wide_forall && !opt_open.all_covered {
                        optional_undet_invs += 1;
                        optional_eval_docs.push(WireJson::obj([
                            ("invariant", WireJson::Str(out.qname.clone())),
                            ("role", WireJson::Str("optional".to_owned())),
                            ("status", WireJson::Str("warning_undetermined".to_owned())),
                            (
                                "code",
                                WireJson::Str(
                                    archsig_ir::UndeterminedCode::UnobservedDependency
                                        .as_str()
                                        .to_owned(),
                                ),
                            ),
                        ]));
                        let mut f = opt_open.build_uncovered_finding(ctx, snap_id, &[]);
                        f.id = format!("f_opt_open_{opt_idx}");
                        f.severity = Severity::Warning;
                        f.title = format!("[optional] {}", f.title);
                        if let WireJson::Obj(ref mut map) = f.detail {
                            map.insert("invariant".to_owned(), WireJson::Str(out.qname.clone()));
                            map.insert("role".to_owned(), WireJson::Str("optional".to_owned()));
                        }
                        optional_warning_findings.push(f);
                    } else {
                        let st = if *checked_tuples == 0 && *not_applicable_tuples > 0 {
                            "not_applicable"
                        } else {
                            "established"
                        };
                        optional_eval_docs.push(WireJson::obj([
                            ("invariant", WireJson::Str(out.qname.clone())),
                            ("role", WireJson::Str("optional".to_owned())),
                            ("status", WireJson::Str(st.to_owned())),
                            ("checked_tuples", WireJson::Nat(*checked_tuples as u64)),
                            (
                                "not_applicable_tuples",
                                WireJson::Nat(*not_applicable_tuples as u64),
                            ),
                        ]));
                    }
                } else {
                    let st = if *checked_tuples == 0 && *not_applicable_tuples > 0 {
                        "not_applicable"
                    } else {
                        "established"
                    };
                    optional_eval_docs.push(WireJson::obj([
                        ("invariant", WireJson::Str(out.qname.clone())),
                        ("role", WireJson::Str("optional".to_owned())),
                        ("status", WireJson::Str(st.to_owned())),
                        ("checked_tuples", WireJson::Nat(*checked_tuples as u64)),
                        (
                            "not_applicable_tuples",
                            WireJson::Nat(*not_applicable_tuples as u64),
                        ),
                    ]));
                }
            }
            InvariantStatus::Refuted {
                violations,
                total_violations,
                truncated,
                ..
            } => {
                optional_violated_invs += 1;
                optional_eval_docs.push(WireJson::obj([
                    ("invariant", WireJson::Str(out.qname.clone())),
                    ("role", WireJson::Str("optional".to_owned())),
                    ("status", WireJson::Str("warning_violated".to_owned())),
                    (
                        "reported_violations",
                        WireJson::Nat(violations.len() as u64),
                    ),
                    ("total_violations", WireJson::Nat(*total_violations as u64)),
                    ("truncated", WireJson::Bool(*truncated)),
                ]));
                for (v_idx, v) in violations.iter().enumerate() {
                    let formatted_bindings: BTreeMap<String, String> = v
                        .bindings
                        .iter()
                        .map(|(k, val)| (k.clone(), format_ir_value(val)))
                        .collect();
                    let fid = if violations.len() == 1 {
                        format!("f_opt_viol_{opt_idx}")
                    } else {
                        format!("f_opt_viol_{opt_idx}_{v_idx}")
                    };
                    let mut detail_wire =
                        archsig_ir::finding_detail::invariant_violated_detail_with_counts(
                            &out.qname,
                            &formatted_bindings,
                            &v.detail,
                            v_idx,
                            *total_violations,
                            *truncated,
                        );
                    if let WireJson::Obj(ref mut map) = detail_wire {
                        map.insert("role".to_owned(), WireJson::Str("optional".to_owned()));
                    }
                    optional_warning_findings.push(Finding {
                        id: fid,
                        kind: FindingKind::Violation,
                        severity: Severity::Warning,
                        code: FindingCode::Domain(archsig_ir::DomainFindingCode::InvariantViolated),
                        title: format!("[optional] {}", v.detail),
                        detail: detail_wire,
                        locations: v.locations.clone(),
                    });
                }
            }
            InvariantStatus::Undetermined {
                code,
                limit_info,
                missing_slots,
                detail,
                locations,
                ..
            } => {
                optional_undet_invs += 1;
                optional_eval_docs.push(WireJson::obj([
                    ("invariant", WireJson::Str(out.qname.clone())),
                    ("role", WireJson::Str("optional".to_owned())),
                    ("status", WireJson::Str("warning_undetermined".to_owned())),
                    ("code", WireJson::Str(code.as_str().to_owned())),
                ]));
                let mut detail_doc = if *code == archsig_ir::UndeterminedCode::UnobservedDependency
                {
                    let slot_strs: Vec<String> = missing_slots
                        .iter()
                        .map(|s| format!("{}.{}", s.subject, s.field))
                        .collect();
                    archsig_ir::finding_detail::unobserved_dependency_detail(
                        detail.clone(),
                        slot_strs,
                        &[("invariant", WireJson::Str(out.qname.clone()))],
                    )
                } else if *code == archsig_ir::UndeterminedCode::GuardedOperationRequiresModelCheck
                {
                    archsig_ir::finding_detail::guarded_ops_detail(
                        detail,
                        crate::shigure_bridge::collect_ir_guarded_operations_in_module(
                            ctx.ir, law_module,
                        ),
                        Some(snap_id),
                    )
                } else if let Some(info) = limit_info {
                    archsig_ir::finding_detail::undetermined_detail_with_extras(
                        *code,
                        detail,
                        &[
                            ("invariant", WireJson::Str(out.qname.clone())),
                            ("limit_name", WireJson::Str(info.limit_name.clone())),
                            ("limit", WireJson::Nat(info.limit)),
                            ("observed", WireJson::Nat(info.observed)),
                        ],
                    )
                } else {
                    archsig_ir::finding_detail::undetermined_detail_with_extras(
                        *code,
                        detail,
                        &[("invariant", WireJson::Str(out.qname.clone()))],
                    )
                };
                if let WireJson::Obj(ref mut map) = detail_doc {
                    map.insert("invariant".to_owned(), WireJson::Str(out.qname.clone()));
                    map.insert("role".to_owned(), WireJson::Str("optional".to_owned()));
                }
                optional_warning_findings.push(Finding {
                    id: format!("f_opt_undet_{opt_idx}"),
                    kind: FindingKind::UndeterminedReason,
                    severity: Severity::Warning,
                    code: FindingCode::Undetermined(*code),
                    title: format!("[optional] {detail}"),
                    detail: detail_doc,
                    locations: locations.clone(),
                });
            }
        }
    }

    let cert = include_optional.then(|| {
        WireJson::obj([
            (
                "checked_invariants",
                WireJson::Nat(optional_target_names.len() as u64),
            ),
            (
                "violated_invariants",
                WireJson::Nat(optional_violated_invs as u64),
            ),
            (
                "undetermined_invariants",
                WireJson::Nat(optional_undet_invs as u64),
            ),
            (
                "warning_count",
                WireJson::Nat(optional_warning_findings.len() as u64),
            ),
            ("invariants", WireJson::Arr(optional_eval_docs)),
        ])
    });
    Ok(OptionalAuditStep::Done {
        findings: optional_warning_findings,
        cert,
    })
}

fn run_verify_eval_view(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    view_target: &str,
    opts: &VerifyEvalOptions,
    canon: &str,
    cache_key: Option<&archsig_ir::store::CommandCacheKey>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let out = match evaluate_view(ctx.ir, view_target, opts, Some(ctx.control)) {
        Ok(o) => o,
        Err(e @ (EvalError::Interrupted { .. } | EvalError::Undetermined { .. })) => {
            return handle_eval_error(
                ctx,
                EvalErrorHandleArgs {
                    command: "verify",
                    canonical_args: canon,
                    cache_key,
                    snap_id: Some(snap_id),
                    backends_used: vec![BackendKind::BasicEval],
                    inputs_doc: WireJson::obj([
                        ("snapshot", WireJson::Str(snap_id.to_owned())),
                        ("view", WireJson::Str(view_target.to_owned())),
                    ]),
                },
                e,
            );
        }
        Err(e) => return Err(eval_err_to_ir(e)),
    };
    match out.value {
        EvalVal::Known(iv) => finalize_compute_outcome(
            ctx,
            cache_key,
            ComputeOutcomeArgs {
                command: "verify",
                canonical_args: canon,
                verdict: Verdict::Established,
                interrupt_kind: None,
                summary: format!("{} = {}", out.view_qname, format_ir_value(&iv)),
                findings: Vec::new(),
                candidates: Vec::new(),
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                backends_used: vec![BackendKind::BasicEval],
                applicability_satisfied: true,
                bounded: false,
                vacuously_true_empty_fiber: false,
                reevaluation_verified: true,
                caveat: "deterministic view evaluation".to_owned(),
                applicability_checks: Vec::new(),
                certificates: BTreeMap::from([(
                    "eval".to_owned(),
                    WireJson::obj([
                        ("view", WireJson::Str(out.view_qname.clone())),
                        ("value", WireJson::Str(format_ir_value(&iv))),
                    ]),
                )]),
                reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
                inputs_doc: WireJson::obj([("snapshot", WireJson::Str(snap_id.to_owned()))]),
            },
        ),
        EvalVal::Unknown { missing_slots } => {
            let mslots: Vec<MissingSlot> = missing_slots
                .iter()
                .map(|k| MissingSlot {
                    snapshot: k.snapshot.clone(),
                    subject: k.subject.clone(),
                    field: k.display_field(),
                    field_type: slot_key_to_ir_type(ctx.ir, k),
                    suggested_locations: out.locations.clone(),
                })
                .collect();
            finalize_compute_outcome(
                ctx,
                cache_key,
                ComputeOutcomeArgs {
                    command: "verify",
                    canonical_args: canon,
                    verdict: Verdict::Undetermined,
                    interrupt_kind: None,
                    summary: format!("view `{}` depends on unobserved slot(s)", out.view_qname),
                    findings: vec![Finding {
                        id: "f_eval_missing".to_owned(),
                        kind: FindingKind::UndeterminedReason,
                        severity: Severity::Blocking,
                        code: FindingCode::Undetermined(
                            archsig_ir::UndeterminedCode::UnobservedDependency,
                        ),
                        title: format!("view `{}` 評価に未観測スロットが必要です", out.view_qname),
                        detail: archsig_ir::finding_detail::unobserved_dependency_detail(
                            format!("view `{}` depends on unobserved slot(s)", out.view_qname),
                            crate::shigure_bridge::missing_slot_labels(&mslots),
                            &[
                                ("view", WireJson::Str(out.view_qname.clone())),
                                ("target_kind", WireJson::Str("view".to_owned())),
                            ],
                        ),
                        locations: out.locations,
                    }],
                    candidates: Vec::new(),
                    missing_slots: mslots,
                    next_actions: vec![archsig_ir::NextAction::RunCommand {
                        command: "archsig plan-obs --from <handle>".to_owned(),
                        reason: "missing slot required to evaluate view".to_owned(),
                    }],
                    scope_kind: ProofScopeKind::PartialEvaluation,
                    backends_used: vec![BackendKind::BasicEval],
                    applicability_satisfied: true,
                    bounded: false,
                    vacuously_true_empty_fiber: false,
                    reevaluation_verified: false,
                    caveat: "view depends on missing field".to_owned(),
                    applicability_checks: Vec::new(),
                    certificates: BTreeMap::new(),
                    reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
                    inputs_doc: WireJson::obj([("snapshot", WireJson::Str(snap_id.to_owned()))]),
                },
            )
        }
    }
}
