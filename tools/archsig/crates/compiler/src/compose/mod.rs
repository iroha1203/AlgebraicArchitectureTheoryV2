//! Stage B-3 パス 3 `compose` 全 6 モードディスパッチャおよび共通ヘルパ（`computations.md §2.3`）。

pub(crate) mod assemble;
pub(crate) mod assemble_eval;
pub(crate) mod assemble_nat;
pub(crate) mod compare_reading;
pub(crate) mod compare_reading_nerve;
pub(crate) mod holonomy_lift;
pub(crate) mod internal_replace;
pub(crate) mod merge;
pub(crate) mod merge_multi;
pub(crate) mod merge_overlap;
pub(crate) mod migrate;
pub(crate) mod migrate_protocol;
pub(crate) mod migrate_reeval;
pub(crate) mod migrate_transfer;
pub(crate) mod migrate_tree;
pub(crate) mod modular_domain;
pub(crate) mod part7_recon;
pub(crate) mod spectral_diag;
pub(crate) mod tower_lim1;
pub(crate) mod visibility;
pub(crate) mod visibility_affine;

pub(crate) use crate::poly_lower::polyexpr_to_affine_row;
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, actions_for_undetermined, eval_err_to_ir,
    finalize_compute_outcome, finalize_interrupted, make_cache_key,
    make_guarded_undetermined_finding, make_resource_limit_finding, make_undetermined_finding,
    map_shigure_verdict, map_silence_reason, shigure_checks_to_ir, silence_reason_limit_info,
    silence_reason_to_finding_detail, slot_keys_to_missing_slots, try_load_cached_compute,
};
use archsig_common::control::Signal;
use archsig_eval::EvalError;
use archsig_ir::model::{IrChange, IrCorrespondence, IrExpose, IrMigration};
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, Finding, FindingCode, FindingKind, InvariantRole,
    IrError, IrInvariant, IrRat, IrResult, MissingSlot, NextAction, ProofScopeKind,
    ResourceLimitInfo, ResponseEnvelope, Severity, SourceLocation, UndeterminedCode, UnifiedIr,
    Verdict, WireJson, WireJsonExt,
};
use archsig_shigure::ir::result::SilenceReason;
use archsig_shigure::ir::result::{SolverOutcome, Verdict as ShVerdict};
use archsig_shigure::ir::term::{CoeffDomain, ScalarLit};
use num_bigint::BigUint;
use std::collections::{BTreeMap, BTreeSet};

/// `archsig compose` の実行モード（6 モード）。
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ComposeMode {
    Assemble,
    Merge,
    Visibility,
    InternalReplace,
    Migrate,
    CompareReading,
}

impl ComposeMode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Assemble => "assemble",
            Self::Merge => "merge",
            Self::Visibility => "visibility",
            Self::InternalReplace => "internal_replace",
            Self::Migrate => "migrate",
            Self::CompareReading => "compare_reading",
        }
    }
}

/// `archsig compose` 実行要求（排他 6 モード）。
#[derive(Clone, Debug)]
pub enum ComposeRequest {
    Assemble {
        correspondences: Vec<String>,
        snapshots: Vec<String>,
        joins: Vec<String>,
    },
    Merge {
        handles: Vec<String>,
        exposes: Vec<String>,
        correspondences: Vec<String>,
        snapshots: Vec<String>,
        change: Option<String>,
        law_module: Option<String>,
    },
    Visibility {
        exposes: Vec<String>,
        snapshots: Vec<String>,
        change: Option<String>,
    },
    InternalReplace {
        exposes: Vec<String>,
        correspondences: Vec<String>,
        snapshots: Vec<String>,
        change: Option<String>,
        before_law: Option<String>,
        after_law: Option<String>,
    },
    Migrate {
        correspondences: Vec<String>,
        snapshots: Vec<String>,
        migration: Option<String>,
        max_steps: Option<u64>,
        from_phase: Option<String>,
        to_phase: Option<String>,
        require_full_domain: bool,
    },
    CompareReading {
        coarse: Option<String>,
        fine: Option<String>,
        correspondences: Vec<String>,
        snapshots: Vec<String>,
        coeff_target: Option<String>,
    },
}

impl Default for ComposeRequest {
    fn default() -> Self {
        Self::Assemble {
            correspondences: Vec::new(),
            snapshots: Vec::new(),
            joins: Vec::new(),
        }
    }
}

impl ComposeRequest {
    pub const fn mode(&self) -> ComposeMode {
        match self {
            Self::Assemble { .. } => ComposeMode::Assemble,
            Self::Merge { .. } => ComposeMode::Merge,
            Self::Visibility { .. } => ComposeMode::Visibility,
            Self::InternalReplace { .. } => ComposeMode::InternalReplace,
            Self::Migrate { .. } => ComposeMode::Migrate,
            Self::CompareReading { .. } => ComposeMode::CompareReading,
        }
    }

    pub fn canonical_args(&self) -> String {
        let opt_str = |v: Option<&str>| -> WireJson {
            v.map_or(WireJson::Null, |s| WireJson::Str(s.to_owned()))
        };
        let str_arr = |xs: &[String]| -> WireJson {
            WireJson::Arr(xs.iter().cloned().map(WireJson::Str).collect())
        };
        let (
            correspondences,
            snapshots,
            joins,
            handles,
            exposes,
            change,
            before_law,
            after_law,
            migration,
            max_steps,
            from_phase,
            to_phase,
            require_full_domain,
            coarse,
            fine,
            coeff_target,
        ) = match self {
            Self::Assemble {
                correspondences,
                snapshots,
                joins,
            } => (
                correspondences.as_slice(),
                snapshots.as_slice(),
                joins.as_slice(),
                &[][..],
                &[][..],
                None,
                None,
                None,
                None,
                None,
                None,
                None,
                false,
                None,
                None,
                None,
            ),
            Self::Merge {
                handles,
                exposes,
                correspondences,
                snapshots,
                change,
                law_module: _,
            } => (
                correspondences.as_slice(),
                snapshots.as_slice(),
                &[][..],
                handles.as_slice(),
                exposes.as_slice(),
                change.as_deref(),
                None,
                None,
                None,
                None,
                None,
                None,
                false,
                None,
                None,
                None,
            ),
            Self::Visibility {
                exposes,
                snapshots,
                change,
            } => (
                &[][..],
                snapshots.as_slice(),
                &[][..],
                &[][..],
                exposes.as_slice(),
                change.as_deref(),
                None,
                None,
                None,
                None,
                None,
                None,
                false,
                None,
                None,
                None,
            ),
            Self::InternalReplace {
                exposes,
                correspondences,
                snapshots,
                change,
                before_law,
                after_law,
            } => (
                correspondences.as_slice(),
                snapshots.as_slice(),
                &[][..],
                &[][..],
                exposes.as_slice(),
                change.as_deref(),
                before_law.as_deref(),
                after_law.as_deref(),
                None,
                None,
                None,
                None,
                false,
                None,
                None,
                None,
            ),
            Self::Migrate {
                correspondences,
                snapshots,
                migration,
                max_steps,
                from_phase,
                to_phase,
                require_full_domain,
            } => (
                correspondences.as_slice(),
                snapshots.as_slice(),
                &[][..],
                &[][..],
                &[][..],
                None,
                None,
                None,
                migration.as_deref(),
                *max_steps,
                from_phase.as_deref(),
                to_phase.as_deref(),
                *require_full_domain,
                None,
                None,
                None,
            ),
            Self::CompareReading {
                coarse,
                fine,
                correspondences,
                snapshots,
                coeff_target,
            } => (
                correspondences.as_slice(),
                snapshots.as_slice(),
                &[][..],
                &[][..],
                &[][..],
                None,
                None,
                None,
                None,
                None,
                None,
                None,
                false,
                coarse.as_deref(),
                fine.as_deref(),
                coeff_target.as_deref(),
            ),
        };
        let mut pairs = vec![
            ("mode", WireJson::Str(self.mode().as_str().to_owned())),
            ("correspondences", str_arr(correspondences)),
            ("snapshots", str_arr(snapshots)),
            ("joins", str_arr(joins)),
            ("handles", str_arr(handles)),
            ("exposes", str_arr(exposes)),
            ("change", opt_str(change)),
            ("before_law", opt_str(before_law)),
            ("after_law", opt_str(after_law)),
            ("migration", opt_str(migration)),
            ("max_steps", max_steps.map_or(WireJson::Null, WireJson::Nat)),
            ("from_phase", opt_str(from_phase)),
            ("to_phase", opt_str(to_phase)),
            ("require_full_domain", WireJson::Bool(require_full_domain)),
            ("coarse", opt_str(coarse)),
            ("fine", opt_str(fine)),
            ("coeff_target", opt_str(coeff_target)),
        ];
        if let Self::Merge {
            law_module: Some(lm),
            ..
        } = self
        {
            pairs.push(("law_module", WireJson::Str(lm.clone())));
        }
        WireJson::obj(pairs).to_canonical_json_line()
    }
}

/// 統一 IR から `compose` 全 6 モードを実行し、封筒＋監査証跡を返す。
pub fn compile_and_run_compose(
    ctx: &CompileCtx<'_>,
    req: &ComposeRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    archsig_shigure::control::run_with_context(&ctx.ir.limits, ctx.control, || {
        compile_and_run_compose_inner(ctx, req)
    })
}

fn compile_and_run_compose_inner(
    ctx: &CompileCtx<'_>,
    req: &ComposeRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    if let Err(sig) = ctx
        .control
        .checkpoint(archsig_common::control::Checkpoint::Work)
    {
        return finalize_interrupted(
            ctx,
            "compose",
            &req.canonical_args(),
            sig,
            "cancelled before compose".to_owned(),
            vec![],
            WireJson::obj([("mode", WireJson::Str(req.mode().as_str().to_owned()))]),
        );
    }

    let canon = req.canonical_args();
    let cache_key = make_cache_key(ctx, "compose", &canon);
    let preloaded_merge = if let ComposeRequest::Merge { handles, .. } = req
        && handles.len() >= 2
    {
        Some(crate::compose::merge::load_overlays_from_handles(
            ctx, handles,
        )?)
    } else {
        None
    };
    if let Some(hit) = try_load_cached_compute(ctx, &cache_key)? {
        return Ok(hit);
    }

    match req.mode() {
        ComposeMode::Assemble => {
            crate::compose::assemble::run_assemble(ctx, &canon, Some(&cache_key), req)
        }
        ComposeMode::Merge => crate::compose::merge::run_merge_with_preloaded(
            ctx,
            &canon,
            Some(&cache_key),
            req,
            preloaded_merge,
        ),
        ComposeMode::Visibility => {
            crate::compose::visibility::run_visibility(ctx, &canon, Some(&cache_key), req)
        }
        ComposeMode::InternalReplace => crate::compose::internal_replace::run_internal_replace(
            ctx,
            &canon,
            Some(&cache_key),
            req,
        ),
        ComposeMode::Migrate => {
            crate::compose::migrate::run_migrate(ctx, &canon, Some(&cache_key), req)
        }
        ComposeMode::CompareReading => {
            crate::compose::compare_reading::run_compare_reading(ctx, &canon, Some(&cache_key), req)
        }
    }
}

pub(crate) fn resolve_change_ir<'a>(ir: &'a UnifiedIr, target: &str) -> IrResult<&'a IrChange> {
    crate::solve::finite_repair::resolve_change_decl(ir, target).map_err(eval_err_to_ir)
}

pub(crate) fn rat_or_int_to_rat(r: &IrRat) -> Option<archsig_shigure::algebra::scalar::Rat> {
    archsig_shigure::algebra::scalar::Rat::new(r.num().clone(), r.den().clone())
}

pub(crate) fn resolve_expose<'a>(ir: &'a UnifiedIr, target: &str) -> IrResult<&'a IrExpose> {
    archsig_ir::resolve_named_decl_fmt(
        &ir.visibility_cover.exposes,
        target,
        "expose",
        "expose",
        Some("use `Module.name`"),
    )
    .map(|(_, ex)| ex)
}

pub(crate) fn resolve_migration<'a>(ir: &'a UnifiedIr, target: &str) -> IrResult<&'a IrMigration> {
    archsig_ir::resolve_named_decl_fmt(
        &ir.correspondence_model.migrations,
        target,
        "migration",
        "migration",
        Some("use `Module.name`"),
    )
    .map(|(_, mig)| mig)
}

pub(crate) fn resolve_correspondence_ir<'a>(
    ir: &'a UnifiedIr,
    target: &str,
) -> IrResult<&'a IrCorrespondence> {
    crate::compose::assemble_eval::resolve_correspondence(ir, target).map_err(eval_err_to_ir)
}

pub(crate) fn parse_coeff_target(
    raw: Option<&str>,
    fallback: CoeffDomain,
) -> IrResult<CoeffDomain> {
    let Some(s) = raw else {
        return Ok(fallback);
    };
    let t = s.trim();
    if t.eq_ignore_ascii_case("q") {
        return Ok(CoeffDomain::Q);
    }
    if t.eq_ignore_ascii_case("z") {
        return Ok(CoeffDomain::Z);
    }
    let lower = t.to_ascii_lowercase();
    if let Some(inner) = lower.strip_prefix("fp(").and_then(|r| r.strip_suffix(')'))
        && let Ok(p) = inner.trim().parse::<BigUint>()
        && p >= BigUint::from(2u8)
    {
        return Ok(CoeffDomain::Fp(p));
    }
    Err(IrError::usage(
        "invalid_coeff_target",
        format!("unsupported `--coeff-target` value `{t}`; expected `Q`, `Z`, or `Fp(p)`"),
    ))
}

pub(crate) fn collect_module_required_invs<'a>(
    ir: &'a UnifiedIr,
    module_name: &str,
) -> Vec<&'a IrInvariant> {
    ir.constraint_system
        .invariants
        .values()
        .filter(|i| i.module == module_name && i.role == InvariantRole::Required)
        .collect()
}

pub(crate) struct ShigureComposeArgs<'a> {
    pub(crate) canon: &'a str,
    pub(crate) cache_key: Option<&'a CommandCacheKey>,
    pub(crate) backends: Vec<BackendKind>,
    pub(crate) scope_kind: ProofScopeKind,
    pub(crate) summary: String,
    pub(crate) candidates: Vec<CandidateEntry>,
    pub(crate) findings: Vec<Finding>,
    pub(crate) next_actions: Vec<NextAction>,
    pub(crate) extra_certs: BTreeMap<String, WireJson>,
    pub(crate) inputs_doc: WireJson,
    pub(crate) snap_id: Option<&'a str>,
    pub(crate) bounded: bool,
    pub(crate) reevaluation_verified: bool,
}

pub(crate) fn cancelled_signal_from_condition(cond: &str) -> Option<Signal> {
    let sig_wire = cond.strip_prefix("cancelled:")?;
    match sig_wire {
        "SIGINT" => Some(Signal::Int),
        "SIGTERM" => Some(Signal::Term),
        "timeout" => Some(Signal::Timeout),
        _ => None,
    }
}

pub(crate) fn handle_compose_shigure_outcome(
    ctx: &CompileCtx<'_>,
    args: ShigureComposeArgs<'_>,
    sh_out: &SolverOutcome,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let ShigureComposeArgs {
        canon,
        cache_key,
        backends,
        scope_kind,
        mut summary,
        candidates,
        mut findings,
        mut next_actions,
        mut extra_certs,
        inputs_doc,
        snap_id,
        bounded,
        reevaluation_verified,
    } = args;

    if let ShVerdict::Undetermined(SilenceReason::ApplicabilityConditionNotMet {
        condition,
        detail,
    }) = &sh_out.verdict
        && let Some(sig) = cancelled_signal_from_condition(condition)
    {
        return finalize_interrupted(
            ctx,
            "compose",
            canon,
            sig,
            detail.clone(),
            backends,
            inputs_doc,
        );
    }

    let checks = shigure_checks_to_ir(&sh_out.applicability);
    let mut missing_slots = Vec::new();
    let verdict = map_shigure_verdict(&sh_out.verdict);
    let mut caveat = "composed via exact algebraic solver".to_owned();

    if let ShVerdict::Undetermined(reason) = &sh_out.verdict {
        let limit_info = silence_reason_limit_info(reason);
        let (code, detail, acts) = map_silence_reason(reason);
        if summary.is_empty() {
            summary = detail.clone();
        }
        if let SilenceReason::UnobservedDependency { slots } = reason {
            let sid_default = snap_id.unwrap_or("");
            let key_set = crate::shigure_bridge::raw_slots_to_keys(snap_id, slots);
            missing_slots = slot_keys_to_missing_slots(ctx.ir, sid_default, &key_set);
        }
        if code == UndeterminedCode::ResourceLimitExceeded
            && let Some(info) = &limit_info
        {
            findings.push(make_resource_limit_finding(
                "f_compose_undet",
                detail.clone(),
                detail.clone(),
                info,
            ));
        } else {
            findings.push(Finding {
                id: "f_compose_undet".to_owned(),
                kind: FindingKind::UndeterminedReason,
                severity: Severity::Blocking,
                code: FindingCode::Undetermined(code),
                title: detail.clone(),
                detail: silence_reason_to_finding_detail(reason, &missing_slots),
                locations: Vec::new(),
            });
        }
        next_actions.extend(acts);
        if next_actions.is_empty() {
            next_actions = actions_for_undetermined(code, limit_info.as_ref(), &detail);
        }
        caveat = detail;
    } else if verdict == Verdict::Refuted {
        if let Some(ew) = &sh_out.empty_witness {
            extra_certs.insert("empty_witness".to_owned(), ew.to_json());
            findings.push(Finding {
                id: "f_compose_refuted".to_owned(),
                kind: FindingKind::Obstruction,
                severity: Severity::Blocking,
                code: FindingCode::Domain(archsig_ir::DomainFindingCode::ComposeRefuted),
                title: format!("compose refuted (verified={})", ew.verified),
                detail: ew.to_json(),
                locations: Vec::new(),
            });
        }
        caveat = "refutation witnessed by exact obstruction/counterexample".to_owned();
    }

    let sh_wire = sh_out.to_json();
    extra_certs.insert("shigure_outcome".to_owned(), sh_wire);

    finalize_compute_outcome(
        ctx,
        cache_key,
        ComputeOutcomeArgs {
            command: "compose",
            canonical_args: canon,
            verdict,
            interrupt_kind: None,
            summary,
            findings,
            candidates,
            missing_slots,
            next_actions,
            scope_kind,
            backends_used: backends,
            applicability_satisfied: verdict != Verdict::Undetermined,
            bounded,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: verdict == Verdict::Established && reevaluation_verified,
            caveat,
            applicability_checks: checks,
            certificates: extra_certs,
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(reevaluation_verified))]),
            inputs_doc,
        },
    )
}

pub(crate) struct ComposeUndetArgs<'a> {
    pub(crate) canon: &'a str,
    pub(crate) cache_key: Option<&'a CommandCacheKey>,
    pub(crate) backends: Vec<BackendKind>,
    pub(crate) scope_kind: ProofScopeKind,
    pub(crate) code: UndeterminedCode,
    pub(crate) detail: String,
    pub(crate) locations: Vec<SourceLocation>,
    pub(crate) next_actions: Vec<NextAction>,
    pub(crate) inputs_doc: WireJson,
}

pub(crate) fn finalize_compose_undet(
    ctx: &CompileCtx<'_>,
    args: ComposeUndetArgs<'_>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    finalize_compose_undet_with_limit(ctx, args, None)
}

pub(crate) struct ComposeUndetPayload {
    pub(crate) code: UndeterminedCode,
    pub(crate) limit_info: Option<ResourceLimitInfo>,
    pub(crate) missing_slots: BTreeSet<archsig_eval::SlotKey>,
    pub(crate) guarded_operations: Vec<String>,
    pub(crate) detail: String,
}

impl ComposeUndetPayload {
    pub(crate) fn simple(code: UndeterminedCode, detail: String) -> Box<Self> {
        Box::new(Self {
            code,
            limit_info: None,
            missing_slots: BTreeSet::new(),
            guarded_operations: Vec::new(),
            detail,
        })
    }

    pub(crate) fn from_eval(
        code: UndeterminedCode,
        limit_info: Option<ResourceLimitInfo>,
        missing_slots: BTreeSet<archsig_eval::SlotKey>,
        guarded_operations: Vec<String>,
        detail: String,
    ) -> Box<Self> {
        Box::new(Self {
            code,
            limit_info,
            missing_slots,
            guarded_operations,
            detail,
        })
    }
}

pub(crate) fn finalize_compose_undet_with_limit(
    ctx: &CompileCtx<'_>,
    args: ComposeUndetArgs<'_>,
    limit_info: Option<ResourceLimitInfo>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    finalize_compose_undet_structured(ctx, args, limit_info, Vec::new(), Vec::new())
}

pub(crate) fn finalize_compose_undet_structured(
    ctx: &CompileCtx<'_>,
    args: ComposeUndetArgs<'_>,
    limit_info: Option<ResourceLimitInfo>,
    missing_slots: Vec<MissingSlot>,
    guarded_operations: Vec<String>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let mut acts = args.next_actions;
    if acts.is_empty() {
        acts = actions_for_undetermined(args.code, limit_info.as_ref(), &args.detail);
    }
    let mut finding = if args.code == UndeterminedCode::ResourceLimitExceeded
        && let Some(info) = limit_info.as_ref()
    {
        make_resource_limit_finding(
            "f_compose_undet",
            args.detail.clone(),
            args.detail.clone(),
            info,
        )
    } else if args.code == UndeterminedCode::GuardedOperationRequiresModelCheck {
        make_guarded_undetermined_finding(
            "f_compose_undet",
            args.detail.clone(),
            args.detail.clone(),
            guarded_operations,
            None,
        )
    } else {
        make_undetermined_finding(
            "f_compose_undet",
            args.code,
            args.detail.clone(),
            args.detail.clone(),
            &missing_slots,
        )
    };
    finding.locations = args.locations;
    finalize_compute_outcome(
        ctx,
        args.cache_key,
        ComputeOutcomeArgs {
            command: "compose",
            canonical_args: args.canon,
            verdict: Verdict::Undetermined,
            interrupt_kind: None,
            summary: args.detail.clone(),
            findings: vec![finding],
            candidates: Vec::new(),
            missing_slots,
            next_actions: acts,
            scope_kind: args.scope_kind,
            backends_used: args.backends,
            applicability_satisfied: false,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: false,
            caveat: args.detail,
            applicability_checks: Vec::new(),
            certificates: BTreeMap::new(),
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
            inputs_doc: args.inputs_doc,
        },
    )
}

pub(crate) fn extend_inv_params(
    invs: &[&IrInvariant],
    out: &mut Vec<(String, archsig_lang::check::schema::ResolvedType)>,
) {
    for inv in invs {
        for p in &inv.entity_params {
            if !out.iter().any(|(n, _)| n == &p.0) {
                out.push(p.clone());
            }
        }
        for p in &inv.scalar_params {
            if !out.iter().any(|(n, _)| n == &p.0) {
                out.push(p.clone());
            }
        }
    }
}

pub(crate) fn zero_lit_domain(domain: &CoeffDomain) -> ScalarLit {
    ScalarLit::zero_for(domain).unwrap_or_else(|_| ScalarLit::int(0))
}

pub(crate) fn one_lit_domain(domain: &CoeffDomain) -> ScalarLit {
    ScalarLit::one_for(domain).unwrap_or_else(|_| ScalarLit::int(1))
}

pub(crate) fn eval_err_to_compose_interrupted_or_ir(
    ctx: &CompileCtx<'_>,
    canon: &str,
    backends: Vec<BackendKind>,
    inputs_doc: WireJson,
    err: EvalError,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    crate::shigure_bridge::handle_eval_error(
        ctx,
        crate::shigure_bridge::EvalErrorHandleArgs {
            command: "compose",
            canonical_args: canon,
            cache_key: None,
            snap_id: None,
            backends_used: backends,
            inputs_doc,
        },
        err,
    )
}
