//! Stage B-3 パス 3 `compose` 全 6 モードディスパッチャおよび共通ヘルパ（`computations.md §2.3`）。

use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, build_limit_actions_from_code, eval_err_to_ir,
    finalize_compute_outcome, finalize_interrupted, make_cache_key, map_shigure_verdict,
    map_silence_reason, shigure_checks_to_ir, shigure_json_to_wire, slot_keys_to_missing_slots,
};
use archsig_common::control::Signal;
use archsig_eval::EvalError;
use archsig_ir::model::{IrCorrespondence, IrExpose, IrMigration};
use archsig_ir::store::{CommandCacheKey, load_cached_response, load_evidence};
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, Finding, FindingKind, IrChange, IrError, IrInvariant,
    IrResult, NextAction, ProofScopeKind, ResponseEnvelope, Severity, SourceLocation,
    UndeterminedCode, UnifiedIr, Verdict, WireJson,
};
use archsig_lang::ast::law::InvariantRole;
use archsig_shigure::algebra::ExprBindings;
use archsig_shigure::algebra::poly::{Poly, VarOrder};
use archsig_shigure::ir::result::SilenceReason;
use archsig_shigure::ir::result::{SolverOutcome, Verdict as ShVerdict};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use num_bigint::{BigInt, BigUint};
use num_traits::Zero;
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

/// `archsig compose` 実行要求。
#[derive(Clone, Debug)]
pub struct ComposeRequest {
    pub mode: ComposeMode,
    pub correspondences: Vec<String>,
    pub snapshots: Vec<String>,
    pub joins: Vec<String>,
    pub handles: Vec<String>,
    pub exposes: Vec<String>,
    pub change: Option<String>,
    pub before_law: Option<String>,
    pub after_law: Option<String>,
    pub migration: Option<String>,
    pub max_steps: Option<u64>,
    pub from_phase: Option<String>,
    pub to_phase: Option<String>,
    pub require_full_domain: bool,
    pub coarse: Option<String>,
    pub fine: Option<String>,
    pub coeff_target: Option<String>,
}

impl Default for ComposeRequest {
    fn default() -> Self {
        Self {
            mode: ComposeMode::Assemble,
            correspondences: Vec::new(),
            snapshots: Vec::new(),
            joins: Vec::new(),
            handles: Vec::new(),
            exposes: Vec::new(),
            change: None,
            before_law: None,
            after_law: None,
            migration: None,
            max_steps: None,
            from_phase: None,
            to_phase: None,
            require_full_domain: false,
            coarse: None,
            fine: None,
            coeff_target: None,
        }
    }
}

impl ComposeRequest {
    pub fn canonical_args(&self) -> String {
        let opt_str = |v: &Option<String>| -> WireJson {
            v.as_ref()
                .map_or(WireJson::Null, |s| WireJson::Str(s.clone()))
        };
        let str_arr = |xs: &[String]| -> WireJson {
            WireJson::Arr(xs.iter().cloned().map(WireJson::Str).collect())
        };
        WireJson::obj([
            ("mode", WireJson::Str(self.mode.as_str().to_owned())),
            ("correspondences", str_arr(&self.correspondences)),
            ("snapshots", str_arr(&self.snapshots)),
            ("joins", str_arr(&self.joins)),
            ("handles", str_arr(&self.handles)),
            ("exposes", str_arr(&self.exposes)),
            ("change", opt_str(&self.change)),
            ("before_law", opt_str(&self.before_law)),
            ("after_law", opt_str(&self.after_law)),
            ("migration", opt_str(&self.migration)),
            (
                "max_steps",
                self.max_steps.map_or(WireJson::Null, WireJson::Nat),
            ),
            ("from_phase", opt_str(&self.from_phase)),
            ("to_phase", opt_str(&self.to_phase)),
            (
                "require_full_domain",
                WireJson::Bool(self.require_full_domain),
            ),
            ("coarse", opt_str(&self.coarse)),
            ("fine", opt_str(&self.fine)),
            ("coeff_target", opt_str(&self.coeff_target)),
        ])
        .to_canonical_json_line()
    }
}

/// 統一 IR から `compose` 全 6 モードを実行し、封筒＋監査証跡を返す。
pub fn compile_and_run_compose(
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
            WireJson::obj([("mode", WireJson::Str(req.mode.as_str().to_owned()))]),
        );
    }

    let canon = req.canonical_args();
    let cache_key = make_cache_key(ctx, "compose", &canon);
    if !ctx.no_cache
        && let Some(sd) = ctx.state_dir
        && let Some(cached) = load_cached_response(sd, &cache_key)?
        && let Some(hid) = &cached.handle
        && let Ok(ev) = load_evidence(sd, hid)
    {
        return Ok((cached, ev));
    }

    match req.mode {
        ComposeMode::Assemble => {
            crate::compose_assemble::run_assemble(ctx, &canon, Some(&cache_key), req)
        }
        ComposeMode::Merge => crate::compose_merge::run_merge(ctx, &canon, Some(&cache_key), req),
        ComposeMode::Visibility => {
            crate::compose_visibility::run_visibility(ctx, &canon, Some(&cache_key), req)
        }
        ComposeMode::InternalReplace => crate::compose_internal_replace::run_internal_replace(
            ctx,
            &canon,
            Some(&cache_key),
            req,
        ),
        ComposeMode::Migrate => {
            crate::compose_migrate::run_migrate(ctx, &canon, Some(&cache_key), req)
        }
        ComposeMode::CompareReading => {
            crate::compose_compare_reading::run_compare_reading(ctx, &canon, Some(&cache_key), req)
        }
    }
}

pub(crate) fn resolve_change_ir<'a>(ir: &'a UnifiedIr, target: &str) -> IrResult<&'a IrChange> {
    archsig_eval::repair::resolve_change_decl(ir, target).map_err(eval_err_to_ir)
}

pub(crate) fn rat_or_int_to_rat(
    r: &archsig_lang::ast::types::RatOrIntLit,
) -> Option<archsig_shigure::algebra::scalar::Rat> {
    match r {
        archsig_lang::ast::types::RatOrIntLit::Int(n) => {
            Some(archsig_shigure::algebra::scalar::Rat::from_int(n.clone()))
        }
        archsig_lang::ast::types::RatOrIntLit::Rat { num, den } => {
            archsig_shigure::algebra::scalar::Rat::new(num.clone(), den.clone())
        }
    }
}

pub(crate) fn resolve_expose<'a>(ir: &'a UnifiedIr, target: &str) -> IrResult<&'a IrExpose> {
    if let Some(ex) = ir.visibility_cover.exposes.get(target) {
        return Ok(ex);
    }
    let matches: Vec<&IrExpose> = ir
        .visibility_cover
        .exposes
        .values()
        .filter(|e| e.name == target)
        .collect();
    match matches.len() {
        1 => Ok(matches[0]),
        0 => Err(IrError::usage(
            "unknown_expose",
            format!("unknown expose `{target}`"),
        )),
        _ => Err(IrError::usage(
            "ambiguous_expose",
            format!("ambiguous expose `{target}`; use `Module.name`"),
        )),
    }
}

pub(crate) fn resolve_migration<'a>(ir: &'a UnifiedIr, target: &str) -> IrResult<&'a IrMigration> {
    if let Some(mig) = ir.correspondence_model.migrations.get(target) {
        return Ok(mig);
    }
    let matches: Vec<&IrMigration> = ir
        .correspondence_model
        .migrations
        .values()
        .filter(|m| m.name == target)
        .collect();
    match matches.len() {
        1 => Ok(matches[0]),
        0 => Err(IrError::usage(
            "unknown_migration",
            format!("unknown migration `{target}`"),
        )),
        _ => Err(IrError::usage(
            "ambiguous_migration",
            format!("ambiguous migration `{target}`; use `Module.name`"),
        )),
    }
}

pub(crate) fn resolve_correspondence_ir<'a>(
    ir: &'a UnifiedIr,
    target: &str,
) -> IrResult<&'a IrCorrespondence> {
    archsig_eval::assemble::resolve_correspondence(ir, target).map_err(eval_err_to_ir)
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
        let (code, detail, acts) = map_silence_reason(reason);
        if summary.is_empty() {
            summary = detail.clone();
        }
        findings.push(Finding {
            id: "f_compose_undet".to_owned(),
            kind: FindingKind::UndeterminedReason,
            severity: Severity::Blocking,
            code: code.as_str().to_owned(),
            title: detail.clone(),
            detail: shigure_json_to_wire(&reason.to_json()),
            locations: Vec::new(),
        });
        if let SilenceReason::UnobservedDependency { slots } = reason {
            let mut key_set = BTreeSet::new();
            let sid_default = snap_id.unwrap_or("");
            for raw in slots {
                let mut parts = raw.split('.');
                match (parts.next(), parts.next(), parts.next()) {
                    (Some(s), Some(sub), Some(fld)) => {
                        key_set.insert((s.to_owned(), sub.to_owned(), fld.to_owned()));
                    }
                    (Some(sub), Some(fld), None) => {
                        key_set.insert((sid_default.to_owned(), sub.to_owned(), fld.to_owned()));
                    }
                    _ => {}
                }
            }
            missing_slots = slot_keys_to_missing_slots(ctx.ir, sid_default, &key_set);
        }
        next_actions.extend(acts);
        if next_actions.is_empty() && code == UndeterminedCode::ResourceLimitExceeded {
            next_actions = build_limit_actions_from_code(ctx.ir, code, &detail);
        }
        caveat = detail;
    } else if verdict == Verdict::Refuted {
        if let Some(ew) = &sh_out.empty_witness {
            extra_certs.insert(
                "empty_witness".to_owned(),
                shigure_json_to_wire(&ew.to_json()),
            );
            findings.push(Finding {
                id: "f_compose_refuted".to_owned(),
                kind: FindingKind::Obstruction,
                severity: Severity::Blocking,
                code: "compose_refuted".to_owned(),
                title: format!("compose refuted (verified={})", ew.verified),
                detail: shigure_json_to_wire(&ew.to_json()),
                locations: Vec::new(),
            });
        }
        caveat = "refutation witnessed by exact obstruction/counterexample".to_owned();
    }

    let sh_wire = shigure_json_to_wire(&sh_out.to_json());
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
    let mut acts = args.next_actions;
    if acts.is_empty() && args.code == UndeterminedCode::ResourceLimitExceeded {
        acts = build_limit_actions_from_code(ctx.ir, args.code, &args.detail);
    }
    finalize_compute_outcome(
        ctx,
        args.cache_key,
        ComputeOutcomeArgs {
            command: "compose",
            canonical_args: args.canon,
            verdict: Verdict::Undetermined,
            interrupt_kind: None,
            summary: args.detail.clone(),
            findings: vec![Finding {
                id: "f_compose_undet".to_owned(),
                kind: FindingKind::UndeterminedReason,
                severity: Severity::Blocking,
                code: args.code.as_str().to_owned(),
                title: args.detail.clone(),
                detail: WireJson::obj([("code", WireJson::Str(args.code.as_str().to_owned()))]),
                locations: args.locations,
            }],
            candidates: Vec::new(),
            missing_slots: Vec::new(),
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

pub(crate) fn polyexpr_to_affine_row(
    pe: &PolyExpr,
    bindings: &ExprBindings,
    var_order: &VarOrder,
    domain: &CoeffDomain,
) -> Option<(Vec<ScalarLit>, ScalarLit)> {
    let n = var_order.len();
    match domain {
        CoeffDomain::Q => {
            let poly = Poly::from_expr_q(pe, bindings).ok()?;
            if !poly.is_affine() {
                return None;
            }
            let (row, c) = crate::solve_algebraic_finalize::affine_row_from_poly_q(&poly, n);
            let row_lits = row
                .into_iter()
                .map(|r| ScalarLit::rat(r.num().clone(), r.den().clone()))
                .collect::<Option<Vec<_>>>()?;
            let c_lit = ScalarLit::rat((-c.clone()).num().clone(), (-c).den().clone())?;
            Some((row_lits, c_lit))
        }
        CoeffDomain::Z => {
            let poly = Poly::from_expr_z(pe, bindings).ok()?;
            if !poly.is_affine() {
                return None;
            }
            let mut row = vec![zero_lit_domain(domain); n];
            let mut constant = BigInt::from(0);
            for (mono, coeff) in poly.terms() {
                if mono.is_one() {
                    constant = coeff.clone();
                } else if let Some((idx, _)) =
                    mono.exps().iter().enumerate().find(|(_, e)| **e == 1)
                {
                    row[idx] = ScalarLit::Z(coeff.clone());
                }
            }
            Some((row, ScalarLit::Z(-constant)))
        }
        CoeffDomain::Fp(m) => {
            let poly = Poly::from_expr_fp(pe, bindings, m).ok()?;
            if !poly.is_affine() {
                return None;
            }
            let mut row = vec![zero_lit_domain(domain); n];
            let mut c_lit = zero_lit_domain(domain);
            for (mono, coeff) in poly.terms() {
                if mono.is_one() {
                    let v = coeff.value();
                    let neg_v = if v.is_zero() { BigUint::zero() } else { m - v };
                    c_lit = ScalarLit::fp(BigInt::from(neg_v), m.clone())?;
                } else if let Some((idx, _)) =
                    mono.exps().iter().enumerate().find(|(_, e)| **e == 1)
                {
                    row[idx] = ScalarLit::fp(BigInt::from(coeff.value().clone()), m.clone())?;
                }
            }
            Some((row, c_lit))
        }
    }
}

pub(crate) fn zero_lit_domain(domain: &CoeffDomain) -> ScalarLit {
    match domain {
        CoeffDomain::Z => ScalarLit::Z(BigInt::from(0)),
        CoeffDomain::Q => ScalarLit::Q {
            num: BigInt::from(0),
            den: BigInt::from(1),
        },
        CoeffDomain::Fp(m) => ScalarLit::Fp {
            value: BigUint::from(0u8),
            modulus: m.clone(),
        },
    }
}

pub(crate) fn one_lit_domain(domain: &CoeffDomain) -> ScalarLit {
    match domain {
        CoeffDomain::Z => ScalarLit::Z(BigInt::from(1)),
        CoeffDomain::Q => ScalarLit::Q {
            num: BigInt::from(1),
            den: BigInt::from(1),
        },
        CoeffDomain::Fp(m) => ScalarLit::Fp {
            value: BigUint::from(1u8),
            modulus: m.clone(),
        },
    }
}

pub(crate) fn eval_err_to_compose_interrupted_or_ir(
    ctx: &CompileCtx<'_>,
    canon: &str,
    backends: Vec<BackendKind>,
    inputs_doc: WireJson,
    err: EvalError,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    match err {
        EvalError::Interrupted { signal, detail } => {
            finalize_interrupted(ctx, "compose", canon, signal, detail, backends, inputs_doc)
        }
        other => Err(eval_err_to_ir(other)),
    }
}
