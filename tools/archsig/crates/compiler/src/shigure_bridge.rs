//! SHIGURE 共通ブリッジ：計算資源上限・協調中断 `Control`・SHIGURE 実行ラッパ・エラー/型変換。
//!
//! 結果封筒の確定・キャッシュは `crate::outcome_finalize`、IR 宣言解決は `crate::ir_resolve` へ分離し、
//! 本モジュールからは互換再エクスポートを提供する。

pub(crate) use crate::ir_resolve::{
    LoadedDiffImpact, load_and_validate_diff_handle, resolve_law_module_targets,
    validate_law_module_exists,
};
pub use crate::outcome_finalize::{
    ComputeOutcomeArgs, UndeterminedOutcomeArgs, compute_outcome_handle, finalize_compute_outcome,
    finalize_guarded_undetermined_outcome, finalize_interrupted, finalize_undetermined_outcome,
    handle_eval_err_or_undet, make_cache_key, try_load_cached_compute,
};
pub(crate) use crate::outcome_finalize::{
    EvalErrorHandleArgs, ShigureUndetArgs, finalize_shigure_undetermined, handle_eval_error,
};
use crate::poly_lower::provenance_to_source_ref;
pub use crate::shigure_silence::{
    actions_for_undetermined, make_guarded_undetermined_finding, make_resource_limit_finding,
    make_undetermined_finding, map_silence_reason, silence_reason_guarded_operations,
    silence_reason_limit_info, silence_reason_unobserved_slots,
};
pub(crate) use crate::shigure_silence::{
    collect_ir_guarded_operations, collect_ir_guarded_operations_in_module, missing_slot_labels,
    silence_reason_to_finding_detail,
};
use archsig_common::control::Control;
pub(crate) use archsig_eval::{
    EvalError, FieldObserveCosts, SlotKey, collect_field_observe_costs, slot_key_to_ir_type,
};
use archsig_ir::{
    ApplicabilityCheck, IrError, MissingSlot, ResourceLimitInfo, SourceFreshness, UndeterminedCode,
    UnifiedIr, Verdict, provenance_to_location,
};
use archsig_shigure::control::run_with_context;
use archsig_shigure::ir::provenance::{MathClause, Provenance};
use archsig_shigure::ir::result::{
    ApplicabilityCheck as ShApplicabilityCheck, Verdict as ShVerdict,
};
use num_bigint::BigInt;
use std::collections::BTreeSet;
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
