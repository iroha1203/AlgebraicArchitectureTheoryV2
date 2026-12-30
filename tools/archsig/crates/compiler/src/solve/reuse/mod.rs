//! Group D (D1): `solve --from <handle>` による幾何学的構造の再利用。
//!
//! 1. Ariadne 不能証明書（定理 4.7 / AAT 定理 11.8）からの許可範囲可否再判定 (`ariadne.rs`)
//! 2. 将来要求の可動方向の像（命題 4.9）からの `--req-dir` 再判定 (`future_req.rs`)
//!
//! いずれも適用前提（同一スナップショット・値一致・同一 Law/View/Binding 構造・線形性・係数域一致）を
//! 厳密検査し、条件外や独立検算失敗の場合は暗黙流用せず、明示理由付きの別ハンドルで通常求解へ
//! フォールバックするか fail-closed で `Undetermined` (`applicability_condition_not_met`) を返す。

mod ariadne;
mod future_req;

pub(crate) use ariadne::{AriadneReuseBuildArgs, build_ariadne_reusable_structure};
pub(crate) use future_req::{FutureReqReuseBuildArgs, build_future_req_reusable_structure};

use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, finalize_compute_outcome, make_undetermined_finding,
};
use crate::solve::{SolveMode, SolveRequest, compile_and_run_solve_no_reuse};
use archsig_common::canonical::sha256_digest;
use archsig_ir::store::{load_evidence, load_handle};
use archsig_ir::{
    ApplicabilityCheck, BackendKind, EvidenceDoc, FieldState, HandleRef, IrError, IrInvariant,
    IrResult, NextAction, ProofScopeKind, ResponseEnvelope, StoredHandle, UndeterminedCode,
    UnifiedIr, Verdict, WireJson, WireJsonExt, WireJsonObject, encode_ir_value, format_typed_expr,
};
use archsig_shigure::algebra::scalar::{FpElem, Rat};
use archsig_shigure::ir::term::CoeffDomain;
use num_bigint::{BigInt, BigUint};
use std::collections::{BTreeMap, BTreeSet};
use std::str::FromStr;

/// 再利用前提不一致のコードと詳細メッセージ。
pub(super) struct ReuseMismatch {
    pub(super) code: &'static str,
    pub(super) detail: String,
}

/// 再利用計算内の `AlgebraError` を `EvalError`（中断・資源上限・不正）へ写像する。
pub(super) fn algebra_err_to_reuse_eval_err(
    e: archsig_shigure::algebra::poly::AlgebraError,
) -> archsig_eval::EvalError {
    use archsig_shigure::algebra::poly::AlgebraError;
    match e {
        AlgebraError::Cancelled { signal, detail } => {
            archsig_eval::EvalError::interrupted(signal, detail)
        }
        AlgebraError::ResourceLimitExceeded {
            limit_name,
            limit,
            observed,
            detail,
        } => archsig_eval::EvalError::resource_limit(
            archsig_ir::ResourceLimitInfo::new(limit_name, limit, observed),
            detail,
        ),
        other => archsig_eval::EvalError::invalid(format!("reuse linear algebra error: {other}")),
    }
}

impl ReuseMismatch {
    pub(super) fn new(code: &'static str, detail: impl Into<String>) -> Self {
        Self {
            code,
            detail: detail.into(),
        }
    }
}

/// Ariadne / Future-Req 再利用証明書に共通するヘッダ項目。
pub(super) struct ReuseCertHeader<'a> {
    pub(super) change: &'a str,
    pub(super) snapshot: &'a str,
    pub(super) domain_str: &'a str,
    pub(super) domain: CoeffDomain,
    pub(super) linear: bool,
    pub(super) snapshot_digest: &'a str,
    pub(super) law_structure_digest: &'a str,
    pub(super) law_module: Option<&'a str>,
    pub(super) req_bindings: &'a WireJson,
}

impl<'a> ReuseCertHeader<'a> {
    pub(super) fn parse(obj: &'a WireJsonObject) -> IrResult<Self> {
        let change = req_str(obj, "change")?;
        let snapshot = req_str(obj, "snapshot")?;
        let domain_str = req_str(obj, "domain")?;
        let domain = parse_coeff_domain_tag(domain_str).ok_or_else(|| {
            IrError::invalid(
                "corrupt_reuse_cert",
                format!("invalid domain `{domain_str}`"),
            )
        })?;
        let linear = obj
            .get("linear")
            .and_then(|v| v.as_bool("linear").ok())
            .unwrap_or(false);
        let snapshot_digest = req_str(obj, "snapshot_digest")?;
        let law_structure_digest = req_str(obj, "law_structure_digest")?;
        let law_module = obj
            .get("law_module")
            .and_then(|v| match v {
                WireJson::Null => Some(None),
                WireJson::Str(s) => Some(Some(s.as_str())),
                _ => None,
            })
            .ok_or_else(|| IrError::invalid("corrupt_reuse_cert", "invalid `law_module`"))?;
        let req_bindings = obj
            .get("req_bindings")
            .ok_or_else(|| IrError::invalid("corrupt_reuse_cert", "missing `req_bindings`"))?;
        Ok(Self {
            change,
            snapshot,
            domain_str,
            domain,
            linear,
            snapshot_digest,
            law_structure_digest,
            law_module,
            req_bindings,
        })
    }
}

pub(super) fn req_str<'a>(obj: &'a WireJsonObject, key: &str) -> IrResult<&'a str> {
    obj.get(key)
        .and_then(|v| v.as_str(key).ok())
        .ok_or_else(|| IrError::invalid("corrupt_reuse_cert", format!("missing `{key}`")))
}

pub(super) fn req_arr<'a>(obj: &'a WireJsonObject, key: &str) -> IrResult<&'a [WireJson]> {
    obj.get(key)
        .and_then(|v| v.as_arr(key).ok())
        .ok_or_else(|| IrError::invalid("corrupt_reuse_cert", format!("missing `{key}`")))
}

pub(super) fn req_obj<'a>(obj: &'a WireJsonObject, key: &str) -> IrResult<&'a WireJsonObject> {
    obj.get(key)
        .and_then(|v| v.as_obj(key).ok())
        .ok_or_else(|| IrError::invalid("corrupt_reuse_cert", format!("missing `{key}`")))
}

pub(super) fn req_str_vec(
    obj: &WireJsonObject,
    key: &str,
    elem_label: &str,
) -> IrResult<Vec<String>> {
    req_arr(obj, key)?
        .iter()
        .map(|el| el.as_str(elem_label).map(ToOwned::to_owned))
        .collect()
}

pub(super) fn verify_reuse_snapshot(
    ctx: &CompileCtx<'_>,
    req: &SolveRequest,
    handle: &str,
    header: &ReuseCertHeader<'_>,
) -> IrResult<Result<String, ReuseMismatch>> {
    let target_snap = if let Some(s) = &req.snapshot {
        s.clone()
    } else if ctx.ir.object_model.snapshots.contains_key(header.snapshot) {
        header.snapshot.to_owned()
    } else {
        return Ok(Err(ReuseMismatch::new(
            "snapshot_mismatch",
            format!(
                "saved snapshot `{}` does not exist in current workspace",
                header.snapshot
            ),
        )));
    };
    if target_snap != header.snapshot {
        return Ok(Err(ReuseMismatch::new(
            "snapshot_mismatch",
            format!(
                "requested snapshot `{target_snap}` differs from handle snapshot `{}`",
                header.snapshot
            ),
        )));
    }
    let cur_snap_digest = compute_snapshot_digest(ctx.ir, &target_snap)?;
    if cur_snap_digest != header.snapshot_digest {
        return Ok(Err(ReuseMismatch::new(
            "snapshot_values_mismatch",
            format!("snapshot `{target_snap}` field values changed since handle `{handle}`"),
        )));
    }
    Ok(Ok(target_snap))
}

pub(super) fn verify_reuse_law_module(
    req: &SolveRequest,
    header: &ReuseCertHeader<'_>,
) -> Result<(), ReuseMismatch> {
    if let Some(lm) = &req.law_module
        && header.law_module != Some(lm.as_str())
    {
        return Err(ReuseMismatch::new(
            "law_module_mismatch",
            format!(
                "`--law-module {lm}` does not match handle law_module `{}`",
                header.law_module.unwrap_or("<all>")
            ),
        ));
    }
    Ok(())
}

pub(super) fn verify_reuse_bindings(
    req: &SolveRequest,
    handle: &str,
    header: &ReuseCertHeader<'_>,
) -> Result<(), ReuseMismatch> {
    if &encode_req_bindings_wire(&req.bindings) != header.req_bindings {
        return Err(ReuseMismatch::new(
            "bindings_mismatch",
            format!("`--bind` bindings differ from source handle `{handle}`"),
        ));
    }
    Ok(())
}

pub(super) fn encode_inv_for_digest(inv: &IrInvariant) -> WireJson {
    let eparams: Vec<WireJson> = inv
        .entity_params
        .iter()
        .map(|(n, ty)| WireJson::Str(format!("{n}:{ty:?}")))
        .collect();
    WireJson::obj([
        ("qname", WireJson::Str(inv.qname.clone())),
        ("role", WireJson::Str(format!("{:?}", inv.role))),
        ("entity_params", WireJson::Arr(eparams)),
        ("body", WireJson::Str(format_typed_expr(&inv.body))),
        (
            "when",
            inv.when_expr
                .as_ref()
                .map_or(WireJson::Null, |w| WireJson::Str(format_typed_expr(w))),
        ),
    ])
}

pub(crate) fn format_coeff_domain_tag(domain: &CoeffDomain) -> String {
    match domain {
        CoeffDomain::Q => "Q".to_owned(),
        CoeffDomain::Z => "Z".to_owned(),
        CoeffDomain::Fp(p) => format!("Fp:{p}"),
    }
}

pub(super) fn parse_coeff_domain_tag(raw: &str) -> Option<CoeffDomain> {
    if raw == "Q" {
        return Some(CoeffDomain::Q);
    }
    if raw == "Z" {
        return Some(CoeffDomain::Z);
    }
    if let Some(mod_str) = raw.strip_prefix("Fp:") {
        let p = BigUint::from_str(mod_str).ok()?;
        return Some(CoeffDomain::Fp(p));
    }
    None
}

/// 対象スナップショットの全主体・型・所有関係・既知フィールド値の正規ダイジェスト。
pub(crate) fn compute_snapshot_digest(ir: &UnifiedIr, snap_id: &str) -> IrResult<String> {
    let snap = ir.object_model.snapshots.get(snap_id).ok_or_else(|| {
        IrError::usage("unknown_snapshot", format!("unknown snapshot `{snap_id}`"))
    })?;
    let mut subj_entries = Vec::with_capacity(snap.subjects.len());
    for (sid, subj) in &snap.subjects {
        let mut field_entries = Vec::with_capacity(subj.fields.len());
        for (fname, fstate) in &subj.fields {
            let val_w = match fstate {
                FieldState::Known { value, .. } => {
                    WireJson::obj([("known", encode_ir_value(value))])
                }
                FieldState::Missing { .. } => WireJson::Str("missing".to_owned()),
            };
            field_entries.push((fname.clone(), val_w));
        }
        subj_entries.push(WireJson::obj([
            ("id", WireJson::Str(sid.clone())),
            ("type", WireJson::Str(subj.type_qname.clone())),
            (
                "owner",
                subj.owned_by
                    .as_ref()
                    .map_or(WireJson::Null, |o| WireJson::Str(o.clone())),
            ),
            ("fields", WireJson::obj(field_entries)),
        ]));
    }
    let wire = WireJson::obj([
        ("snapshot", WireJson::Str(snap_id.to_owned())),
        ("subjects", WireJson::Arr(subj_entries)),
    ]);
    Ok(sha256_digest(wire.to_canonical_json_line().as_bytes()))
}

/// ワークスペース内の全 `view` 定義（引数型・本体）を正規配列化する。
pub(super) fn encode_views_wire(ir: &UnifiedIr) -> WireJson {
    let mut entries: Vec<WireJson> = ir
        .visibility_cover
        .views
        .values()
        .map(|v| {
            let params: Vec<WireJson> = v
                .params
                .iter()
                .map(|(n, ty)| WireJson::Str(format!("{n}:{ty:?}")))
                .collect();
            WireJson::obj([
                ("qname", WireJson::Str(v.qname.clone())),
                ("params", WireJson::Arr(params)),
                ("ret_ty", WireJson::Str(format!("{:?}", v.ret_ty))),
                ("body", WireJson::Str(format_typed_expr(&v.body))),
            ])
        })
        .collect();
    entries.sort_by_key(WireJson::to_canonical_json_line);
    WireJson::Arr(entries)
}

/// CLI `--bind` マップの正規 WireJson 表現。
pub(super) fn encode_req_bindings_wire(bindings: &BTreeMap<String, (String, String)>) -> WireJson {
    WireJson::obj(
        bindings
            .iter()
            .map(|(k, (s, subj))| {
                let val = if s.is_empty() {
                    subj.clone()
                } else {
                    format!("@{s}/{subj}")
                };
                (k.clone(), WireJson::Str(val))
            })
            .collect::<Vec<_>>(),
    )
}

pub(super) fn parse_rat_scalar(raw: &str) -> IrResult<Rat> {
    let s = raw.trim();
    if let Some((a, b)) = s.split_once('/') {
        let num = BigInt::from_str(a.trim()).map_err(|_| {
            IrError::usage("invalid_req_dir_value", format!("invalid Q scalar `{raw}`"))
        })?;
        let den = BigInt::from_str(b.trim()).map_err(|_| {
            IrError::usage("invalid_req_dir_value", format!("invalid Q scalar `{raw}`"))
        })?;
        Rat::new(num, den).ok_or_else(|| {
            IrError::usage(
                "invalid_req_dir_value",
                format!("zero denominator in `{raw}`"),
            )
        })
    } else {
        let n = BigInt::from_str(s).map_err(|_| {
            IrError::usage("invalid_req_dir_value", format!("invalid Q scalar `{raw}`"))
        })?;
        Ok(Rat::from_int(n))
    }
}

pub(super) fn parse_fp_scalar(raw: &str, zero: &FpElem) -> IrResult<FpElem> {
    let n = BigInt::from_str(raw.trim()).map_err(|_| {
        IrError::usage(
            "invalid_req_dir_value",
            format!("invalid Fp scalar `{raw}`"),
        )
    })?;
    Ok(zero.with_same_modulus(n))
}

pub(super) fn resolve_change_in_mod<'a>(
    ir: &'a UnifiedIr,
    name: &str,
    law_module: Option<&str>,
) -> IrResult<&'a archsig_ir::IrChange> {
    let cand = if let Some(lm) = law_module
        && !name.contains('.')
        && ir
            .change_model
            .changes
            .contains_key(&format!("{lm}.{name}"))
    {
        format!("{lm}.{name}")
    } else {
        name.to_owned()
    };
    crate::solve::finite_repair::resolve_change_decl(ir, &cand)
        .map_err(crate::shigure_bridge::eval_err_to_ir)
}

pub(super) fn resolve_invariant_in_mod<'a>(
    ir: &'a UnifiedIr,
    name: &str,
    law_module: Option<&str>,
) -> IrResult<&'a archsig_ir::IrInvariant> {
    let cand = if let Some(lm) = law_module
        && !name.contains('.')
        && ir
            .constraint_system
            .invariants
            .contains_key(&format!("{lm}.{name}"))
    {
        format!("{lm}.{name}")
    } else {
        name.to_owned()
    };
    archsig_eval::resolve_invariant(ir, &cand).map_err(crate::shigure_bridge::eval_err_to_ir)
}

/// `solve --from <handle>[#<idx>]` エントリポイント。
pub(crate) fn run_solve_from_handle(
    ctx: &CompileCtx<'_>,
    req: &SolveRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let raw_handle = req
        .from_handle
        .as_deref()
        .ok_or_else(|| IrError::usage("missing_from_handle", "`--from` requires a handle"))?;
    let href = HandleRef::parse(raw_handle)?;
    let handle = href.handle.as_str();

    let state_dir = ctx.state_dir.ok_or_else(|| {
        IrError::usage(
            "missing_state_dir",
            "`solve --from <handle>` requires workspace state directory to load evidence",
        )
    })?;

    let stored = load_handle(state_dir, handle)?;
    if stored.envelope.command != "solve" {
        return Err(IrError::usage(
            "invalid_from_handle",
            format!(
                "`solve --from {raw_handle}` requires a `solve` handle, found `{}`",
                stored.envelope.command
            ),
        ));
    }

    let source_ev = load_evidence(state_dir, handle)?;

    // 1. Ariadne 不能証明書 (`certificates["ariadne"]["reusable_scope_structure"]`)
    if let Some(ariadne_w) = source_ev.certificates.get("ariadne")
        && let Ok(a_obj) = ariadne_w.as_obj("ariadne")
        && let Some(reuse_w) = a_obj.get("reusable_scope_structure")
    {
        return ariadne::reuse_ariadne_impossibility_cert(ctx, req, handle, a_obj, reuse_w);
    }

    // 2. Future-Req 可動方向の像 (`certificates["reusable_future_req"]` + `certificates["future_req"]`)
    if let (Some(reuse_w), Some(freq_w)) = (
        source_ev.certificates.get("reusable_future_req"),
        source_ev.certificates.get("future_req"),
    ) {
        return future_req::reuse_future_req_movable_image(ctx, req, handle, reuse_w, freq_w);
    }

    // 3. `solve --optimize` の Pareto 最適スコープ (`certificates["pareto_scopes"]`) からの具体パッチ合成
    if let Some(ps_w) = source_ev.certificates.get("pareto_scopes")
        && let Ok(ps_obj) = ps_w.as_obj("pareto_scopes")
    {
        return reuse_pareto_scope_handle(ctx, req, raw_handle, &href, &stored, ps_obj);
    }

    // 再利用可能構造を含まない `solve` ハンドル: 暗黙流用せずフォールバックまたは fail-closed
    handle_precondition_mismatch(
        ctx,
        req,
        handle,
        "handle_not_reusable",
        format!(
            "handle `{handle}` does not contain a reusable Ariadne impossibility certificate, future-req movable-direction image, or Pareto scope certificate"
        ),
    )
}

fn reuse_pareto_scope_handle(
    ctx: &CompileCtx<'_>,
    req: &SolveRequest,
    raw_handle: &str,
    href: &HandleRef,
    stored: &StoredHandle,
    ps_obj: &WireJsonObject,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let handle = href.handle.as_str();
    let idx = href.candidate_index.unwrap_or(0);
    let cand = stored
        .envelope
        .candidates
        .iter()
        .find(|c| c.index == idx)
        .ok_or_else(|| {
            IrError::invalid(
                "out_of_range_candidate",
                format!(
                    "candidate index #{idx} out of range for handle `{handle}` (count {})",
                    stored.envelope.candidates.len()
                ),
            )
        })?;
    let scope_id = match &cand.payload {
        WireJson::Obj(m) => m
            .get("scope_id")
            .and_then(|v| v.as_str("scope_id").ok())
            .map(str::to_owned),
        _ => None,
    };
    let src_snap = ps_obj
        .get("snapshot")
        .and_then(|v| v.as_str("snapshot").ok())
        .map(str::to_owned);
    let src_change = ps_obj
        .get("change")
        .and_then(|v| v.as_str("change").ok())
        .map(str::to_owned);
    let eff_change = if !req.change.is_empty() {
        req.change.clone()
    } else if let Some(c) = src_change {
        c
    } else {
        return Err(IrError::usage(
            "missing_change",
            "`solve --from <pareto_handle>` could not determine target `--change`",
        ));
    };
    let eff_snap = req.snapshot.clone().or(src_snap);

    let allowed_slots: BTreeSet<String> = if let Some(explicit) = &req.allow_scope {
        explicit.iter().cloned().collect()
    } else if let Some(sid) = scope_id.as_deref()
        && let Some(WireJson::Obj(scopes_map)) = ps_obj.get("scopes")
        && let Some(WireJson::Arr(arr)) = scopes_map.get(sid)
    {
        arr.iter()
            .filter_map(|v| v.as_str("scope_slot").ok().map(str::to_owned))
            .collect()
    } else {
        return Err(IrError::invalid(
            "invalid_pareto_scope",
            format!("pareto candidate `{raw_handle}` does not map to a concrete scope slot set"),
        ));
    };

    let ch = resolve_change_in_mod(ctx.ir, &eff_change, req.law_module.as_deref())?;
    let resolved_snap = archsig_eval::resolve_target_snapshot(ctx.ir, eff_snap.as_deref())
        .map_err(crate::shigure_bridge::eval_err_to_ir)?;
    let snap = &ctx.ir.object_model.snapshots[&resolved_snap];

    let mut freeze_slots = req.freeze_slots.clone();
    for (subj_id, subj) in &snap.subjects {
        for rule in &ch.allows {
            if crate::inv_support::entity_matches_qname(&subj.type_qname, &rule.type_field.0) {
                let slot_key = format!("{subj_id}.{}", rule.type_field.1);
                if !allowed_slots.contains(&slot_key) && !freeze_slots.contains(&slot_key) {
                    freeze_slots.push(slot_key);
                }
            }
        }
    }
    let saved_targets: Vec<String> = ps_obj
        .get("targets")
        .and_then(|v| match v {
            WireJson::Arr(arr) => Some(
                arr.iter()
                    .filter_map(|x| x.as_str("target").ok().map(str::to_owned))
                    .collect(),
            ),
            _ => None,
        })
        .unwrap_or_default();
    let mut req_targets_sorted = req.targets.clone();
    req_targets_sorted.sort();
    let mut saved_targets_sorted = saved_targets;
    saved_targets_sorted.sort();
    if req_targets_sorted != saved_targets_sorted {
        return handle_precondition_mismatch(
            ctx,
            req,
            handle,
            "targets_mismatch",
            format!(
                "pareto scope handle `{handle}` was computed for targets {:?}, which differs from requested targets {:?}",
                saved_targets_sorted, req_targets_sorted
            ),
        );
    }

    let mut synth_req = req.clone();
    synth_req.change = eff_change;
    synth_req.snapshot = Some(resolved_snap);
    synth_req.from_handle = None;
    synth_req.allow_scope = None;
    synth_req.freeze_slots = freeze_slots;
    synth_req.mode = SolveMode::default();
    compile_and_run_solve_no_reuse(ctx, &synth_req, 1)
}

/// 適用前提不一致または独立検算失敗時の共通処理（決して暗黙流用しない・通常 `solve` ハンドルを上書きしない）:
/// - `--allow-scope`/`--freeze` の合成上書きが無く、かつ `--change` が明示されている場合は、
///   通常求解を実行した上で `req` 自身の `canonical_args`（`--from` 含む）から独立した新規ハンドルを発行して
///   `structural_reuse` 証跡と caveat を記録する（通常 `solve` のキャッシュ済み証跡は一切書き換えない）。
/// - そうでない場合は fail-closed で `Undetermined` (exit 2) を新規ハンドルへ原子的に保存する。
pub(super) fn handle_precondition_mismatch(
    ctx: &CompileCtx<'_>,
    req: &SolveRequest,
    handle: &str,
    reason_code: &str,
    detail: String,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let can_fallback_standard = !req.change.is_empty()
        && req.allow_scope.is_none()
        && req.freeze_slots.is_empty()
        && match &req.mode {
            SolveMode::FutureReq { target, .. } => !target.is_empty(),
            _ => true,
        };

    let snap_label = req.snapshot.as_deref().unwrap_or("<from-handle>");
    let change_label = if req.change.is_empty() {
        "<from-handle>"
    } else {
        &req.change
    };
    let canon = req.canonical_args(snap_label, change_label);

    if can_fallback_standard {
        let mut fallback_req = req.clone();
        fallback_req.from_handle = None;
        fallback_req.allow_scope = None;
        fallback_req.freeze_slots.clear();
        let (fb_env, mut fb_ev) = compile_and_run_solve_no_reuse(ctx, &fallback_req, 1)?;

        let reuse_doc = WireJson::obj([
            ("reused", WireJson::Bool(false)),
            ("source_handle", WireJson::Str(handle.to_owned())),
            ("fallback", WireJson::Str("standard_solve".to_owned())),
            ("fallback_reason", WireJson::Str(reason_code.to_owned())),
            ("detail", WireJson::Str(detail)),
        ]);
        fb_ev
            .certificates
            .insert("structural_reuse".to_owned(), reuse_doc);

        let ps = fb_env.proof_scope.as_ref();
        let scope_kind = ps
            .map(|p| p.scope_kind)
            .unwrap_or(ProofScopeKind::ExactAlgebraicModel);
        let backends_used = ps
            .map(|p| p.backends_used.clone())
            .filter(|b| !b.is_empty())
            .unwrap_or_else(|| vec![BackendKind::ShigureSolve]);
        let applicability_satisfied = ps.is_some_and(|p| p.applicability_satisfied);
        let bounded = ps.is_some_and(|p| p.bounded);
        let vacuously_true_empty_fiber = ps.is_some_and(|p| p.vacuously_true_empty_fiber);
        let reevaluation_verified = ps.is_some_and(|p| p.reevaluation_verified);
        let caveat = match ps {
            Some(p) => format!(
                "{}; structural reuse from `{handle}` skipped ({reason_code}), fell back to standard solve",
                p.caveat
            ),
            None => format!(
                "structural reuse from `{handle}` skipped ({reason_code}), fell back to standard solve"
            ),
        };
        let inputs_doc = WireJson::obj([
            ("from_handle", WireJson::Str(handle.to_owned())),
            ("fallback_inputs", fb_ev.inputs.clone()),
            ("fallback_reason", WireJson::Str(reason_code.to_owned())),
        ]);

        // `req` 自身の `canonical_args`（`from={handle}` を含む）で独立した新規ハンドルを発行・保存する。
        // これにより `fallback_req` 側の通常 `solve` ハンドル・キャッシュを一切汚染しない。
        return finalize_compute_outcome(
            ctx,
            None,
            ComputeOutcomeArgs {
                command: "solve",
                canonical_args: &canon,
                verdict: fb_env.verdict,
                interrupt_kind: fb_env.interrupt_kind,
                summary: fb_env.summary,
                findings: fb_env.findings,
                candidates: fb_env.candidates,
                missing_slots: fb_env.missing_slots,
                next_actions: fb_env.next_actions,
                scope_kind,
                backends_used,
                applicability_satisfied,
                bounded,
                vacuously_true_empty_fiber,
                reevaluation_verified,
                caveat,
                applicability_checks: fb_ev.applicability_checks,
                certificates: fb_ev.certificates,
                reevaluation_doc: fb_ev.reevaluation,
                inputs_doc,
            },
        );
    }

    let full_detail =
        format!("structural reuse from `{handle}` rejected ({reason_code}): {detail}");
    let finding = make_undetermined_finding(
        "solve.undetermined.0".to_owned(),
        UndeterminedCode::ApplicabilityConditionNotMet,
        format!(
            "solve: undetermined ({})",
            UndeterminedCode::ApplicabilityConditionNotMet.as_str()
        ),
        full_detail.clone(),
        &[],
    );
    let mut certs = BTreeMap::new();
    certs.insert(
        "structural_reuse".to_owned(),
        WireJson::obj([
            ("reused", WireJson::Bool(false)),
            ("source_handle", WireJson::Str(handle.to_owned())),
            ("fallback", WireJson::Str("undetermined".to_owned())),
            ("fallback_reason", WireJson::Str(reason_code.to_owned())),
            ("detail", WireJson::Str(detail)),
        ]),
    );
    let inputs_doc = WireJson::obj([
        ("from_handle", WireJson::Str(handle.to_owned())),
        ("reason_code", WireJson::Str(reason_code.to_owned())),
    ]);
    finalize_compute_outcome(
        ctx,
        None,
        ComputeOutcomeArgs {
            command: "solve",
            canonical_args: &canon,
            verdict: Verdict::Undetermined,
            interrupt_kind: None,
            summary: format!(
                "solve: undetermined ({}): {full_detail}",
                UndeterminedCode::ApplicabilityConditionNotMet.as_str()
            ),
            findings: vec![finding],
            candidates: Vec::new(),
            missing_slots: Vec::new(),
            next_actions: Vec::<NextAction>::new(),
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: vec![BackendKind::ShigureSolve],
            applicability_satisfied: false,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: false,
            caveat: format!(
                "structural reuse from `{handle}` rejected ({reason_code}); fail-closed undetermined"
            ),
            applicability_checks: vec![ApplicabilityCheck {
                name: UndeterminedCode::ApplicabilityConditionNotMet
                    .as_str()
                    .to_owned(),
                passed: false,
                detail: full_detail,
            }],
            certificates: certs,
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
            inputs_doc,
        },
    )
}
