//! Future-Req 可動方向の像（命題 4.9）の再利用実装。
//!
//! - 現在ワークスペースからのドメイン再検出・`view` 本体・全 `when_expr`・パラメータ型・`bindings`・
//!   `--compare-law` (`Required` 絞り込み一致) を厳密照合して偽再利用を防止する（Major-4）。
//! - `--allow-scope` / `--freeze` のスロット逆引きは 1 対多・共有変数を検知して fail-closed とする（Major-4）。
//! - 独立検算（`all_verified == false`）に失敗した場合は決して `Established`/`Refuted` を返さず
//!   fail-closed とする（Major-2）。
//! - 全 SHIGURE 線形代数呼び出しを `run_shigure_guarded` 経由とし、`Control` / 資源上限を伝播する（Major-6）。

use super::{
    compute_snapshot_digest, encode_req_bindings_wire, encode_views_wire, format_coeff_domain_tag,
    handle_precondition_mismatch, parse_coeff_domain_tag, parse_fp_scalar, parse_rat_scalar,
};
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, eval_err_to_ir, finalize_compute_outcome,
    handle_eval_err_or_undet, run_shigure_guarded,
};
use crate::solve::finite_repair::resolve_change_decl;
use crate::solve::future_req::{collect_compare_invs, detect_future_req_domain};
use crate::solve::{SolveMode, SolveRequest};
use archsig_common::canonical::sha256_digest;
use archsig_eval::resolve_invariant;
use archsig_ir::{
    ApplicabilityCheck, BackendKind, CandidateEntry, EvidenceDoc, Finding, FindingCode,
    FindingKind, HumanGate, InvariantRole, IrChange, IrChangeClause, IrError, IrInvariant,
    IrResult, NextAction, ProofScopeKind, ResponseEnvelope, Severity, UnifiedIr, Verdict, WireJson,
    WireJsonExt, format_typed_expr,
};
use archsig_shigure::algebra::artin::{AffineSolutionField, solve_affine_field};
use archsig_shigure::algebra::scalar::{FpElem, Rat, RingCoeff};
use archsig_shigure::ir::term::CoeffDomain;
use std::collections::{BTreeMap, BTreeSet};

/// `build_future_req_reusable_structure` の引数構造体。
pub(crate) struct FutureReqReuseBuildArgs<'a> {
    pub(crate) ctx: &'a CompileCtx<'a>,
    pub(crate) snap_id: &'a str,
    pub(crate) ch: &'a IrChange,
    pub(crate) freq_inv: &'a IrInvariant,
    pub(crate) base_invs: &'a [&'a IrInvariant],
    pub(crate) comp_invs: &'a [(String, Vec<&'a IrInvariant>)],
    pub(crate) req_vars: &'a [String],
    pub(crate) internal_vars: &'a [String],
    pub(crate) domain: &'a CoeffDomain,
    pub(crate) is_linear: bool,
    pub(crate) req: &'a SolveRequest,
}

/// `solve --future-req` の再利用前提検証用 Law 構造ダイジェスト。
fn compute_future_req_law_structure_digest(
    ir: &UnifiedIr,
    ch: &IrChange,
    freq_inv: &IrInvariant,
    base_invs: &[&IrInvariant],
    comp_invs: &[(String, Vec<&IrInvariant>)],
    domain: &CoeffDomain,
    req_bindings: &BTreeMap<String, (String, String)>,
) -> String {
    let mut base_entries: Vec<WireJson> = base_invs
        .iter()
        .map(|inv| {
            WireJson::obj([
                ("qname", WireJson::Str(inv.qname.clone())),
                ("role", WireJson::Str(format!("{:?}", inv.role))),
                ("body", WireJson::Str(format_typed_expr(&inv.body))),
                (
                    "when",
                    inv.when_expr
                        .as_ref()
                        .map_or(WireJson::Null, |w| WireJson::Str(format_typed_expr(w))),
                ),
            ])
        })
        .collect();
    base_entries.sort_by_key(WireJson::to_canonical_json_line);

    let comp_entries: Vec<WireJson> = comp_invs
        .iter()
        .map(|(m, invs)| {
            let mut is: Vec<WireJson> = invs
                .iter()
                .map(|inv| {
                    WireJson::obj([
                        ("qname", WireJson::Str(inv.qname.clone())),
                        ("role", WireJson::Str(format!("{:?}", inv.role))),
                        ("body", WireJson::Str(format_typed_expr(&inv.body))),
                        (
                            "when",
                            inv.when_expr
                                .as_ref()
                                .map_or(WireJson::Null, |w| WireJson::Str(format_typed_expr(w))),
                        ),
                    ])
                })
                .collect();
            is.sort_by_key(WireJson::to_canonical_json_line);
            WireJson::obj([
                ("module", WireJson::Str(m.clone())),
                ("invs", WireJson::Arr(is)),
            ])
        })
        .collect();

    let ch_params: Vec<WireJson> = ch
        .params
        .iter()
        .map(|(n, ty)| WireJson::Str(format!("{n}:{ty:?}")))
        .collect();
    let freq_params: Vec<WireJson> = freq_inv
        .scalar_params
        .iter()
        .map(|(n, ty)| WireJson::Str(format!("{n}:{ty:?}")))
        .collect();

    let clauses_entries: Vec<WireJson> =
        ch.clauses
            .iter()
            .map(|cl| match cl {
                IrChangeClause::Allow {
                    target,
                    field,
                    value,
                    cost,
                    ..
                } => WireJson::obj([
                    ("kind", WireJson::Str("allow".to_owned())),
                    ("slot", WireJson::Str(format!("{target}.{field}"))),
                    ("value", WireJson::Str(format_typed_expr(value))),
                    (
                        "cost",
                        WireJson::Str(cost.as_ref().map_or_else(
                            || "none".to_owned(),
                            |c| format!("{}/{}", c.num(), c.den()),
                        )),
                    ),
                ]),
                IrChangeClause::Goal(e) => WireJson::obj([
                    ("kind", WireJson::Str("goal".to_owned())),
                    ("expr", WireJson::Str(format_typed_expr(e))),
                ]),
                IrChangeClause::FixDecl(d) => WireJson::obj([
                    ("kind", WireJson::Str("fix_decl".to_owned())),
                    ("decl", WireJson::Str(d.clone())),
                ]),
                IrChangeClause::FixField { target, field, .. } => WireJson::obj([
                    ("kind", WireJson::Str("fix_field".to_owned())),
                    ("slot", WireJson::Str(format!("{target}.{field}"))),
                ]),
                other => WireJson::Str(format!("{other:?}")),
            })
            .collect();

    let wire = WireJson::obj([
        ("domain", WireJson::Str(format_coeff_domain_tag(domain))),
        ("change", WireJson::Str(ch.qname.clone())),
        ("change_params", WireJson::Arr(ch_params)),
        (
            "change_when",
            ch.when_expr
                .as_ref()
                .map_or(WireJson::Null, |w| WireJson::Str(format_typed_expr(w))),
        ),
        ("future_req", WireJson::Str(freq_inv.qname.clone())),
        ("future_req_params", WireJson::Arr(freq_params)),
        (
            "future_req_body",
            WireJson::Str(format_typed_expr(&freq_inv.body)),
        ),
        (
            "future_req_when",
            freq_inv
                .when_expr
                .as_ref()
                .map_or(WireJson::Null, |w| WireJson::Str(format_typed_expr(w))),
        ),
        ("views", encode_views_wire(ir)),
        ("req_bindings", encode_req_bindings_wire(req_bindings)),
        ("base_invs", WireJson::Arr(base_entries)),
        ("compare_invs", WireJson::Arr(comp_entries)),
        ("clauses", WireJson::Arr(clauses_entries)),
    ]);
    sha256_digest(wire.to_canonical_json_line().as_bytes())
}

/// `solve --future-req` の `certificates["reusable_future_req"]` を生成する。
pub(crate) fn build_future_req_reusable_structure(
    args: FutureReqReuseBuildArgs<'_>,
) -> Option<WireJson> {
    let FutureReqReuseBuildArgs {
        ctx,
        snap_id,
        ch,
        freq_inv,
        base_invs,
        comp_invs,
        req_vars,
        internal_vars,
        domain,
        is_linear,
        req,
    } = args;
    let snap_digest = compute_snapshot_digest(ctx.ir, snap_id).ok()?;
    let law_digest = compute_future_req_law_structure_digest(
        ctx.ir,
        ch,
        freq_inv,
        base_invs,
        comp_invs,
        domain,
        &req.bindings,
    );

    // 内部パラメータ名 → 正規スロット (`target.field`) 及び別名 (`subject.field`) の対応表
    let mut var_canonical_slots: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut var_aliases: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let snap = ctx.ir.object_model.snapshots.get(snap_id);
    for cl in &ch.clauses {
        if let IrChangeClause::Allow {
            target,
            owner_type_qname,
            field,
            value,
            ..
        } = cl
        {
            let mut touched_vars = BTreeSet::new();
            archsig_ir::visit_typed_expr(value, &mut |n| {
                if let archsig_ir::TypedExprKind::Var(v) = &n.kind {
                    touched_vars.insert(v.clone());
                }
            });
            for iv in internal_vars {
                if touched_vars.contains(iv) {
                    let pslot = format!("{target}.{field}");
                    let c_entry = var_canonical_slots.entry(iv.clone()).or_default();
                    if !c_entry.contains(&pslot) {
                        c_entry.push(pslot.clone());
                    }
                    let a_entry = var_aliases.entry(iv.clone()).or_default();
                    if !a_entry.contains(&pslot) {
                        a_entry.push(pslot);
                    }
                    if let Some((_, bound_subj)) = req.bindings.get(target) {
                        let sslot = format!("{bound_subj}.{field}");
                        if !a_entry.contains(&sslot) {
                            a_entry.push(sslot);
                        }
                    } else if let Some(s) = snap {
                        let matching: Vec<&String> = s
                            .subjects
                            .iter()
                            .filter(|(_, su)| su.type_qname == *owner_type_qname)
                            .map(|(sid, _)| sid)
                            .collect();
                        if matching.len() == 1 {
                            let sslot = format!("{}.{field}", matching[0]);
                            if !a_entry.contains(&sslot) {
                                a_entry.push(sslot);
                            }
                        }
                    }
                }
            }
        }
    }
    let encode_slot_map = |m: BTreeMap<String, Vec<String>>| {
        WireJson::obj(
            m.into_iter()
                .map(|(k, vs)| {
                    (
                        k,
                        WireJson::Arr(vs.into_iter().map(WireJson::Str).collect()),
                    )
                })
                .collect::<Vec<_>>(),
        )
    };

    let mut sorted_targets: Vec<String> = base_invs.iter().map(|i| i.qname.clone()).collect();
    sorted_targets.sort();
    let compare_laws: Vec<String> = comp_invs.iter().map(|(m, _)| m.clone()).collect();

    Some(WireJson::obj([
        ("version", WireJson::Nat(2)),
        ("kind", WireJson::Str("future_req_movable_image".to_owned())),
        ("theorem", WireJson::Str("SHIGURE_Prop_4.9".to_owned())),
        ("change", WireJson::Str(ch.qname.clone())),
        ("snapshot", WireJson::Str(snap_id.to_owned())),
        ("future_req", WireJson::Str(freq_inv.qname.clone())),
        (
            "law_module",
            req.law_module
                .as_ref()
                .map_or(WireJson::Null, |m| WireJson::Str(m.clone())),
        ),
        ("domain", WireJson::Str(format_coeff_domain_tag(domain))),
        ("linear", WireJson::Bool(is_linear)),
        ("req_bindings", encode_req_bindings_wire(&req.bindings)),
        (
            "targets",
            WireJson::Arr(sorted_targets.into_iter().map(WireJson::Str).collect()),
        ),
        (
            "compare_laws",
            WireJson::Arr(compare_laws.into_iter().map(WireJson::Str).collect()),
        ),
        (
            "req_vars",
            WireJson::Arr(req_vars.iter().cloned().map(WireJson::Str).collect()),
        ),
        (
            "internal_vars",
            WireJson::Arr(internal_vars.iter().cloned().map(WireJson::Str).collect()),
        ),
        ("internal_var_slots", encode_slot_map(var_aliases)),
        (
            "internal_var_canonical_slots",
            encode_slot_map(var_canonical_slots),
        ),
        ("snapshot_digest", WireJson::Str(snap_digest)),
        ("law_structure_digest", WireJson::Str(law_digest)),
        ("ir_digest", WireJson::Str(ctx.ir.ir_digest.clone())),
    ]))
}

pub(super) fn reuse_future_req_movable_image(
    ctx: &CompileCtx<'_>,
    req: &SolveRequest,
    handle: &str,
    reuse_w: &WireJson,
    freq_w: &WireJson,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    // モード適合性検査（Major-6: `--optimize` や `--why-not` を黙殺しない）
    match &req.mode {
        SolveMode::Optimize { .. } => {
            return Err(IrError::usage(
                "conflicting_flags",
                format!(
                    "`--from {handle}` holds a `--future-req` movable-direction image and cannot be combined with `--optimize`"
                ),
            ));
        }
        SolveMode::WhyNot { .. } => {
            return Err(IrError::usage(
                "conflicting_flags",
                "`--from` cannot be combined with `--why-not`",
            ));
        }
        SolveMode::FutureReq { .. } | SolveMode::Standard { .. } => {}
    }

    let r_obj = reuse_w.as_obj("reusable_future_req")?;
    let f_obj = freq_w.as_obj("future_req")?;

    let saved_change = r_obj
        .get("change")
        .and_then(|v| v.as_str("change").ok())
        .ok_or_else(|| IrError::invalid("corrupt_reuse_cert", "missing `change`"))?;
    let saved_snap = r_obj
        .get("snapshot")
        .and_then(|v| v.as_str("snapshot").ok())
        .ok_or_else(|| IrError::invalid("corrupt_reuse_cert", "missing `snapshot`"))?;
    let saved_freq = r_obj
        .get("future_req")
        .and_then(|v| v.as_str("future_req").ok())
        .ok_or_else(|| IrError::invalid("corrupt_reuse_cert", "missing `future_req`"))?;
    let saved_domain_str = r_obj
        .get("domain")
        .and_then(|v| v.as_str("domain").ok())
        .ok_or_else(|| IrError::invalid("corrupt_reuse_cert", "missing `domain`"))?;
    let saved_domain = parse_coeff_domain_tag(saved_domain_str).ok_or_else(|| {
        IrError::invalid(
            "corrupt_reuse_cert",
            format!("invalid domain `{saved_domain_str}`"),
        )
    })?;
    let saved_linear = r_obj
        .get("linear")
        .and_then(|v| v.as_bool("linear").ok())
        .unwrap_or(false);
    let saved_snap_digest = r_obj
        .get("snapshot_digest")
        .and_then(|v| v.as_str("snapshot_digest").ok())
        .ok_or_else(|| IrError::invalid("corrupt_reuse_cert", "missing `snapshot_digest`"))?;
    let saved_law_digest = r_obj
        .get("law_structure_digest")
        .and_then(|v| v.as_str("law_structure_digest").ok())
        .ok_or_else(|| IrError::invalid("corrupt_reuse_cert", "missing `law_structure_digest`"))?;
    let saved_law_mod = r_obj
        .get("law_module")
        .and_then(|v| match v {
            WireJson::Null => Some(None),
            WireJson::Str(s) => Some(Some(s.as_str())),
            _ => None,
        })
        .ok_or_else(|| IrError::invalid("corrupt_reuse_cert", "invalid `law_module`"))?;
    let saved_req_bindings = r_obj
        .get("req_bindings")
        .ok_or_else(|| IrError::invalid("corrupt_reuse_cert", "missing `req_bindings`"))?;
    let req_vars: Vec<String> = r_obj
        .get("req_vars")
        .and_then(|v| v.as_arr("req_vars").ok())
        .ok_or_else(|| IrError::invalid("corrupt_reuse_cert", "missing `req_vars`"))?
        .iter()
        .map(|e| e.as_str("req_var").map(ToOwned::to_owned))
        .collect::<IrResult<Vec<_>>>()?;
    let internal_vars: Vec<String> = r_obj
        .get("internal_vars")
        .and_then(|v| v.as_arr("internal_vars").ok())
        .ok_or_else(|| IrError::invalid("corrupt_reuse_cert", "missing `internal_vars`"))?
        .iter()
        .map(|e| e.as_str("internal_var").map(ToOwned::to_owned))
        .collect::<IrResult<Vec<_>>>()?;
    let saved_compare_laws: Vec<String> = r_obj
        .get("compare_laws")
        .and_then(|v| v.as_arr("compare_laws").ok())
        .map(|arr| {
            arr.iter()
                .filter_map(|e| e.as_str("cmp").ok().map(ToOwned::to_owned))
                .collect()
        })
        .unwrap_or_default();

    // 1. 線形性前提検査
    if !saved_linear {
        return handle_precondition_mismatch(
            ctx,
            req,
            handle,
            "non_linear_future_req",
            format!(
                "stored `--future-req` structure in `{handle}` is non-linear; structural reuse requires affine laws"
            ),
        );
    }

    // 2. スナップショット名・値一致検査
    let target_snap = if let Some(s) = &req.snapshot {
        s.clone()
    } else if ctx.ir.object_model.snapshots.contains_key(saved_snap) {
        saved_snap.to_owned()
    } else {
        return handle_precondition_mismatch(
            ctx,
            req,
            handle,
            "snapshot_mismatch",
            format!("saved snapshot `{saved_snap}` does not exist in current workspace"),
        );
    };
    if target_snap != saved_snap {
        return handle_precondition_mismatch(
            ctx,
            req,
            handle,
            "snapshot_mismatch",
            format!(
                "requested snapshot `{target_snap}` differs from handle snapshot `{saved_snap}`"
            ),
        );
    }
    let cur_snap_digest = compute_snapshot_digest(ctx.ir, &target_snap)?;
    if cur_snap_digest != saved_snap_digest {
        return handle_precondition_mismatch(
            ctx,
            req,
            handle,
            "snapshot_values_mismatch",
            format!("snapshot `{target_snap}` field values changed since handle `{handle}`"),
        );
    }

    // 3. bindings / law_module / compare_laws / change / future_req / domain / law_structure_digest 一致検査
    if &encode_req_bindings_wire(&req.bindings) != saved_req_bindings {
        return handle_precondition_mismatch(
            ctx,
            req,
            handle,
            "bindings_mismatch",
            format!("`--bind` bindings differ from source handle `{handle}`"),
        );
    }
    if let Some(lm) = &req.law_module
        && saved_law_mod != Some(lm.as_str())
    {
        return handle_precondition_mismatch(
            ctx,
            req,
            handle,
            "law_module_mismatch",
            format!(
                "`--law-module {lm}` differs from handle law_module `{}`",
                saved_law_mod.unwrap_or("<all>")
            ),
        );
    }
    let (req_dirs_map, req_freq_target, req_compare_laws) = match &req.mode {
        SolveMode::FutureReq {
            target,
            req_dirs,
            compare_laws,
        } => (req_dirs.clone(), target.as_str(), compare_laws.as_slice()),
        _ => (BTreeMap::new(), "", &[][..]),
    };

    if !req_compare_laws.is_empty() && req_compare_laws != saved_compare_laws.as_slice() {
        return handle_precondition_mismatch(
            ctx,
            req,
            handle,
            "compare_law_mismatch",
            "requested `--compare-law` differs from handle".to_owned(),
        );
    }

    let resolved_ch = if req.change.is_empty() {
        match ctx.ir.change_model.changes.get(saved_change) {
            Some(c) => c,
            None => {
                return handle_precondition_mismatch(
                    ctx,
                    req,
                    handle,
                    "change_missing",
                    format!("saved change `{saved_change}` not found in current workspace"),
                );
            }
        }
    } else {
        let c = resolve_change_decl(ctx.ir, &req.change).map_err(eval_err_to_ir)?;
        if c.qname != saved_change {
            return handle_precondition_mismatch(
                ctx,
                req,
                handle,
                "change_mismatch",
                format!(
                    "`--change {}` differs from handle change `{saved_change}`",
                    c.qname
                ),
            );
        }
        c
    };

    let resolved_freq = if req_freq_target.is_empty() {
        match ctx.ir.constraint_system.invariants.get(saved_freq) {
            Some(inv) => inv,
            None => {
                return handle_precondition_mismatch(
                    ctx,
                    req,
                    handle,
                    "future_req_missing",
                    format!("saved future_req `{saved_freq}` not found in current workspace"),
                );
            }
        }
    } else {
        let cand_name = if let Some(lm) = req.law_module.as_deref().or(saved_law_mod)
            && !req_freq_target.contains('.')
            && ctx
                .ir
                .constraint_system
                .invariants
                .contains_key(&format!("{lm}.{req_freq_target}"))
        {
            format!("{lm}.{req_freq_target}")
        } else {
            req_freq_target.to_owned()
        };
        let inv = resolve_invariant(ctx.ir, &cand_name).map_err(eval_err_to_ir)?;
        if inv.qname != saved_freq {
            return handle_precondition_mismatch(
                ctx,
                req,
                handle,
                "future_req_mismatch",
                format!(
                    "`--future-req {}` differs from handle `{saved_freq}`",
                    inv.qname
                ),
            );
        }
        inv
    };

    // `--compare-law` を `future_req.rs` と同一ロジック (`InvariantRole::Required`) で収集（Major-4）
    let comp_invs = match collect_compare_invs(ctx, &saved_compare_laws) {
        Ok(c) => c,
        Err(e) => {
            return handle_precondition_mismatch(
                ctx,
                req,
                handle,
                "compare_law_missing",
                e.to_string(),
            );
        }
    };
    let comp_mods: BTreeSet<&str> = saved_compare_laws.iter().map(String::as_str).collect();
    let saved_target_names: Vec<String> = r_obj
        .get("targets")
        .and_then(|v| v.as_arr("targets").ok())
        .map(|a| {
            a.iter()
                .filter_map(|e| e.as_str("t").ok().map(ToOwned::to_owned))
                .collect()
        })
        .unwrap_or_default();
    let mut base_invs: Vec<&IrInvariant> = if req.targets.is_empty() {
        ctx.ir
            .constraint_system
            .invariants
            .values()
            .filter(|i| {
                i.role == InvariantRole::Required
                    && i.scalar_params.is_empty()
                    && !comp_mods.contains(i.module.as_str())
                    && saved_law_mod.is_none_or(|lm| i.module == lm)
            })
            .collect()
    } else {
        let mut out = Vec::new();
        for t in &req.targets {
            let inv = resolve_invariant(ctx.ir, t).map_err(eval_err_to_ir)?;
            if !out.iter().any(|b: &&IrInvariant| b.qname == inv.qname) {
                out.push(inv);
            }
        }
        out
    };
    for decl in &resolved_ch.fixed_decls {
        if let Ok(inv) = resolve_invariant(ctx.ir, decl)
            && !base_invs.iter().any(|b| b.qname == inv.qname)
        {
            base_invs.push(inv);
        }
    }
    let mut cur_target_names: Vec<String> = base_invs.iter().map(|i| i.qname.clone()).collect();
    cur_target_names.sort();
    if cur_target_names != saved_target_names {
        return handle_precondition_mismatch(
            ctx,
            req,
            handle,
            "targets_mismatch",
            "active target invariants changed since handle".to_owned(),
        );
    }

    // 現在ワークスペースの係数域を独立に再検出して照合（Major-4）
    let cur_domain = match detect_future_req_domain(
        ctx.ir,
        resolved_ch,
        resolved_freq,
        &base_invs,
        &comp_invs,
    ) {
        Ok(d) => d,
        Err(e) => {
            return handle_precondition_mismatch(ctx, req, handle, "domain_mismatch", e.message());
        }
    };
    if cur_domain != saved_domain {
        return handle_precondition_mismatch(
            ctx,
            req,
            handle,
            "domain_mismatch",
            format!(
                "current coefficient domain `{}` differs from handle domain `{saved_domain_str}`",
                format_coeff_domain_tag(&cur_domain)
            ),
        );
    }

    let cur_law_digest = compute_future_req_law_structure_digest(
        ctx.ir,
        resolved_ch,
        resolved_freq,
        &base_invs,
        &comp_invs,
        &cur_domain,
        &req.bindings,
    );
    if cur_law_digest != saved_law_digest {
        return handle_precondition_mismatch(
            ctx,
            req,
            handle,
            "structure_mismatch",
            format!("law, view, or change clauses changed since handle `{handle}`"),
        );
    }

    // `--req-dir` キー検証
    let req_set: BTreeSet<&str> = req_vars.iter().map(String::as_str).collect();
    for k in req_dirs_map.keys() {
        if !req_set.contains(k.as_str()) {
            return Err(IrError::usage(
                "unknown_req_dir_var",
                format!(
                    "`--req-dir` references unknown scalar parameter `{k}` (expected one of: {})",
                    req_vars.join(", ")
                ),
            ));
        }
    }

    // 任意の `--allow-scope` / `--freeze` による内部変数列部分集合の解決（1 対多・共有を fail-closed: Major-4）
    let allowed_int_indices: Vec<usize> = resolve_allowed_internal_vars(
        req,
        &internal_vars,
        r_obj.get("internal_var_slots"),
        r_obj.get("internal_var_canonical_slots"),
    )?;
    let full_scope = allowed_int_indices.len() == internal_vars.len();

    let cands_arr = f_obj
        .get("candidates")
        .and_then(|v| v.as_arr("candidates").ok())
        .ok_or_else(|| IrError::invalid("corrupt_reuse_cert", "missing `future_req.candidates`"))?;

    let allowed_names: Vec<String> = allowed_int_indices
        .iter()
        .map(|&i| internal_vars[i].clone())
        .collect();
    let canon = req.canonical_args(&target_snap, saved_change);
    let inputs_doc = WireJson::obj([
        ("from_handle", WireJson::Str(handle.to_owned())),
        ("change", WireJson::Str(saved_change.to_owned())),
        ("snapshot", WireJson::Str(target_snap.clone())),
        ("future_req", WireJson::Str(saved_freq.to_owned())),
        (
            "req_dir",
            WireJson::obj(
                req_dirs_map
                    .iter()
                    .map(|(k, v)| (k.clone(), WireJson::Str(v.clone())))
                    .collect::<Vec<_>>(),
            ),
        ),
        (
            "allowed_internal_vars",
            WireJson::Arr(allowed_names.iter().cloned().map(WireJson::Str).collect()),
        ),
    ]);

    let eval_res = match &saved_domain {
        CoeffDomain::Q => {
            let zero_q = Rat::zero();
            match eval_future_req_reuse_over_field(FutureReqEvalArgs {
                ctx,
                cands_arr,
                req_vars: &req_vars,
                internal_vars: &internal_vars,
                req_dirs_map: &req_dirs_map,
                allowed_int_indices: &allowed_int_indices,
                full_scope,
                zero_c: &zero_q,
                parse_scalar: parse_rat_scalar,
            }) {
                Ok(Ok(r)) => r,
                Ok(Err(eval_err)) => {
                    return handle_eval_err_or_undet(
                        ctx,
                        "solve",
                        &canon,
                        vec![BackendKind::MultiLift],
                        inputs_doc,
                        eval_err,
                    );
                }
                Err(ir_err) => return Err(ir_err),
            }
        }
        CoeffDomain::Fp(p) => {
            let zero_fp = FpElem::try_zero(p.clone())
                .map_err(|e| IrError::invalid("corrupt_reuse_cert", e.to_string()))?;
            let p_cl = p.clone();
            match eval_future_req_reuse_over_field(FutureReqEvalArgs {
                ctx,
                cands_arr,
                req_vars: &req_vars,
                internal_vars: &internal_vars,
                req_dirs_map: &req_dirs_map,
                allowed_int_indices: &allowed_int_indices,
                full_scope,
                zero_c: &zero_fp,
                parse_scalar: move |raw: &str| parse_fp_scalar(raw, &p_cl),
            }) {
                Ok(Ok(r)) => r,
                Ok(Err(eval_err)) => {
                    return handle_eval_err_or_undet(
                        ctx,
                        "solve",
                        &canon,
                        vec![BackendKind::MultiLift],
                        inputs_doc,
                        eval_err,
                    );
                }
                Err(ir_err) => return Err(ir_err),
            }
        }
        CoeffDomain::Z => {
            return handle_precondition_mismatch(
                ctx,
                req,
                handle,
                "domain_mismatch",
                "integer domain Z is not supported for `--future-req` reuse".to_owned(),
            );
        }
    };

    // 独立検算に失敗した場合は決して Established / Refuted を返さず fail-closed（Major-2）
    if !eval_res.all_verified {
        return handle_precondition_mismatch(
            ctx,
            req,
            handle,
            "verification_failed",
            format!(
                "saved movable-direction image / cokernel certificate in `{handle}` failed independent algebraic verification"
            ),
        );
    }

    let reuse_cert = WireJson::obj([
        ("reused", WireJson::Bool(true)),
        ("kind", WireJson::Str("future_req_movable_image".to_owned())),
        ("theorem", WireJson::Str("SHIGURE_Prop_4.9".to_owned())),
        ("source_handle", WireJson::Str(handle.to_owned())),
        ("domain", WireJson::Str(saved_domain_str.to_owned())),
        ("full_scope", WireJson::Bool(full_scope)),
        (
            "allowed_internal_vars",
            WireJson::Arr(allowed_names.iter().cloned().map(WireJson::Str).collect()),
        ),
        ("candidates", WireJson::Arr(eval_res.candidate_details)),
        ("verified", WireJson::Bool(eval_res.all_verified)),
    ]);
    let mut certs = BTreeMap::new();
    certs.insert("structural_reuse".to_owned(), reuse_cert);

    let verdict = if eval_res.all_liftable {
        Verdict::Established
    } else {
        Verdict::Refuted
    };
    let next_actions = if verdict == Verdict::Refuted {
        vec![NextAction::AskHuman {
            gate: HumanGate::ReviewConstraintsOrScope,
            options: vec![
                "expose_more_internal_vars".to_owned(),
                "relax_future_req".to_owned(),
            ],
            reason: "nonzero cokernel obstruction [J_t tau] blocks lift under saved movable-direction image"
                .to_owned(),
        }]
    } else {
        Vec::new()
    };

    finalize_compute_outcome(
        ctx,
        None,
        ComputeOutcomeArgs {
            command: "solve",
            canonical_args: &canon,
            verdict,
            interrupt_kind: None,
            summary: if verdict == Verdict::Established {
                format!(
                    "{saved_change}: requested direction is liftable for `{saved_freq}` via reused movable-direction image `{handle}`"
                )
            } else {
                format!(
                    "{saved_change}: requested direction cannot be lifted for `{saved_freq}` via reused movable-direction image `{handle}`"
                )
            },
            findings: eval_res.findings,
            candidates: eval_res.candidates,
            missing_slots: Vec::new(),
            next_actions,
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: vec![BackendKind::MultiLift],
            applicability_satisfied: true,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: true,
            caveat: format!(
                "reused verified movable-direction image & cokernel basis from `{handle}` (Proposition 4.9) with independent linear verification"
            ),
            applicability_checks: vec![ApplicabilityCheck {
                name: "future_req_movable_image_reuse".to_owned(),
                passed: true,
                detail: format!(
                    "snapshot/law/domain/linearity verified; {} internal var(s) active",
                    allowed_names.len()
                ),
            }],
            certificates: certs,
            reevaluation_doc: WireJson::obj([
                ("checked", WireJson::Bool(true)),
                ("matched", WireJson::Bool(true)),
                ("reused_from", WireJson::Str(handle.to_owned())),
            ]),
            inputs_doc,
        },
    )
}

fn resolve_allowed_internal_vars(
    req: &SolveRequest,
    internal_vars: &[String],
    var_slots_w: Option<&WireJson>,
    var_canon_slots_w: Option<&WireJson>,
) -> IrResult<Vec<usize>> {
    if req.allow_scope.is_none() && req.freeze_slots.is_empty() {
        return Ok((0..internal_vars.len()).collect());
    }
    let direct_var_idx: BTreeMap<&str, usize> = internal_vars
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_str(), i))
        .collect();

    let mut alias_to_vars: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
    if let Some(w) = var_slots_w
        && let Ok(obj) = w.as_obj("internal_var_slots")
    {
        for (iv, arr_w) in obj {
            if let Some(&i) = direct_var_idx.get(iv.as_str())
                && let Ok(arr) = arr_w.as_arr("slots")
            {
                for s in arr {
                    if let Ok(slot_name) = s.as_str("slot") {
                        alias_to_vars
                            .entry(slot_name.to_owned())
                            .or_default()
                            .insert(i);
                    }
                }
            }
        }
    }

    let mut var_canon_count: Vec<usize> = vec![0; internal_vars.len()];
    if let Some(w) = var_canon_slots_w
        && let Ok(obj) = w.as_obj("internal_var_canonical_slots")
    {
        for (iv, arr_w) in obj {
            if let Some(&i) = direct_var_idx.get(iv.as_str())
                && let Ok(arr) = arr_w.as_arr("slots")
            {
                var_canon_count[i] = arr.len();
            }
        }
    }

    let resolve_tok = |tok: &str, flag: &str| -> IrResult<usize> {
        if let Some(&i) = direct_var_idx.get(tok) {
            return Ok(i);
        }
        let Some(vars) = alias_to_vars.get(tok) else {
            return Err(IrError::usage(
                "unknown_scope_slot",
                format!(
                    "`{flag}` entry `{tok}` does not match any internal variable [{}]",
                    internal_vars.join(", ")
                ),
            ));
        };
        if vars.len() > 1 {
            let names: Vec<&str> = vars.iter().map(|&i| internal_vars[i].as_str()).collect();
            return Err(IrError::usage(
                "ambiguous_scope_slot",
                format!(
                    "`{flag}` slot `{tok}` maps to multiple internal variables [{}]; specify explicit internal variable names instead",
                    names.join(", ")
                ),
            ));
        }
        let idx = *vars.iter().next().expect("non-empty");
        if var_canon_count[idx] > 1 {
            return Err(IrError::usage(
                "shared_scope_slot",
                format!(
                    "`{flag}` slot `{tok}` uses internal variable `{}` which is shared across multiple slots; specify the internal variable name explicitly",
                    internal_vars[idx]
                ),
            ));
        }
        Ok(idx)
    };

    if let Some(allowed) = &req.allow_scope {
        let mut idxs = BTreeSet::new();
        for tok in allowed {
            idxs.insert(resolve_tok(tok, "--allow-scope")?);
        }
        return Ok(idxs.into_iter().collect());
    }
    let mut frozen = BTreeSet::new();
    for tok in &req.freeze_slots {
        frozen.insert(resolve_tok(tok, "--freeze")?);
    }
    Ok((0..internal_vars.len())
        .filter(|i| !frozen.contains(i))
        .collect())
}

struct FutureReqReuseEval {
    all_liftable: bool,
    all_verified: bool,
    candidates: Vec<CandidateEntry>,
    findings: Vec<Finding>,
    candidate_details: Vec<WireJson>,
}

struct FutureReqEvalArgs<'a, C, F> {
    ctx: &'a CompileCtx<'a>,
    cands_arr: &'a [WireJson],
    req_vars: &'a [String],
    internal_vars: &'a [String],
    req_dirs_map: &'a BTreeMap<String, String>,
    allowed_int_indices: &'a [usize],
    full_scope: bool,
    zero_c: &'a C,
    parse_scalar: F,
}

fn decode_matrix<C, F>(w: &WireJson, parse: &F) -> IrResult<Vec<Vec<C>>>
where
    F: Fn(&str) -> IrResult<C>,
{
    let rows = w.as_arr("matrix")?;
    let mut out = Vec::with_capacity(rows.len());
    for rw in rows {
        let cols = rw.as_arr("matrix_row")?;
        let mut row = Vec::with_capacity(cols.len());
        for cw in cols {
            let s = cw.as_str("scalar")?;
            row.push(parse(s)?);
        }
        out.push(row);
    }
    Ok(out)
}

fn eval_future_req_reuse_over_field<C, F>(
    args: FutureReqEvalArgs<'_, C, F>,
) -> IrResult<Result<FutureReqReuseEval, archsig_eval::EvalError>>
where
    C: archsig_shigure::algebra::syzygy::FieldCoeff,
    F: Fn(&str) -> IrResult<C>,
{
    let FutureReqEvalArgs {
        ctx,
        cands_arr,
        req_vars,
        internal_vars,
        req_dirs_map,
        allowed_int_indices,
        full_scope,
        zero_c,
        parse_scalar,
    } = args;

    let n_req = req_vars.len();
    let one_c = zero_c.one_like();
    let req_vecs: Vec<(String, Vec<C>)> = if req_dirs_map.is_empty() {
        req_vars
            .iter()
            .enumerate()
            .map(|(idx, rv)| {
                let mut v = vec![zero_c.zero_like(); n_req];
                v[idx] = one_c.clone();
                (format!("dir_{rv}"), v)
            })
            .collect()
    } else {
        let mut v = Vec::with_capacity(n_req);
        for rv in req_vars {
            if let Some(raw) = req_dirs_map.get(rv) {
                v.push(parse_scalar(raw)?);
            } else {
                v.push(zero_c.zero_like());
            }
        }
        vec![("dir_custom".to_owned(), v)]
    };

    let mut all_liftable = !cands_arr.is_empty();
    let mut all_verified = true;
    let mut candidates = Vec::new();
    let mut findings = Vec::new();
    let mut candidate_details = Vec::new();

    for (ci, cw) in cands_arr.iter().enumerate() {
        let co = cw.as_obj("future_req_candidate")?;
        let cid = co
            .get("id")
            .and_then(|v| v.as_str("id").ok())
            .unwrap_or("cand")
            .to_owned();
        let base_point_valid = co
            .get("base_point_valid")
            .and_then(|v| v.as_bool("base_point_valid").ok())
            .unwrap_or(false);
        let saved_smooth_chart = co
            .get("smooth_chart_exists")
            .and_then(|v| v.as_bool("smooth_chart_exists").ok())
            .unwrap_or(false);
        let saved_nonzero_minors_cnt = co
            .get("nonzero_minors")
            .and_then(|v| v.as_arr("nonzero_minors").ok())
            .map_or(0, |a| a.len());

        let j_t = decode_matrix(
            co.get("j_t")
                .ok_or_else(|| IrError::invalid("corrupt_reuse_cert", "missing `j_t`"))?,
            &parse_scalar,
        )?;
        let j_z_full = decode_matrix(
            co.get("j_z")
                .ok_or_else(|| IrError::invalid("corrupt_reuse_cert", "missing `j_z`"))?,
            &parse_scalar,
        )?;
        let saved_coker = decode_matrix(
            co.get("coker_basis")
                .ok_or_else(|| IrError::invalid("corrupt_reuse_cert", "missing `coker_basis`"))?,
            &parse_scalar,
        )?;

        let r = j_t.len();
        if j_z_full.len() != r
            || j_t.iter().any(|row| row.len() != n_req)
            || j_z_full.iter().any(|row| row.len() != internal_vars.len())
        {
            return Err(IrError::invalid(
                "corrupt_reuse_cert",
                "saved Jacobian matrix dimensions are inconsistent",
            ));
        }

        let j_z_eff: Vec<Vec<C>> = if full_scope {
            j_z_full.clone()
        } else {
            j_z_full
                .iter()
                .map(|row| {
                    allowed_int_indices
                        .iter()
                        .map(|&idx| row[idx].clone())
                        .collect()
                })
                .collect()
        };
        let n_eff = allowed_int_indices.len();

        let (rank_eff, torsor_eff, coker_eff) = if full_scope {
            let saved_rank = match co.get("rank_jz") {
                Some(WireJson::Nat(n)) => *n as usize,
                _ => 0,
            };
            let saved_torsor = match co.get("torsor_dim") {
                Some(WireJson::Nat(n)) => *n as usize,
                _ => 0,
            };
            let saved_coker_dim = match co.get("coker_jz_dim") {
                Some(WireJson::Nat(n)) => *n as usize,
                _ => saved_coker.len(),
            };
            (saved_rank, saved_torsor, saved_coker_dim)
        } else {
            let zero_r = vec![zero_c.zero_like(); r];
            let ksol = match run_shigure_guarded(ctx.ir, ctx.control, || {
                solve_affine_field(&j_z_eff, &zero_r, n_eff, zero_c)
            }) {
                Ok(Ok(sol)) => sol,
                Ok(Err(e)) => return Ok(Err(alg_err_to_eval_err(e))),
                Err(eval_err) => return Ok(Err(eval_err)),
            };
            let kdim = match ksol {
                AffineSolutionField::Consistent { kernel_basis, .. } => kernel_basis.len(),
                AffineSolutionField::Inconsistent { .. } => 0,
            };
            let rk = n_eff.saturating_sub(kdim);
            (rk, kdim, r.saturating_sub(rk))
        };

        let mut req_lift_wires = Vec::with_capacity(req_vecs.len());
        let mut cand_all_lift = base_point_valid;

        if base_point_valid {
            for (req_id, tau) in &req_vecs {
                let mut jt_tau = Vec::with_capacity(r);
                let mut neg_jt_tau = Vec::with_capacity(r);
                for row in &j_t {
                    let mut acc = zero_c.zero_like();
                    for (a, t) in row.iter().zip(tau) {
                        if !a.coeff_is_zero() && !t.coeff_is_zero() {
                            acc = acc.add_ref(&a.mul_ref(t));
                        }
                    }
                    neg_jt_tau.push(acc.neg_ref());
                    jt_tau.push(acc);
                }

                // 全範囲なら保存済み coker_basis で O(coker_dim * r) 即時障害判定を先行実行
                let mut fast_obstructed: Option<Vec<C>> = None;
                if full_scope {
                    for cb in &saved_coker {
                        if cb.len() != r {
                            return Err(IrError::invalid(
                                "corrupt_reuse_cert",
                                "coker_basis vector length mismatch",
                            ));
                        }
                        let mut pair = zero_c.zero_like();
                        for (c_i, v_i) in cb.iter().zip(&jt_tau) {
                            if !c_i.coeff_is_zero() && !v_i.coeff_is_zero() {
                                pair = pair.add_ref(&c_i.mul_ref(v_i));
                            }
                        }
                        if !pair.coeff_is_zero() {
                            let inv = pair.coeff_inv().expect("nonzero field element");
                            let cert: Vec<C> = cb.iter().map(|c| c.mul_ref(&inv)).collect();
                            fast_obstructed = Some(cert);
                            break;
                        }
                    }
                }

                if let Some(cert) = fast_obstructed {
                    let cert_ok = verify_coker_cert(&cert, &j_z_eff, &jt_tau, zero_c);
                    if !cert_ok {
                        all_verified = false;
                        break;
                    }
                    cand_all_lift = false;
                    req_lift_wires.push(WireJson::obj([
                        ("req_id", WireJson::Str(req_id.clone())),
                        (
                            "jt_tau_vector",
                            WireJson::Arr(
                                jt_tau
                                    .iter()
                                    .map(|x| WireJson::Str(x.to_string()))
                                    .collect(),
                            ),
                        ),
                        ("liftable", WireJson::Bool(false)),
                        (
                            "cokernel_certificate",
                            WireJson::Arr(
                                cert.iter().map(|x| WireJson::Str(x.to_string())).collect(),
                            ),
                        ),
                        ("verified", WireJson::Bool(true)),
                    ]));
                    continue;
                }

                let sol = match run_shigure_guarded(ctx.ir, ctx.control, || {
                    solve_affine_field(&j_z_eff, &neg_jt_tau, n_eff, zero_c)
                }) {
                    Ok(Ok(s)) => s,
                    Ok(Err(e)) => return Ok(Err(alg_err_to_eval_err(e))),
                    Err(eval_err) => return Ok(Err(eval_err)),
                };
                match sol {
                    AffineSolutionField::Consistent {
                        particular,
                        verified,
                        ..
                    } => {
                        let lift_ok =
                            verified && verify_lift_solution(&j_z_eff, &particular, &jt_tau);
                        if !lift_ok {
                            all_verified = false;
                            break;
                        }
                        req_lift_wires.push(WireJson::obj([
                            ("req_id", WireJson::Str(req_id.clone())),
                            (
                                "jt_tau_vector",
                                WireJson::Arr(
                                    jt_tau
                                        .iter()
                                        .map(|x| WireJson::Str(x.to_string()))
                                        .collect(),
                                ),
                            ),
                            ("liftable", WireJson::Bool(true)),
                            (
                                "dz_particular",
                                WireJson::Arr(
                                    particular
                                        .iter()
                                        .map(|x| WireJson::Str(x.to_string()))
                                        .collect(),
                                ),
                            ),
                            ("verified", WireJson::Bool(true)),
                        ]));
                    }
                    AffineSolutionField::Inconsistent {
                        certificate,
                        verified,
                    } => {
                        cand_all_lift = false;
                        // solve_affine_field の不能証書は c^T (-J_t tau) != 0（正規化前）のため
                        // c^T (J_t tau) = 1 へ正規化してから独立検算する
                        let mut dot_jt = zero_c.zero_like();
                        for (c_i, v_i) in certificate.iter().zip(&jt_tau) {
                            if !c_i.coeff_is_zero() && !v_i.coeff_is_zero() {
                                dot_jt = dot_jt.add_ref(&c_i.mul_ref(v_i));
                            }
                        }
                        let norm_cert: Vec<C> = match dot_jt.coeff_inv() {
                            Some(inv) => certificate.iter().map(|c| c.mul_ref(&inv)).collect(),
                            None => certificate,
                        };
                        let cert_ok =
                            verified && verify_coker_cert(&norm_cert, &j_z_eff, &jt_tau, zero_c);
                        if !cert_ok {
                            all_verified = false;
                            break;
                        }
                        req_lift_wires.push(WireJson::obj([
                            ("req_id", WireJson::Str(req_id.clone())),
                            (
                                "jt_tau_vector",
                                WireJson::Arr(
                                    jt_tau
                                        .iter()
                                        .map(|x| WireJson::Str(x.to_string()))
                                        .collect(),
                                ),
                            ),
                            ("liftable", WireJson::Bool(false)),
                            (
                                "cokernel_certificate",
                                WireJson::Arr(
                                    norm_cert
                                        .iter()
                                        .map(|x| WireJson::Str(x.to_string()))
                                        .collect(),
                                ),
                            ),
                            ("verified", WireJson::Bool(true)),
                        ]));
                    }
                }
            }
        }

        if !all_verified {
            break;
        }

        if !cand_all_lift {
            all_liftable = false;
        }

        // 部分スコープ時は制限ヤコビアン `J_z_eff` の全行フルランク (`coker_eff == 0`) を誠実に報告（Minor-3）
        let eff_smooth_chart = if full_scope {
            saved_smooth_chart
        } else {
            coker_eff == 0
        };
        let eff_nonzero_minors = if full_scope {
            saved_nonzero_minors_cnt
        } else {
            usize::from(coker_eff == 0)
        };

        let status = if !base_point_valid {
            "base_point_invalid"
        } else if cand_all_lift {
            "liftable"
        } else {
            "obstructed"
        };
        let detail = WireJson::obj([
            ("id", WireJson::Str(cid.clone())),
            ("status", WireJson::Str(status.to_owned())),
            ("base_point_valid", WireJson::Bool(base_point_valid)),
            ("rank_jz", WireJson::Nat(rank_eff as u64)),
            ("torsor_dim", WireJson::Nat(torsor_eff as u64)),
            ("coker_jz_dim", WireJson::Nat(coker_eff as u64)),
            ("smooth_chart_exists", WireJson::Bool(eff_smooth_chart)),
            ("nonzero_minors", WireJson::Nat(eff_nonzero_minors as u64)),
            ("partial_scope", WireJson::Bool(!full_scope)),
            ("req_lifts", WireJson::Arr(req_lift_wires)),
        ]);
        candidate_details.push(detail.clone());

        if cand_all_lift {
            candidates.push(CandidateEntry {
                index: ci,
                kind: "future_req_candidate".to_owned(),
                label: format!(
                    "{cid} (rank={rank_eff}, torsor={torsor_eff}, coker={coker_eff}, minors={eff_nonzero_minors})"
                ),
                cost: Some(format!("coker={coker_eff},torsor={torsor_eff}")),
                payload: detail,
            });
        } else {
            findings.push(Finding {
                id: format!("f_future_req_reuse_{ci}"),
                kind: FindingKind::Obstruction,
                severity: Severity::Blocking,
                code: FindingCode::Domain(archsig_ir::DomainFindingCode::FutureReqLiftObstructed),
                title: format!(
                    "候補 `{cid}` で要求方向を 1 次持ち上げ不能（再利用済み余核次元 {coker_eff}）"
                ),
                detail,
                locations: Vec::new(),
            });
        }
    }

    Ok(Ok(FutureReqReuseEval {
        all_liftable,
        all_verified,
        candidates,
        findings,
        candidate_details,
    }))
}

fn alg_err_to_eval_err(e: archsig_shigure::algebra::poly::AlgebraError) -> archsig_eval::EvalError {
    match e {
        archsig_shigure::algebra::poly::AlgebraError::Cancelled { signal, detail } => {
            archsig_eval::EvalError::interrupted(signal, detail)
        }
        archsig_shigure::algebra::poly::AlgebraError::ResourceLimitExceeded {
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

fn verify_lift_solution<C: RingCoeff>(j_z: &[Vec<C>], dz: &[C], jt_tau: &[C]) -> bool {
    if j_z.len() != jt_tau.len() {
        return false;
    }
    for (row, rhs) in j_z.iter().zip(jt_tau) {
        if row.len() != dz.len() {
            return false;
        }
        let mut acc = rhs.clone();
        for (a, x) in row.iter().zip(dz) {
            if !a.coeff_is_zero() && !x.coeff_is_zero() {
                acc = acc.add_ref(&a.mul_ref(x));
            }
        }
        if !acc.coeff_is_zero() {
            return false;
        }
    }
    true
}

fn verify_coker_cert<C: RingCoeff>(cert: &[C], j_z: &[Vec<C>], jt_tau: &[C], zero: &C) -> bool {
    if cert.len() != j_z.len() || cert.len() != jt_tau.len() {
        return false;
    }
    let n_cols = j_z.first().map_or(0, Vec::len);
    for col in 0..n_cols {
        let mut acc = zero.zero_like();
        for (i, c_i) in cert.iter().enumerate() {
            let a = &j_z[i][col];
            if !c_i.coeff_is_zero() && !a.coeff_is_zero() {
                acc = acc.add_ref(&c_i.mul_ref(a));
            }
        }
        if !acc.coeff_is_zero() {
            return false;
        }
    }
    let mut dot = zero.zero_like();
    for (c_i, v_i) in cert.iter().zip(jt_tau) {
        if !c_i.coeff_is_zero() && !v_i.coeff_is_zero() {
            dot = dot.add_ref(&c_i.mul_ref(v_i));
        }
    }
    dot == zero.one_like()
}
