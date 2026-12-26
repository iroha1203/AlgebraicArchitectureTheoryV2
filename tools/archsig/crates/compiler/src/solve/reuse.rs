//! Group D (D1): `solve --from <handle>` による幾何学的構造の再利用。
//!
//! 1. Ariadne 不能証明書（定理 4.7 / AAT 定理 11.8）からの許可範囲可否再判定:
//!    保存済み不能ハイパー辺族 `obstruction_hyperedges` と極小範囲族 `minimal_scopes` により、
//!    許可範囲 $S \subseteq \mathsf E$ の可否を線形再消去なしで高速に再判定する。
//! 2. 将来要求の可動方向の像（命題 4.9）からの `--req-dir` 再判定:
//!    保存済みヤコビ行列 $(J_t, J_z)$ と余核基底 $\ker(J_z^T)$ により、
//!    新しい要求方向 $\tau$（および任意の内部変数部分範囲 $S$）の 1 次持ち上げ可否を再判定する。
//!
//! いずれも適用前提（同一スナップショット・値一致・同一 Law 構造・線形性・係数域一致）を厳密検査し、
//! 条件外の場合は暗黙流用せず、明示理由付きで通常求解へフォールバックするか fail-closed で
//! `Undetermined` (`applicability_condition_not_met`) を返す。

use crate::poly_lower::scalar_from_typed_ir_value;
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, UndeterminedOutcomeArgs, eval_err_to_ir,
    finalize_compute_outcome, finalize_undetermined_outcome,
};
use crate::solve::ariadne_cache::AriadneCoeff;
use crate::solve::ariadne_solve::PreparedAriadne;
use crate::solve::finite_repair::resolve_change_decl;
use crate::solve::lower::{LoweredSolveProblem, SolveLowerOutcome, lower_solve_problem_in_module};
use crate::solve::{SolveMode, SolveRequest, compile_and_run_solve_no_reuse};
use archsig_common::canonical::sha256_digest;
use archsig_eval::resolve_invariant;
use archsig_ir::store::{StoredHandle, load_evidence, load_handle, save_evidence_opts};
use archsig_ir::{
    ApplicabilityCheck, BackendKind, CandidateEntry, EvidenceDoc, FieldState, Finding, FindingCode,
    FindingKind, HumanGate, InvariantRole, IrChange, IrChangeClause, IrError, IrInvariant,
    IrResult, NextAction, ProofScopeKind, ResponseEnvelope, Severity, UndeterminedCode, UnifiedIr,
    Verdict, WireJson, WireJsonExt, WireJsonObject, encode_ir_value, format_typed_expr,
};
use archsig_shigure::algebra::artin::{AffineSolutionField, solve_affine_field};
use archsig_shigure::algebra::poly::{ExprBindings, Poly, VarOrder};
use archsig_shigure::algebra::scalar::{FpElem, Rat, RingCoeff};
use archsig_shigure::ir::term::CoeffDomain;
use num_bigint::{BigInt, BigUint};
use std::collections::{BTreeMap, BTreeSet};
use std::str::FromStr;

// =========================================================================
// 1. 共通ダイジェスト・再利用構造メタデータ生成
// =========================================================================

pub(crate) fn format_coeff_domain_tag(domain: &CoeffDomain) -> String {
    match domain {
        CoeffDomain::Q => "Q".to_owned(),
        CoeffDomain::Z => "Z".to_owned(),
        CoeffDomain::Fp(p) => format!("Fp:{p}"),
    }
}

fn parse_coeff_domain_tag(raw: &str) -> Option<CoeffDomain> {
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

fn collect_poly_vars(pe: &archsig_shigure::ir::term::PolyExpr) -> BTreeSet<String> {
    let mut states = BTreeSet::new();
    let mut args = BTreeSet::new();
    let mut params = BTreeSet::new();
    pe.collect_vars(&mut states, &mut args, &mut params);
    let mut out = BTreeSet::new();
    out.extend(states);
    out.extend(args);
    out.extend(params);
    out
}

/// 単一変数の可逆アフィン式か（または定数・非線形式か）を正規タグ化する。
/// パラメータリネームに対して不変としつつ、定数変更や非線形化は厳密に検知する。
fn canonical_allow_post_tag<C: AriadneCoeff>(
    slot: &crate::solve::lower::AllowSlotMeta,
    var_order: &VarOrder,
    zero: &C,
) -> Option<String> {
    let vars = collect_poly_vars(&slot.post_poly);
    let poly = zero
        .poly_from_expr(&slot.post_poly, &ExprBindings::params_only(var_order))
        .ok()?;
    if vars.is_empty() {
        let (_, neg_c) = poly.try_affine_row(var_order.len())?;
        return Some(format!("const:{}", neg_c.neg_ref().encode_scalar()));
    }
    if vars.len() == 1 && poly.is_affine() {
        let vn = vars.iter().next()?;
        let vi = var_order.vars().iter().position(|x| x == vn)?;
        let (row, _) = poly.try_affine_row(var_order.len())?;
        if row[vi].coeff_inv().is_some() {
            return Some("surjective_affine_1var".to_owned());
        }
    }
    Some(format!("expr:{:?}", slot.post_poly))
}

/// Ariadne 不能証明書再利用のための Law 構造ダイジェスト（正コスト `allow` 部分集合を除く全構造）。
pub(crate) fn compute_ariadne_law_structure_digest<C: AriadneCoeff>(
    ir: &UnifiedIr,
    prob: &LoweredSolveProblem,
    ch: &IrChange,
    var_order: &VarOrder,
    zero: &C,
) -> IrResult<String> {
    let mut inv_entries = Vec::new();
    let mut sorted_targets = prob.active_targets.clone();
    sorted_targets.sort();
    sorted_targets.dedup();
    for tq in &sorted_targets {
        if let Some(inv) = ir.constraint_system.invariants.get(tq) {
            inv_entries.push(WireJson::obj([
                ("qname", WireJson::Str(inv.qname.clone())),
                ("body", WireJson::Str(format_typed_expr(&inv.body))),
                (
                    "when",
                    inv.when_expr
                        .as_ref()
                        .map_or(WireJson::Null, |w| WireJson::Str(format_typed_expr(w))),
                ),
            ]));
        }
    }

    let mut goals: Vec<String> = ch
        .clauses
        .iter()
        .filter_map(|cl| match cl {
            IrChangeClause::Goal(e) => Some(format_typed_expr(e)),
            _ => None,
        })
        .collect();
    goals.sort();

    let fixed_decls: Vec<String> = ch.fixed_decls.iter().cloned().collect();

    let mut zero_slots: Vec<WireJson> = prob
        .allow_slots
        .iter()
        .filter(|s| s.cost.num().sign() == num_bigint::Sign::NoSign)
        .map(|s| {
            let tag = canonical_allow_post_tag(s, var_order, zero)
                .unwrap_or_else(|| format!("raw:{:?}", s.post_poly));
            WireJson::obj([
                (
                    "slot",
                    WireJson::Str(format!("{}.{}", s.subject_id, s.field_name)),
                ),
                ("post", WireJson::Str(tag)),
            ])
        })
        .collect();
    zero_slots.sort_by_key(WireJson::to_canonical_json_line);

    let wire = WireJson::obj([
        (
            "domain",
            WireJson::Str(format_coeff_domain_tag(&prob.domain)),
        ),
        ("targets", WireJson::Arr(inv_entries)),
        (
            "goals",
            WireJson::Arr(goals.into_iter().map(WireJson::Str).collect()),
        ),
        (
            "fixed_decls",
            WireJson::Arr(fixed_decls.into_iter().map(WireJson::Str).collect()),
        ),
        ("zero_cost_slots", WireJson::Arr(zero_slots)),
    ]);
    Ok(sha256_digest(wire.to_canonical_json_line().as_bytes()))
}

/// `solve --optimize scope` の `certificates["ariadne"]` に埋め込む再利用メタデータを生成する。
pub(crate) fn build_ariadne_reusable_structure<C: AriadneCoeff>(
    ctx: &CompileCtx<'_>,
    prob: &LoweredSolveProblem,
    prep: &PreparedAriadne<C>,
    req: &SolveRequest,
    var_order: &VarOrder,
    zero: &C,
) -> Option<WireJson> {
    let ch = ctx.ir.change_model.changes.get(&prob.change_qname)?;
    let snap_digest = compute_snapshot_digest(ctx.ir, &prob.snapshot_id).ok()?;
    let law_digest =
        compute_ariadne_law_structure_digest(ctx.ir, prob, ch, var_order, zero).ok()?;

    let mut zero_slots: Vec<String> = prob
        .allow_slots
        .iter()
        .filter(|s| s.cost.num().sign() == num_bigint::Sign::NoSign)
        .map(|s| format!("{}.{}", s.subject_id, s.field_name))
        .collect();
    zero_slots.sort();
    zero_slots.dedup();

    let mut cand_baselines = Vec::new();
    for slot in &prob.allow_slots {
        if slot.cost.num().sign() == num_bigint::Sign::Plus {
            let label = format!("{}.{}", slot.subject_id, slot.field_name);
            let base_w = slot
                .baseline
                .as_ref()
                .map(encode_ir_value)
                .unwrap_or(WireJson::Null);
            cand_baselines.push((label, base_w));
        }
    }

    let mut sorted_targets = prob.active_targets.clone();
    sorted_targets.sort();
    sorted_targets.dedup();

    let bindings_w = WireJson::obj(
        prob.explicit_bindings
            .iter()
            .map(|(k, (s, subj))| (k.clone(), WireJson::Str(format!("@{s}/{subj}"))))
            .collect::<Vec<_>>(),
    );

    Some(WireJson::obj([
        ("version", WireJson::Nat(1)),
        (
            "kind",
            WireJson::Str("ariadne_impossibility_cert".to_owned()),
        ),
        (
            "theorem",
            WireJson::Str("SHIGURE_Thm_4.7_AAT_Thm_11.8".to_owned()),
        ),
        ("change", WireJson::Str(prob.change_qname.clone())),
        ("snapshot", WireJson::Str(prob.snapshot_id.clone())),
        (
            "law_module",
            req.law_module
                .as_ref()
                .map_or(WireJson::Null, |m| WireJson::Str(m.clone())),
        ),
        (
            "domain",
            WireJson::Str(format_coeff_domain_tag(&prob.domain)),
        ),
        ("linear", WireJson::Bool(true)),
        (
            "targets",
            WireJson::Arr(sorted_targets.into_iter().map(WireJson::Str).collect()),
        ),
        ("bindings", bindings_w),
        (
            "candidate_edges",
            WireJson::Arr(
                prep.candidate_labels
                    .iter()
                    .cloned()
                    .map(WireJson::Str)
                    .collect(),
            ),
        ),
        ("candidate_baselines", WireJson::obj(cand_baselines)),
        (
            "zero_cost_slots",
            WireJson::Arr(zero_slots.into_iter().map(WireJson::Str).collect()),
        ),
        ("snapshot_digest", WireJson::Str(snap_digest)),
        ("law_structure_digest", WireJson::Str(law_digest)),
        ("ir_digest", WireJson::Str(ctx.ir.ir_digest.clone())),
    ]))
}

/// `solve --future-req` の再利用前提検証用 Law 構造ダイジェスト。
pub(crate) fn compute_future_req_law_structure_digest(
    ch: &IrChange,
    freq_inv: &IrInvariant,
    base_invs: &[&IrInvariant],
    comp_invs: &[(String, Vec<&IrInvariant>)],
    domain: &CoeffDomain,
) -> String {
    let mut base_entries: Vec<WireJson> = base_invs
        .iter()
        .map(|inv| {
            WireJson::obj([
                ("qname", WireJson::Str(inv.qname.clone())),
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
                        ("body", WireJson::Str(format_typed_expr(&inv.body))),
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
        ("future_req", WireJson::Str(freq_inv.qname.clone())),
        (
            "future_req_body",
            WireJson::Str(format_typed_expr(&freq_inv.body)),
        ),
        ("base_invs", WireJson::Arr(base_entries)),
        ("compare_invs", WireJson::Arr(comp_entries)),
        ("clauses", WireJson::Arr(clauses_entries)),
    ]);
    sha256_digest(wire.to_canonical_json_line().as_bytes())
}

/// `solve --future-req` の `certificates["reusable_future_req"]` を生成する。
#[allow(clippy::too_many_arguments)]
pub(crate) fn build_future_req_reusable_structure(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    ch: &IrChange,
    freq_inv: &IrInvariant,
    base_invs: &[&IrInvariant],
    comp_invs: &[(String, Vec<&IrInvariant>)],
    req_vars: &[String],
    internal_vars: &[String],
    domain: &CoeffDomain,
    is_linear: bool,
    req: &SolveRequest,
) -> Option<WireJson> {
    let snap_digest = compute_snapshot_digest(ctx.ir, snap_id).ok()?;
    let law_digest =
        compute_future_req_law_structure_digest(ch, freq_inv, base_invs, comp_invs, domain);

    // 内部パラメータ名 → `target.field` 及び解決済み `subject.field` の対応表
    let mut var_slots: BTreeMap<String, Vec<String>> = BTreeMap::new();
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
                    let entry = var_slots.entry(iv.clone()).or_default();
                    let pslot = format!("{target}.{field}");
                    if !entry.contains(&pslot) {
                        entry.push(pslot);
                    }
                    if let Some((_, bound_subj)) = req.bindings.get(target) {
                        let sslot = format!("{bound_subj}.{field}");
                        if !entry.contains(&sslot) {
                            entry.push(sslot);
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
                            if !entry.contains(&sslot) {
                                entry.push(sslot);
                            }
                        }
                    }
                }
            }
        }
    }
    let var_slots_wire = WireJson::obj(
        var_slots
            .into_iter()
            .map(|(k, vs)| {
                (
                    k,
                    WireJson::Arr(vs.into_iter().map(WireJson::Str).collect()),
                )
            })
            .collect::<Vec<_>>(),
    );

    let mut sorted_targets: Vec<String> = base_invs.iter().map(|i| i.qname.clone()).collect();
    sorted_targets.sort();
    let compare_laws: Vec<String> = comp_invs.iter().map(|(m, _)| m.clone()).collect();

    Some(WireJson::obj([
        ("version", WireJson::Nat(1)),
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
        ("internal_var_slots", var_slots_wire),
        ("snapshot_digest", WireJson::Str(snap_digest)),
        ("law_structure_digest", WireJson::Str(law_digest)),
        ("ir_digest", WireJson::Str(ctx.ir.ir_digest.clone())),
    ]))
}

// =========================================================================
// 2. `solve --from <handle>` エントリポイント・前提検査・再判定
// =========================================================================

pub(crate) fn run_solve_from_handle(
    ctx: &CompileCtx<'_>,
    req: &SolveRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let handle = req
        .from_handle
        .as_deref()
        .ok_or_else(|| IrError::usage("missing_from_handle", "`--from` requires a handle"))?;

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
                "`solve --from {handle}` requires a `solve` handle, found `{}`",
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
        return reuse_ariadne_impossibility_cert(ctx, req, handle, &stored, a_obj, reuse_w);
    }

    // 2. Future-Req 可動方向の像 (`certificates["reusable_future_req"]` + `certificates["future_req"]`)
    if let (Some(reuse_w), Some(freq_w)) = (
        source_ev.certificates.get("reusable_future_req"),
        source_ev.certificates.get("future_req"),
    ) {
        return reuse_future_req_movable_image(ctx, req, handle, reuse_w, freq_w);
    }

    // 再利用可能構造を含まない `solve` ハンドル: 暗黙流用せずフォールバックまたは fail-closed
    handle_precondition_mismatch(
        ctx,
        req,
        handle,
        "handle_not_reusable",
        format!(
            "handle `{handle}` does not contain a reusable Ariadne impossibility certificate or future-req movable-direction image"
        ),
    )
}

/// 適用前提不一致時の共通処理（決して暗黙流用しない）:
/// - `--allow-scope`/`--freeze` の合成上書きが無く、かつ `--change` が明示されている場合は、
///   明示理由付きの `structural_reuse` 証跡を付与して通常求解へフォールバックする。
/// - そうでない場合（暗黙 `--change` 継承や合成スコープ指定時）は fail-closed で `Undetermined` (exit 2) を返す。
fn handle_precondition_mismatch(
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

    if can_fallback_standard {
        let mut fallback_req = req.clone();
        fallback_req.from_handle = None;
        fallback_req.allow_scope = None;
        fallback_req.freeze_slots.clear();
        let (mut env, mut ev) = compile_and_run_solve_no_reuse(ctx, &fallback_req)?;
        let reuse_doc = WireJson::obj([
            ("reused", WireJson::Bool(false)),
            ("source_handle", WireJson::Str(handle.to_owned())),
            ("fallback", WireJson::Str("standard_solve".to_owned())),
            ("fallback_reason", WireJson::Str(reason_code.to_owned())),
            ("detail", WireJson::Str(detail)),
        ]);
        ev.certificates
            .insert("structural_reuse".to_owned(), reuse_doc);
        if let Some(ps) = &mut env.proof_scope {
            ps.caveat = format!(
                "{}; structural reuse from `{handle}` skipped ({reason_code}), fell back to standard solve",
                ps.caveat
            );
        }
        if let Some(state_dir) = ctx.state_dir
            && let Some(ev_handle) = env.handle.as_deref()
        {
            let _ = save_evidence_opts(state_dir, ev_handle, &ev, ctx.no_fsync);
        }
        return Ok((env, ev));
    }

    let canon = req.canonical_args(
        req.snapshot.as_deref().unwrap_or("<from-handle>"),
        if req.change.is_empty() {
            "<from-handle>"
        } else {
            &req.change
        },
    );
    let inputs_doc = WireJson::obj([
        ("from_handle", WireJson::Str(handle.to_owned())),
        ("reason_code", WireJson::Str(reason_code.to_owned())),
    ]);
    let (env, mut ev) = finalize_undetermined_outcome(
        ctx,
        None,
        UndeterminedOutcomeArgs {
            command: "solve",
            canonical_args: &canon,
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            detail: format!("structural reuse from `{handle}` rejected ({reason_code}): {detail}"),
            backends_used: vec![BackendKind::ShigureSolve],
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            vacuously_true_empty_fiber: false,
            missing_slots: Vec::new(),
            next_actions: Vec::new(),
            inputs_doc,
            limit_info: None,
        },
    )?;
    ev.certificates.insert(
        "structural_reuse".to_owned(),
        WireJson::obj([
            ("reused", WireJson::Bool(false)),
            ("source_handle", WireJson::Str(handle.to_owned())),
            ("fallback", WireJson::Str("undetermined".to_owned())),
            ("fallback_reason", WireJson::Str(reason_code.to_owned())),
            ("detail", WireJson::Str(detail)),
        ]),
    );
    if let Some(state_dir) = ctx.state_dir
        && let Some(ev_handle) = env.handle.as_deref()
    {
        let _ = save_evidence_opts(state_dir, ev_handle, &ev, ctx.no_fsync);
    }
    Ok((env, ev))
}

// =========================================================================
// 3. Ariadne 不能証明書（定理 4.7）による許可範囲可否再判定
// =========================================================================

fn reuse_ariadne_impossibility_cert(
    ctx: &CompileCtx<'_>,
    req: &SolveRequest,
    handle: &str,
    stored: &StoredHandle,
    a_obj: &WireJsonObject,
    reuse_w: &WireJson,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    // `--req-dir` は future-req ハンドル専用
    if matches!(req.mode, SolveMode::FutureReq { .. }) {
        return Err(IrError::usage(
            "handle_kind_mismatch",
            format!(
                "`--from {handle}` holds an Ariadne impossibility certificate, not a `--future-req` movable-direction image"
            ),
        ));
    }

    let obj = reuse_w.as_obj("reusable_scope_structure")?;
    let saved_change = obj
        .get("change")
        .and_then(|v| v.as_str("change").ok())
        .ok_or_else(|| IrError::invalid("corrupt_reuse_cert", "missing `change`"))?;
    let saved_snap = obj
        .get("snapshot")
        .and_then(|v| v.as_str("snapshot").ok())
        .ok_or_else(|| IrError::invalid("corrupt_reuse_cert", "missing `snapshot`"))?;
    let saved_domain_str = obj
        .get("domain")
        .and_then(|v| v.as_str("domain").ok())
        .ok_or_else(|| IrError::invalid("corrupt_reuse_cert", "missing `domain`"))?;
    let saved_domain = parse_coeff_domain_tag(saved_domain_str).ok_or_else(|| {
        IrError::invalid(
            "corrupt_reuse_cert",
            format!("invalid domain `{saved_domain_str}`"),
        )
    })?;
    let saved_linear = obj
        .get("linear")
        .and_then(|v| v.as_bool("linear").ok())
        .unwrap_or(false);
    let saved_snap_digest = obj
        .get("snapshot_digest")
        .and_then(|v| v.as_str("snapshot_digest").ok())
        .ok_or_else(|| IrError::invalid("corrupt_reuse_cert", "missing `snapshot_digest`"))?;
    let saved_law_digest = obj
        .get("law_structure_digest")
        .and_then(|v| v.as_str("law_structure_digest").ok())
        .ok_or_else(|| IrError::invalid("corrupt_reuse_cert", "missing `law_structure_digest`"))?;
    let saved_ir_digest = obj
        .get("ir_digest")
        .and_then(|v| v.as_str("ir_digest").ok())
        .ok_or_else(|| IrError::invalid("corrupt_reuse_cert", "missing `ir_digest`"))?;
    let saved_law_mod = obj
        .get("law_module")
        .and_then(|v| match v {
            WireJson::Null => Some(None),
            WireJson::Str(s) => Some(Some(s.as_str())),
            _ => None,
        })
        .ok_or_else(|| IrError::invalid("corrupt_reuse_cert", "invalid `law_module`"))?;
    let candidate_edges: Vec<String> = obj
        .get("candidate_edges")
        .and_then(|v| v.as_arr("candidate_edges").ok())
        .ok_or_else(|| IrError::invalid("corrupt_reuse_cert", "missing `candidate_edges`"))?
        .iter()
        .map(|el| el.as_str("edge").map(ToOwned::to_owned))
        .collect::<IrResult<Vec<_>>>()?;
    let candidate_baselines = obj
        .get("candidate_baselines")
        .and_then(|v| v.as_obj("candidate_baselines").ok())
        .ok_or_else(|| IrError::invalid("corrupt_reuse_cert", "missing `candidate_baselines`"))?;

    // 前提 1: 線形性
    if !saved_linear {
        return handle_precondition_mismatch(
            ctx,
            req,
            handle,
            "non_linear_problem",
            "saved Ariadne certificate is not marked linear".to_owned(),
        );
    }

    // 前提 2: スナップショット名・値一致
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

    // 前提 3: law_module 一致（明示指定時）
    if let Some(lm) = &req.law_module
        && saved_law_mod != Some(lm.as_str())
    {
        return handle_precondition_mismatch(
            ctx,
            req,
            handle,
            "law_module_mismatch",
            format!(
                "`--law-module {lm}` does not match handle law_module `{}`",
                saved_law_mod.unwrap_or("<all>")
            ),
        );
    }

    // 対象 change の決定と構造・線形性・係数域・範囲部分集合検査
    let cand_edge_set: BTreeSet<String> = candidate_edges.iter().cloned().collect();
    let effective_change_name = if req.change.is_empty() {
        saved_change.to_owned()
    } else {
        req.change.clone()
    };

    let queried_scope: BTreeSet<String> = if req.allow_scope.is_some()
        || !req.freeze_slots.is_empty()
    {
        if !req.change.is_empty() {
            let resolved_ch = resolve_change_decl(ctx.ir, &req.change).map_err(eval_err_to_ir)?;
            if resolved_ch.qname != saved_change {
                return handle_precondition_mismatch(
                    ctx,
                    req,
                    handle,
                    "change_mismatch",
                    format!(
                        "`--change {}` differs from handle change `{saved_change}` when using `--allow-scope`/`--freeze`",
                        resolved_ch.qname
                    ),
                );
            }
        }
        if ctx.ir.ir_digest != saved_ir_digest {
            return handle_precondition_mismatch(
                ctx,
                req,
                handle,
                "structure_digest_mismatch",
                format!(
                    "workspace IR digest changed since handle `{handle}`; cannot reuse certificate without re-verifying structure"
                ),
            );
        }
        if let Some(allowed) = &req.allow_scope {
            let mut scope = BTreeSet::new();
            for slot in allowed {
                if !cand_edge_set.contains(slot) {
                    return Err(IrError::usage(
                        "unknown_scope_slot",
                        format!(
                            "`--allow-scope` slot `{slot}` is not in handle candidate edges [{}]",
                            candidate_edges.join(", ")
                        ),
                    ));
                }
                scope.insert(slot.clone());
            }
            scope
        } else {
            let mut frozen = BTreeSet::new();
            for slot in &req.freeze_slots {
                if !cand_edge_set.contains(slot) {
                    return Err(IrError::usage(
                        "unknown_scope_slot",
                        format!(
                            "`--freeze` slot `{slot}` is not in handle candidate edges [{}]",
                            candidate_edges.join(", ")
                        ),
                    ));
                }
                frozen.insert(slot.clone());
            }
            cand_edge_set.difference(&frozen).cloned().collect()
        }
    } else if !req.change.is_empty() {
        let resolved_ch = resolve_change_decl(ctx.ir, &req.change).map_err(eval_err_to_ir)?;
        if resolved_ch.qname == saved_change && ctx.ir.ir_digest == saved_ir_digest {
            cand_edge_set.clone()
        } else {
            let lowered = match lower_solve_problem_in_module(
                ctx.ir,
                &target_snap,
                resolved_ch,
                &req.targets,
                req.law_module.as_deref().or(saved_law_mod),
                &req.bindings,
                ctx.control,
            )? {
                SolveLowerOutcome::Ready(p) => p,
                _ => {
                    return handle_precondition_mismatch(
                        ctx,
                        req,
                        handle,
                        "lowering_not_ready",
                        format!(
                            "change `{}` did not lower cleanly to algebraic system",
                            resolved_ch.qname
                        ),
                    );
                }
            };
            if lowered.domain != saved_domain {
                return handle_precondition_mismatch(
                    ctx,
                    req,
                    handle,
                    "domain_mismatch",
                    format!(
                        "change `{}` domain `{}` differs from handle domain `{saved_domain_str}`",
                        resolved_ch.qname,
                        format_coeff_domain_tag(&lowered.domain)
                    ),
                );
            }
            if !lowered.discrete_params.is_empty()
                || !lowered.inequalities_le_zero.is_empty()
                || !lowered.invertibles.is_empty()
            {
                return handle_precondition_mismatch(
                    ctx,
                    req,
                    handle,
                    "non_linear_or_mixed_constraints",
                    format!(
                        "change `{}` contains discrete, inequality, or invertible constraints outside Ariadne linear reuse scope",
                        resolved_ch.qname
                    ),
                );
            }
            let var_order = VarOrder::new(lowered.search_vars.clone())
                .map_err(|e| IrError::invalid("var_order", e.to_string()))?;
            let bindings = ExprBindings::params_only(&var_order);
            let (is_affine, cur_law_digest, pos_slots_valid) = match &lowered.domain {
                CoeffDomain::Q => {
                    let eqs_q: Result<Vec<Poly<Rat>>, _> = lowered
                        .equalities
                        .iter()
                        .map(|c| Poly::from_expr_q(&c.poly, &bindings))
                        .collect();
                    let Ok(eqs_q) = eqs_q else {
                        return handle_precondition_mismatch(
                            ctx,
                            req,
                            handle,
                            "non_linear_problem",
                            "failed to expand Q polynomials".to_owned(),
                        );
                    };
                    let aff = eqs_q.iter().all(Poly::is_affine);
                    let ld = compute_ariadne_law_structure_digest(
                        ctx.ir,
                        &lowered,
                        resolved_ch,
                        &var_order,
                        &Rat::zero(),
                    )?;
                    let pv = check_positive_slots_subset(
                        &lowered,
                        &var_order,
                        &Rat::zero(),
                        &cand_edge_set,
                        candidate_baselines,
                    );
                    (aff, ld, pv)
                }
                CoeffDomain::Fp(p) => {
                    let Ok(zero_fp) = FpElem::try_zero(p.clone()) else {
                        return handle_precondition_mismatch(
                            ctx,
                            req,
                            handle,
                            "domain_mismatch",
                            "invalid Fp modulus".to_owned(),
                        );
                    };
                    let eqs_fp: Result<Vec<Poly<FpElem>>, _> = lowered
                        .equalities
                        .iter()
                        .map(|c| Poly::from_expr_fp(&c.poly, &bindings, p))
                        .collect();
                    let Ok(eqs_fp) = eqs_fp else {
                        return handle_precondition_mismatch(
                            ctx,
                            req,
                            handle,
                            "non_linear_problem",
                            "failed to expand Fp polynomials".to_owned(),
                        );
                    };
                    let aff = eqs_fp.iter().all(Poly::is_affine);
                    let ld = compute_ariadne_law_structure_digest(
                        ctx.ir,
                        &lowered,
                        resolved_ch,
                        &var_order,
                        &zero_fp,
                    )?;
                    let pv = check_positive_slots_subset(
                        &lowered,
                        &var_order,
                        &zero_fp,
                        &cand_edge_set,
                        candidate_baselines,
                    );
                    (aff, ld, pv)
                }
                CoeffDomain::Z => {
                    return handle_precondition_mismatch(
                        ctx,
                        req,
                        handle,
                        "domain_mismatch",
                        "integer domain Z is outside Ariadne field reuse".to_owned(),
                    );
                }
            };
            if !is_affine {
                return handle_precondition_mismatch(
                    ctx,
                    req,
                    handle,
                    "non_linear_problem",
                    format!(
                        "change `{}` has non-linear equations; cannot reuse linear Ariadne certificate",
                        resolved_ch.qname
                    ),
                );
            }
            if cur_law_digest != saved_law_digest {
                return handle_precondition_mismatch(
                    ctx,
                    req,
                    handle,
                    "structure_mismatch",
                    format!(
                        "change `{}` law/goal/zero-cost-allow structure differs from handle `{handle}`",
                        resolved_ch.qname
                    ),
                );
            }
            match pos_slots_valid {
                Ok(sub_scope) => sub_scope,
                Err(reason) => {
                    return handle_precondition_mismatch(
                        ctx,
                        req,
                        handle,
                        "scope_not_subset",
                        reason,
                    );
                }
            }
        }
    } else {
        if ctx.ir.ir_digest != saved_ir_digest {
            return handle_precondition_mismatch(
                ctx,
                req,
                handle,
                "structure_digest_mismatch",
                format!("workspace IR digest changed since handle `{handle}`"),
            );
        }
        cand_edge_set.clone()
    };

    // 定理 4.7 / AAT 定理 11.8 の双対判定（不能ハイパー辺ヒット検査 + 極小範囲包含検査の二重独立検証）
    let globally_infeasible = a_obj
        .get("globally_infeasible")
        .and_then(|v| v.as_bool("globally_infeasible").ok())
        .unwrap_or(false);
    let cert_verified = a_obj
        .get("verified")
        .and_then(|v| v.as_bool("verified").ok())
        .unwrap_or(false);
    if !cert_verified {
        return handle_precondition_mismatch(
            ctx,
            req,
            handle,
            "unverified_source_certificate",
            format!("Ariadne certificate in handle `{handle}` is not marked verified"),
        );
    }

    let minimal_scopes: Vec<Vec<String>> = a_obj
        .get("minimal_scopes")
        .and_then(|v| v.as_arr("minimal_scopes").ok())
        .ok_or_else(|| IrError::invalid("corrupt_reuse_cert", "missing `minimal_scopes`"))?
        .iter()
        .map(|row| {
            row.as_arr("scope")?
                .iter()
                .map(|el| el.as_str("edge").map(ToOwned::to_owned))
                .collect::<IrResult<Vec<_>>>()
        })
        .collect::<IrResult<Vec<_>>>()?;

    let obstructions: Vec<Vec<String>> = a_obj
        .get("obstruction_hyperedges")
        .and_then(|v| v.as_arr("obstruction_hyperedges").ok())
        .ok_or_else(|| IrError::invalid("corrupt_reuse_cert", "missing `obstruction_hyperedges`"))?
        .iter()
        .map(|ob| {
            let oo = ob.as_obj("obstruction")?;
            if !oo
                .get("verified")
                .and_then(|v| v.as_bool("verified").ok())
                .unwrap_or(false)
            {
                return Err(IrError::invalid(
                    "unverified_obstruction",
                    "obstruction hyperedge is not verified",
                ));
            }
            oo.get("support_edges")
                .ok_or_else(|| IrError::invalid("corrupt_reuse_cert", "missing `support_edges`"))?
                .as_arr("support_edges")?
                .iter()
                .map(|el| el.as_str("edge").map(ToOwned::to_owned))
                .collect::<IrResult<Vec<_>>>()
        })
        .collect::<IrResult<Vec<_>>>()?;

    let blocking_obstructions: Vec<Vec<String>> = obstructions
        .iter()
        .filter(|ob| !ob.iter().any(|e| queried_scope.contains(e)))
        .cloned()
        .collect();
    let matching_minimal_scopes: Vec<Vec<String>> = minimal_scopes
        .iter()
        .filter(|m| m.iter().all(|e| queried_scope.contains(e)))
        .cloned()
        .collect();

    let hitting_ok = !globally_infeasible && blocking_obstructions.is_empty();
    let containment_ok = !globally_infeasible && !matching_minimal_scopes.is_empty();
    if hitting_ok != containment_ok {
        return handle_precondition_mismatch(
            ctx,
            req,
            handle,
            "dual_certificate_inconsistent",
            format!(
                "Theorem 4.7 cross-check failed on handle `{handle}`: hitting_ok={hitting_ok} != containment_ok={containment_ok}"
            ),
        );
    }

    let queried_scope_vec: Vec<String> = queried_scope.iter().cloned().collect();
    let canon = req.canonical_args(&target_snap, &effective_change_name);
    let inputs_doc = WireJson::obj([
        ("from_handle", WireJson::Str(handle.to_owned())),
        ("change", WireJson::Str(effective_change_name.clone())),
        ("snapshot", WireJson::Str(target_snap.clone())),
        (
            "queried_scope",
            WireJson::Arr(
                queried_scope_vec
                    .iter()
                    .cloned()
                    .map(WireJson::Str)
                    .collect(),
            ),
        ),
    ]);

    let reuse_cert = WireJson::obj([
        ("reused", WireJson::Bool(true)),
        (
            "kind",
            WireJson::Str("ariadne_impossibility_cert".to_owned()),
        ),
        (
            "theorem",
            WireJson::Str("SHIGURE_Thm_4.7_AAT_Thm_11.8".to_owned()),
        ),
        ("source_handle", WireJson::Str(handle.to_owned())),
        ("domain", WireJson::Str(saved_domain_str.to_owned())),
        (
            "queried_scope",
            WireJson::Arr(
                queried_scope_vec
                    .iter()
                    .cloned()
                    .map(WireJson::Str)
                    .collect(),
            ),
        ),
        ("feasible", WireJson::Bool(hitting_ok)),
        ("hitting_check", WireJson::Bool(hitting_ok)),
        ("containment_check", WireJson::Bool(containment_ok)),
        (
            "obstruction_count",
            WireJson::Nat(obstructions.len() as u64),
        ),
        (
            "matching_minimal_scopes",
            WireJson::Arr(
                matching_minimal_scopes
                    .iter()
                    .map(|m| WireJson::Arr(m.iter().cloned().map(WireJson::Str).collect()))
                    .collect(),
            ),
        ),
        (
            "blocking_obstructions",
            WireJson::Arr(
                blocking_obstructions
                    .iter()
                    .map(|b| WireJson::Arr(b.iter().cloned().map(WireJson::Str).collect()))
                    .collect(),
            ),
        ),
    ]);

    let mut certs = BTreeMap::new();
    certs.insert("structural_reuse".to_owned(), reuse_cert.clone());

    if hitting_ok {
        let mut cands = Vec::new();
        for cand in &stored.envelope.candidates {
            if let Ok(co) = cand.payload.as_obj("cand")
                && let Some(edges_w) = co.get("edges")
                && let Ok(earr) = edges_w.as_arr("edges")
            {
                let fits = earr
                    .iter()
                    .all(|e| e.as_str("edge").is_ok_and(|s| queried_scope.contains(s)));
                if fits {
                    let mut c = cand.clone();
                    c.index = cands.len();
                    cands.push(c);
                }
            }
        }
        finalize_compute_outcome(
            ctx,
            None,
            ComputeOutcomeArgs {
                command: "solve",
                canonical_args: &canon,
                verdict: Verdict::Established,
                interrupt_kind: None,
                summary: format!(
                    "{effective_change_name}: scope [{}] is feasible via reused Ariadne certificate `{handle}` ({} matching minimal scope(s))",
                    queried_scope_vec.join(", "),
                    matching_minimal_scopes.len()
                ),
                findings: Vec::new(),
                candidates: cands,
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                backends_used: vec![BackendKind::ShigureSolve, BackendKind::Preservation],
                applicability_satisfied: true,
                bounded: false,
                vacuously_true_empty_fiber: false,
                reevaluation_verified: true,
                caveat: format!(
                    "reused verified Ariadne impossibility certificate from `{handle}` (Theorem 4.7 hitting & containment checks agreed)"
                ),
                applicability_checks: vec![ApplicabilityCheck {
                    name: "ariadne_certificate_reuse".to_owned(),
                    passed: true,
                    detail: format!(
                        "snapshot/law/domain/linearity verified; {} obstruction(s) hit by scope",
                        obstructions.len()
                    ),
                }],
                certificates: certs,
                reevaluation_doc: WireJson::obj([
                    ("checked", WireJson::Bool(true)),
                    ("reused_from", WireJson::Str(handle.to_owned())),
                ]),
                inputs_doc,
            },
        )
    } else {
        let blocking_desc: Vec<String> = blocking_obstructions
            .iter()
            .map(|b| format!("{{{}}}", b.join(", ")))
            .collect();
        let detail_msg = if globally_infeasible {
            format!(
                "scope [{}] is infeasible because source Ariadne certificate `{handle}` is globally infeasible",
                queried_scope_vec.join(", ")
            )
        } else {
            format!(
                "scope [{}] misses {} unfreezable obstruction tuple(s): {}",
                queried_scope_vec.join(", "),
                blocking_obstructions.len(),
                blocking_desc.join(", ")
            )
        };
        let finding = Finding {
            id: "f_ariadne_reuse_infeasible".to_owned(),
            kind: FindingKind::Obstruction,
            severity: Severity::Blocking,
            code: FindingCode::Domain(archsig_ir::DomainFindingCode::ClosedScopeRepairImpossible),
            title: format!(
                "許可範囲 [{}] では修復不能（不能ハイパー辺 {} 件を未ヒット）",
                queried_scope_vec.join(", "),
                blocking_obstructions.len()
            ),
            detail: WireJson::obj([
                ("detail", WireJson::Str(detail_msg.clone())),
                ("certificate", reuse_cert),
            ]),
            locations: Vec::new(),
        };
        finalize_compute_outcome(
            ctx,
            None,
            ComputeOutcomeArgs {
                command: "solve",
                canonical_args: &canon,
                verdict: Verdict::Refuted,
                interrupt_kind: None,
                summary: format!("{effective_change_name}: {detail_msg}"),
                findings: vec![finding],
                candidates: Vec::new(),
                missing_slots: Vec::new(),
                next_actions: vec![NextAction::AskHuman {
                    gate: HumanGate::ReviewConstraintsOrScope,
                    options: blocking_obstructions
                        .iter()
                        .flatten()
                        .cloned()
                        .collect::<BTreeSet<_>>()
                        .into_iter()
                        .map(|e| format!("unfreeze:{e}"))
                        .collect(),
                    reason: "unfreeze at least one edge from each blocking obstruction tuple"
                        .to_owned(),
                }],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                backends_used: vec![BackendKind::ShigureSolve, BackendKind::Preservation],
                applicability_satisfied: true,
                bounded: false,
                vacuously_true_empty_fiber: false,
                reevaluation_verified: true,
                caveat: format!(
                    "reused verified Ariadne impossibility certificate from `{handle}` (Theorem 4.7 hitting & containment checks agreed)"
                ),
                applicability_checks: vec![ApplicabilityCheck {
                    name: "ariadne_certificate_reuse".to_owned(),
                    passed: true,
                    detail: format!(
                        "snapshot/law/domain/linearity verified; {} blocking obstruction(s) found",
                        blocking_obstructions.len()
                    ),
                }],
                certificates: certs,
                reevaluation_doc: WireJson::obj([
                    ("checked", WireJson::Bool(true)),
                    ("reused_from", WireJson::Str(handle.to_owned())),
                ]),
                inputs_doc,
            },
        )
    }
}

fn check_positive_slots_subset<C: AriadneCoeff>(
    prob: &LoweredSolveProblem,
    var_order: &VarOrder,
    zero: &C,
    base_candidates: &BTreeSet<String>,
    base_baselines: &WireJsonObject,
) -> Result<BTreeSet<String>, String> {
    let mut sub = BTreeSet::new();
    let mut used_vars = BTreeSet::new();
    for slot in &prob.allow_slots {
        if slot.cost.num().sign() != num_bigint::Sign::Plus {
            continue;
        }
        let label = format!("{}.{}", slot.subject_id, slot.field_name);
        if !base_candidates.contains(&label) {
            return Err(format!(
                "positive-cost allow slot `{label}` is not in source handle candidate edges"
            ));
        }
        let tag = canonical_allow_post_tag(slot, var_order, zero);
        if tag.as_deref() != Some("surjective_affine_1var") {
            return Err(format!(
                "positive-cost allow slot `{label}` does not have a 1-variable invertible affine post expression"
            ));
        }
        let vars = collect_poly_vars(&slot.post_poly);
        if let Some(vn) = vars.iter().next()
            && !used_vars.insert(vn.clone())
        {
            return Err(format!(
                "parameter `{vn}` is shared across multiple positive-cost allow slots"
            ));
        }
        let Some(base_val) = slot.baseline.as_ref() else {
            return Err(format!(
                "positive-cost allow slot `{label}` is missing baseline value"
            ));
        };
        if scalar_from_typed_ir_value(base_val, &slot.field_ty, &prob.domain).is_none() {
            return Err(format!(
                "positive-cost allow slot `{label}` baseline does not match domain"
            ));
        }
        let cur_base_w = encode_ir_value(base_val);
        if base_baselines.get(&label) != Some(&cur_base_w) {
            return Err(format!(
                "positive-cost allow slot `{label}` baseline differs from source handle"
            ));
        }
        sub.insert(label);
    }
    Ok(sub)
}

// =========================================================================
// 4. Future-Req 可動方向の像（命題 4.9）による `--req-dir` 再判定
// =========================================================================

fn reuse_future_req_movable_image(
    ctx: &CompileCtx<'_>,
    req: &SolveRequest,
    handle: &str,
    reuse_w: &WireJson,
    freq_w: &WireJson,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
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

    // 1. 線形性前提検査（非線形なら暗黙流用せずフォールバック / fail-closed）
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

    // 3. change / future_req / law_module / compare_laws / law_structure_digest 一致検査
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

    // Law 構造ダイジェスト再計算・照合
    let comp_mods: BTreeSet<&str> = saved_compare_laws.iter().map(String::as_str).collect();
    let comp_invs: Vec<(String, Vec<&IrInvariant>)> = saved_compare_laws
        .iter()
        .map(|m| {
            let invs = ctx
                .ir
                .constraint_system
                .invariants
                .values()
                .filter(|i| i.module == *m)
                .collect();
            (m.clone(), invs)
        })
        .collect();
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

    let cur_law_digest = compute_future_req_law_structure_digest(
        resolved_ch,
        resolved_freq,
        &base_invs,
        &comp_invs,
        &saved_domain,
    );
    if cur_law_digest != saved_law_digest {
        return handle_precondition_mismatch(
            ctx,
            req,
            handle,
            "structure_mismatch",
            format!("law or change clauses changed since handle `{handle}`"),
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

    // 任意の `--allow-scope` / `--freeze` による内部変数列部分集合の解決
    let allowed_int_indices: Vec<usize> =
        resolve_allowed_internal_vars(req, &internal_vars, r_obj.get("internal_var_slots"))?;
    let full_scope = allowed_int_indices.len() == internal_vars.len();

    let cands_arr = f_obj
        .get("candidates")
        .and_then(|v| v.as_arr("candidates").ok())
        .ok_or_else(|| IrError::invalid("corrupt_reuse_cert", "missing `future_req.candidates`"))?;

    let eval_res = match &saved_domain {
        CoeffDomain::Q => eval_future_req_reuse_over_field(
            cands_arr,
            &req_vars,
            &internal_vars,
            &req_dirs_map,
            &allowed_int_indices,
            full_scope,
            &Rat::zero(),
            parse_rat_scalar,
        )?,
        CoeffDomain::Fp(p) => {
            let zero_fp = FpElem::try_zero(p.clone())
                .map_err(|e| IrError::invalid("corrupt_reuse_cert", e.to_string()))?;
            let p_cl = p.clone();
            eval_future_req_reuse_over_field(
                cands_arr,
                &req_vars,
                &internal_vars,
                &req_dirs_map,
                &allowed_int_indices,
                full_scope,
                &zero_fp,
                move |raw| parse_fp_scalar(raw, &p_cl),
            )?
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
            reevaluation_verified: eval_res.all_verified,
            caveat: format!(
                "reused verified movable-direction image & cokernel basis from `{handle}` (Proposition 4.9) with independent linear verification"
            ),
            applicability_checks: vec![ApplicabilityCheck {
                name: "future_req_movable_image_reuse".to_owned(),
                passed: eval_res.all_verified,
                detail: format!(
                    "snapshot/law/domain/linearity verified; {} internal var(s) active",
                    allowed_names.len()
                ),
            }],
            certificates: certs,
            reevaluation_doc: WireJson::obj([
                ("checked", WireJson::Bool(true)),
                ("matched", WireJson::Bool(eval_res.all_verified)),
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
) -> IrResult<Vec<usize>> {
    if req.allow_scope.is_none() && req.freeze_slots.is_empty() {
        return Ok((0..internal_vars.len()).collect());
    }
    let mut alias_to_idx: BTreeMap<String, usize> = BTreeMap::new();
    for (i, iv) in internal_vars.iter().enumerate() {
        alias_to_idx.insert(iv.clone(), i);
    }
    if let Some(w) = var_slots_w
        && let Ok(obj) = w.as_obj("internal_var_slots")
    {
        for (iv, arr_w) in obj {
            if let Some(i) = internal_vars.iter().position(|x| x == iv)
                && let Ok(arr) = arr_w.as_arr("slots")
            {
                for s in arr {
                    if let Ok(slot_name) = s.as_str("slot") {
                        alias_to_idx.insert(slot_name.to_owned(), i);
                    }
                }
            }
        }
    }
    if let Some(allowed) = &req.allow_scope {
        let mut idxs = BTreeSet::new();
        for tok in allowed {
            let Some(&i) = alias_to_idx.get(tok) else {
                return Err(IrError::usage(
                    "unknown_scope_slot",
                    format!(
                        "`--allow-scope` entry `{tok}` does not match any internal variable [{}]",
                        internal_vars.join(", ")
                    ),
                ));
            };
            idxs.insert(i);
        }
        return Ok(idxs.into_iter().collect());
    }
    let mut frozen = BTreeSet::new();
    for tok in &req.freeze_slots {
        let Some(&i) = alias_to_idx.get(tok) else {
            return Err(IrError::usage(
                "unknown_scope_slot",
                format!(
                    "`--freeze` entry `{tok}` does not match any internal variable [{}]",
                    internal_vars.join(", ")
                ),
            ));
        };
        frozen.insert(i);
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

fn parse_rat_scalar(raw: &str) -> IrResult<Rat> {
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

fn parse_fp_scalar(raw: &str, p: &BigUint) -> IrResult<FpElem> {
    let n = BigInt::from_str(raw.trim()).map_err(|_| {
        IrError::usage(
            "invalid_req_dir_value",
            format!("invalid Fp scalar `{raw}`"),
        )
    })?;
    let zero = FpElem::try_zero(p.clone())
        .map_err(|e| IrError::invalid("invalid_modulus", e.to_string()))?;
    Ok(zero.with_same_modulus(n))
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

#[allow(clippy::too_many_arguments)]
fn eval_future_req_reuse_over_field<C, F>(
    cands_arr: &[WireJson],
    req_vars: &[String],
    internal_vars: &[String],
    req_dirs_map: &BTreeMap<String, String>,
    allowed_int_indices: &[usize],
    full_scope: bool,
    zero_c: &C,
    parse_scalar: F,
) -> IrResult<FutureReqReuseEval>
where
    C: archsig_shigure::algebra::syzygy::FieldCoeff,
    F: Fn(&str) -> IrResult<C>,
{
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
        let smooth_chart_exists = co
            .get("smooth_chart_exists")
            .and_then(|v| v.as_bool("smooth_chart_exists").ok())
            .unwrap_or(false);
        let nonzero_minors_cnt = co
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
            let kdim = match solve_affine_field(&j_z_eff, &zero_r, n_eff, zero_c)
                .map_err(|e| IrError::invalid("reuse_lin_alg", e.to_string()))?
            {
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
                        ("verified", WireJson::Bool(cert_ok)),
                    ]));
                    continue;
                }

                let sol = solve_affine_field(&j_z_eff, &neg_jt_tau, n_eff, zero_c)
                    .map_err(|e| IrError::invalid("reuse_lin_alg", e.to_string()))?;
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
                                "solution_u",
                                WireJson::Arr(
                                    particular
                                        .iter()
                                        .map(|x| WireJson::Str(x.to_string()))
                                        .collect(),
                                ),
                            ),
                            ("verified", WireJson::Bool(lift_ok)),
                        ]));
                    }
                    AffineSolutionField::Inconsistent {
                        certificate,
                        verified,
                    } => {
                        let mut pair = zero_c.zero_like();
                        for (c, v) in certificate.iter().zip(&jt_tau) {
                            pair = pair.add_ref(&c.mul_ref(v));
                        }
                        let norm_cert: Vec<C> = if let Some(inv) = pair.coeff_inv() {
                            certificate.iter().map(|c| c.mul_ref(&inv)).collect()
                        } else {
                            certificate
                        };
                        let cert_ok =
                            verified && verify_coker_cert(&norm_cert, &j_z_eff, &jt_tau, zero_c);
                        if !cert_ok {
                            all_verified = false;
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
                                    norm_cert
                                        .iter()
                                        .map(|x| WireJson::Str(x.to_string()))
                                        .collect(),
                                ),
                            ),
                            ("verified", WireJson::Bool(cert_ok)),
                        ]));
                    }
                }
            }
        }

        if !cand_all_lift {
            all_liftable = false;
        }
        let cand_wire = WireJson::obj([
            ("id", WireJson::Str(cid.clone())),
            ("base_point_valid", WireJson::Bool(base_point_valid)),
            ("rank_jz", WireJson::Nat(rank_eff as u64)),
            ("torsor_dim", WireJson::Nat(torsor_eff as u64)),
            ("coker_jz_dim", WireJson::Nat(coker_eff as u64)),
            (
                "smooth_chart_exists",
                WireJson::Bool(full_scope && smooth_chart_exists),
            ),
            (
                "nonzero_minors",
                WireJson::Nat(if full_scope {
                    nonzero_minors_cnt as u64
                } else {
                    0
                }),
            ),
        ]);
        candidates.push(CandidateEntry {
            index: ci,
            kind: "future_req_candidate".to_owned(),
            label: format!("{cid} (coker_dim={coker_eff}, liftable={cand_all_lift}, reused=true)"),
            cost: None,
            payload: cand_wire.clone(),
        });
        if !cand_all_lift {
            findings.push(Finding {
                id: format!("f_freq_reuse_obs_{ci}"),
                kind: FindingKind::Obstruction,
                severity: Severity::Blocking,
                code: FindingCode::Domain(archsig_ir::DomainFindingCode::FutureReqLiftObstructed),
                title: format!(
                    "将来要求 1 次持ち上げ障害（構造再利用: candidate={cid}, coker(J_z) 次元={coker_eff}）"
                ),
                detail: cand_wire,
                locations: Vec::new(),
            });
        }
        candidate_details.push(WireJson::obj([
            ("id", WireJson::Str(cid)),
            ("base_point_valid", WireJson::Bool(base_point_valid)),
            ("rank_jz", WireJson::Nat(rank_eff as u64)),
            ("torsor_dim", WireJson::Nat(torsor_eff as u64)),
            ("coker_jz_dim", WireJson::Nat(coker_eff as u64)),
            ("requirement_lifts", WireJson::Arr(req_lift_wires)),
        ]));
    }

    Ok(FutureReqReuseEval {
        all_liftable,
        all_verified,
        candidates,
        findings,
        candidate_details,
    })
}

fn verify_coker_cert<C: RingCoeff>(cert: &[C], j_z: &[Vec<C>], jt_tau: &[C], zero: &C) -> bool {
    if cert.len() != j_z.len() || cert.len() != jt_tau.len() {
        return false;
    }
    let mut pair = zero.zero_like();
    for (c, v) in cert.iter().zip(jt_tau) {
        pair = pair.add_ref(&c.mul_ref(v));
    }
    if pair != zero.one_like() {
        return false;
    }
    let n_cols = j_z.first().map_or(0, Vec::len);
    for col in 0..n_cols {
        let mut acc = zero.zero_like();
        for (c, row) in cert.iter().zip(j_z) {
            acc = acc.add_ref(&c.mul_ref(&row[col]));
        }
        if !acc.coeff_is_zero() {
            return false;
        }
    }
    true
}

fn verify_lift_solution<C: RingCoeff>(j_z: &[Vec<C>], u: &[C], jt_tau: &[C]) -> bool {
    if j_z.len() != jt_tau.len() {
        return false;
    }
    for (row, v) in j_z.iter().zip(jt_tau) {
        if row.len() != u.len() {
            return false;
        }
        let mut acc = v.clone();
        for (a, ui) in row.iter().zip(u) {
            acc = acc.add_ref(&a.mul_ref(ui));
        }
        if !acc.coeff_is_zero() {
            return false;
        }
    }
    true
}
