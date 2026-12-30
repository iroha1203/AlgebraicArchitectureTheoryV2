//! Ariadne 不能証明書（定理 4.7 / AAT 定理 11.8）の再利用実装。
//!
//! - 全 `allow` 間のパラメータ共有禁止・`goal` でのスカラー引数参照検知・`view` 本体・`ch.when_expr`・
//!   `targets`・`bindings` の厳密照合により偽再利用を防止する。
//! - 保存済み検証済み極小範囲証人 `minimal_scope_witnesses` を用いることで、非 `--optimize scope`
//!   ハンドルでも候補を欠落させず、`--change <SubsetChange>` 指定時は対象 `change` のパラメータ空間へ
//!   逆写像＋独立再評価（`restore_and_reeval_candidate`）した正当な候補のみを出力する。

use super::{
    ReuseCertHeader, ReuseMismatch, compute_snapshot_digest, encode_inv_for_digest,
    encode_req_bindings_wire, encode_views_wire, format_coeff_domain_tag,
    handle_precondition_mismatch, req_arr, req_obj, req_str, req_str_vec, resolve_change_in_mod,
    verify_reuse_bindings, verify_reuse_law_module, verify_reuse_snapshot,
};
use crate::poly_lower::scalar_from_typed_ir_value;
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, finalize_compute_outcome, handle_eval_err_or_undet,
    run_shigure_guarded,
};
use crate::solve::ariadne_cache::AriadneCoeff;
use crate::solve::ariadne_solve::PreparedAriadne;
use crate::solve::lower::{
    LoweredSolveProblem, SolveLowerOutcome, lower_solve_problem_in_module, resolve_active_targets,
};
use crate::solve::restore::restore_and_reeval_candidate;
use crate::solve::{SolveMode, SolveRequest};
use archsig_common::canonical::sha256_digest;
use archsig_ir::{
    ApplicabilityCheck, BackendKind, CandidateEntry, EvidenceDoc, Finding, FindingCode,
    FindingKind, HumanGate, IrChange, IrChangeClause, IrError, IrResult, NextAction,
    ProofScopeKind, ResponseEnvelope, Severity, UnifiedIr, Verdict, WireJson, WireJsonExt,
    WireJsonObject, encode_ir_value, format_typed_expr,
};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::algebra::poly::{ExprBindings, Poly, VarOrder};
use archsig_shigure::algebra::scalar::{FpElem, Rat};
use archsig_shigure::ir::term::{CoeffDomain, ScalarLit};
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};
use std::str::FromStr;

/// `build_ariadne_reusable_structure` の引数構造体。
pub(crate) struct AriadneReuseBuildArgs<'a, C: AriadneCoeff> {
    pub(crate) ctx: &'a CompileCtx<'a>,
    pub(crate) prob: &'a LoweredSolveProblem,
    pub(crate) prep: &'a PreparedAriadne<C>,
    pub(crate) req: &'a SolveRequest,
    pub(crate) var_order: &'a VarOrder,
    pub(crate) zero: &'a C,
    pub(crate) minimal_scope_witnesses: &'a [WireJson],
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

/// `ch.clauses` 内の `goal` 式が `ch` のスカラー引数を直接参照しているかを判定する。
fn change_goals_reference_scalar_params(ch: &IrChange) -> bool {
    let scalar_params: BTreeSet<&str> = ch
        .params
        .iter()
        .filter(|(_, ty)| matches!(ty, ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_)))
        .map(|(n, _)| n.as_str())
        .collect();
    if scalar_params.is_empty() {
        return false;
    }
    let mut found = false;
    for cl in &ch.clauses {
        if let IrChangeClause::Goal(e) = cl {
            archsig_ir::visit_typed_expr(e, &mut |n| {
                if let archsig_ir::TypedExprKind::Var(v) = &n.kind
                    && scalar_params.contains(v.as_str())
                {
                    found = true;
                }
            });
        }
    }
    found
}

/// 全 `allow` 句（ゼロコスト・正コスト双方）で参照される変数が互いに素（共有なし）か検査する。
fn all_allow_vars_disjoint(prob: &LoweredSolveProblem) -> Result<(), String> {
    let mut seen: BTreeMap<String, String> = BTreeMap::new();
    for slot in &prob.allow_slots {
        let label = format!("{}.{}", slot.subject_id, slot.field_name);
        for vn in collect_poly_vars(&slot.post_poly) {
            if let Some(prev) = seen.insert(vn.clone(), label.clone()) {
                return Err(format!(
                    "parameter `{vn}` is shared across allow slots `{prev}` and `{label}`"
                ));
            }
        }
    }
    Ok(())
}

/// 単一変数の可逆アフィン式か（または定数・非線形式か）を正規タグ化する。
/// `allow_reparam == false`（`goal` がスカラー引数を直接参照する場合）は正確な式表現を保持する。
fn canonical_allow_post_tag<C: AriadneCoeff>(
    slot: &crate::solve::lower::AllowSlotMeta,
    var_order: &VarOrder,
    zero: &C,
    allow_reparam: bool,
) -> Option<String> {
    let vars = collect_poly_vars(&slot.post_poly);
    let poly = zero
        .poly_from_expr(&slot.post_poly, &ExprBindings::params_only(var_order))
        .ok()?;
    if vars.is_empty() {
        let (_, neg_c) = poly.try_affine_row(var_order.len())?;
        return Some(format!("const:{}", neg_c.neg_ref().encode_scalar()));
    }
    if allow_reparam && vars.len() == 1 && poly.is_affine() {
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
/// `view` 本体、`ch.when_expr`、全対象不変条件の本体・`entity_params`・`when`・`role`、`fixed_decls`、`explicit_bindings` を含む。
fn compute_ariadne_law_structure_digest<C: AriadneCoeff>(
    ir: &UnifiedIr,
    prob: &LoweredSolveProblem,
    ch: &IrChange,
    var_order: &VarOrder,
    zero: &C,
    allow_reparam: bool,
) -> IrResult<String> {
    let mut inv_entries = Vec::new();
    let mut sorted_targets = prob.active_targets.clone();
    sorted_targets.sort();
    sorted_targets.dedup();
    for tq in &sorted_targets {
        if let Some(inv) = ir.constraint_system.invariants.get(tq) {
            inv_entries.push(encode_inv_for_digest(inv));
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
            let tag = canonical_allow_post_tag(s, var_order, zero, allow_reparam)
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
        ("views", encode_views_wire(ir)),
        (
            "change_when",
            ch.when_expr
                .as_ref()
                .map_or(WireJson::Null, |w| WireJson::Str(format_typed_expr(w))),
        ),
        (
            "goals",
            WireJson::Arr(goals.into_iter().map(WireJson::Str).collect()),
        ),
        ("allow_reparam", WireJson::Bool(allow_reparam)),
        (
            "fixed_decls",
            WireJson::Arr(fixed_decls.into_iter().map(WireJson::Str).collect()),
        ),
        (
            "bindings",
            encode_req_bindings_wire(&prob.explicit_bindings),
        ),
        ("zero_cost_slots", WireJson::Arr(zero_slots)),
    ]);
    Ok(sha256_digest(wire.to_canonical_json_line().as_bytes()))
}

/// `certificates["ariadne"]["reusable_scope_structure"]` メタデータを生成する。
pub(crate) fn build_ariadne_reusable_structure<C: AriadneCoeff>(
    args: AriadneReuseBuildArgs<'_, C>,
) -> Option<WireJson> {
    let AriadneReuseBuildArgs {
        ctx,
        prob,
        prep,
        req,
        var_order,
        zero,
        minimal_scope_witnesses,
    } = args;
    let ch = ctx.ir.change_model.changes.get(&prob.change_qname)?;
    let snap_digest = compute_snapshot_digest(ctx.ir, &prob.snapshot_id).ok()?;
    let goal_refs_scalar = change_goals_reference_scalar_params(ch);
    let allow_reparam = !goal_refs_scalar;
    let allow_disjoint = all_allow_vars_disjoint(prob).is_ok();
    let law_digest =
        compute_ariadne_law_structure_digest(ctx.ir, prob, ch, var_order, zero, allow_reparam)
            .ok()?;

    let mut zero_slots: Vec<String> = prob
        .allow_slots
        .iter()
        .filter(|s| s.cost.num().sign() == num_bigint::Sign::NoSign)
        .map(|s| format!("{}.{}", s.subject_id, s.field_name))
        .collect();
    zero_slots.sort();
    zero_slots.dedup();

    let mut cand_baselines = Vec::new();
    let mut cand_post_exprs = Vec::new();
    for slot in &prob.allow_slots {
        if slot.cost.num().sign() == num_bigint::Sign::Plus {
            let label = format!("{}.{}", slot.subject_id, slot.field_name);
            let base_w = slot
                .baseline
                .as_ref()
                .map(encode_ir_value)
                .unwrap_or(WireJson::Null);
            cand_baselines.push((label.clone(), base_w));
            cand_post_exprs.push((label, WireJson::Str(format!("{:?}", slot.post_poly))));
        }
    }

    let mut sorted_targets = prob.active_targets.clone();
    sorted_targets.sort();
    sorted_targets.dedup();

    Some(WireJson::obj([
        ("version", WireJson::Nat(2)),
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
        ("allow_vars_disjoint", WireJson::Bool(allow_disjoint)),
        ("goal_refs_scalar_param", WireJson::Bool(goal_refs_scalar)),
        (
            "targets",
            WireJson::Arr(sorted_targets.into_iter().map(WireJson::Str).collect()),
        ),
        (
            "bindings",
            encode_req_bindings_wire(&prob.explicit_bindings),
        ),
        ("req_bindings", encode_req_bindings_wire(&req.bindings)),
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
        ("candidate_post_exprs", WireJson::obj(cand_post_exprs)),
        (
            "zero_cost_slots",
            WireJson::Arr(zero_slots.into_iter().map(WireJson::Str).collect()),
        ),
        (
            "minimal_scope_witnesses",
            WireJson::Arr(minimal_scope_witnesses.to_vec()),
        ),
        ("snapshot_digest", WireJson::Str(snap_digest)),
        ("law_structure_digest", WireJson::Str(law_digest)),
        ("ir_digest", WireJson::Str(ctx.ir.ir_digest.clone())),
    ]))
}

struct ParsedAriadneCert<'a> {
    header: ReuseCertHeader<'a>,
    allow_vars_disjoint: bool,
    goal_refs_scalar: bool,
    ir_digest: &'a str,
    targets: Vec<String>,
    candidate_edges: Vec<String>,
    candidate_baselines: &'a WireJsonObject,
    candidate_post_exprs: &'a WireJsonObject,
    minimal_scope_witnesses: &'a [WireJson],
}

impl<'a> ParsedAriadneCert<'a> {
    fn parse(reuse_w: &'a WireJson) -> IrResult<Self> {
        let obj = reuse_w.as_obj("reusable_scope_structure")?;
        let header = ReuseCertHeader::parse(obj)?;
        let allow_vars_disjoint = obj
            .get("allow_vars_disjoint")
            .and_then(|v| v.as_bool("allow_vars_disjoint").ok())
            .unwrap_or(false);
        let goal_refs_scalar = obj
            .get("goal_refs_scalar_param")
            .and_then(|v| v.as_bool("goal_refs_scalar_param").ok())
            .unwrap_or(true);
        let ir_digest = req_str(obj, "ir_digest")?;
        let targets = req_str_vec(obj, "targets", "target")?;
        let candidate_edges = req_str_vec(obj, "candidate_edges", "edge")?;
        let candidate_baselines = req_obj(obj, "candidate_baselines")?;
        let candidate_post_exprs = req_obj(obj, "candidate_post_exprs")?;
        let minimal_scope_witnesses = req_arr(obj, "minimal_scope_witnesses")?;
        Ok(Self {
            header,
            allow_vars_disjoint,
            goal_refs_scalar,
            ir_digest,
            targets,
            candidate_edges,
            candidate_baselines,
            candidate_post_exprs,
            minimal_scope_witnesses,
        })
    }
}

fn validate_ariadne_reuse_mode(mode: &SolveMode, handle: &str) -> IrResult<()> {
    match mode {
        SolveMode::FutureReq { .. } => Err(IrError::usage(
            "handle_kind_mismatch",
            format!(
                "`--from {handle}` holds an Ariadne impossibility certificate, not a `--future-req` movable-direction image"
            ),
        )),
        SolveMode::WhyNot { .. } => Err(IrError::usage(
            "conflicting_flags",
            "`--from` cannot be combined with `--why-not`",
        )),
        SolveMode::Optimize { axes, .. }
            if !(axes.len() == 1 && axes.first().map(String::as_str) == Some("scope")) =>
        {
            Err(IrError::usage(
                "conflicting_flags",
                "`--from` on an Ariadne certificate only supports `--optimize scope`",
            ))
        }
        SolveMode::Standard { .. } | SolveMode::Optimize { .. } => Ok(()),
    }
}

enum AriadneScopeOutcome {
    Ready {
        queried_scope: BTreeSet<String>,
        subset_lowered: Option<Box<(LoweredSolveProblem, VarOrder)>>,
    },
    Mismatch(ReuseMismatch),
    EarlyOutcome(Box<(ResponseEnvelope, EvidenceDoc)>),
}

struct FieldSubsetCheck {
    is_affine: bool,
    cur_law_digest: String,
    pos_slots_valid: Result<BTreeSet<String>, String>,
}

enum FieldSubsetOutcome {
    Checked(FieldSubsetCheck),
    Mismatch(ReuseMismatch),
    EarlyOutcome(Box<(ResponseEnvelope, EvidenceDoc)>),
}

struct FieldSubsetCtx<'a> {
    ctx: &'a CompileCtx<'a>,
    handle: &'a str,
    cert: &'a ParsedAriadneCert<'a>,
    lowered: &'a LoweredSolveProblem,
    resolved_ch: &'a IrChange,
    var_order: &'a VarOrder,
    cand_edge_set: &'a BTreeSet<String>,
    canon_err: &'a str,
    allow_reparam: bool,
}

fn verify_subset_change_over_field<C: AriadneCoeff>(
    fctx: &FieldSubsetCtx<'_>,
    zero: &C,
) -> IrResult<FieldSubsetOutcome> {
    let bindings = ExprBindings::params_only(fctx.var_order);
    let inputs_err = WireJson::obj([
        ("from_handle", WireJson::Str(fctx.handle.to_owned())),
        ("change", WireJson::Str(fctx.resolved_ch.qname.clone())),
    ]);
    let eqs_res = match run_shigure_guarded(fctx.ctx.ir, fctx.ctx.control, || {
        fctx.lowered
            .equalities
            .iter()
            .map(|c| zero.poly_from_expr(&c.poly, &bindings))
            .collect::<Result<Vec<Poly<C>>, _>>()
    }) {
        Ok(r) => r,
        Err(eval_err) => {
            let outcome = handle_eval_err_or_undet(
                fctx.ctx,
                "solve",
                fctx.canon_err,
                vec![BackendKind::ShigureSolve],
                inputs_err,
                eval_err,
            )?;
            return Ok(FieldSubsetOutcome::EarlyOutcome(Box::new(outcome)));
        }
    };
    let eqs = match eqs_res {
        Ok(eqs) => eqs,
        Err(
            e @ (archsig_shigure::algebra::poly::AlgebraError::Cancelled { .. }
            | archsig_shigure::algebra::poly::AlgebraError::ResourceLimitExceeded { .. }),
        ) => {
            let outcome = handle_eval_err_or_undet(
                fctx.ctx,
                "solve",
                fctx.canon_err,
                vec![BackendKind::ShigureSolve],
                inputs_err,
                super::algebra_err_to_reuse_eval_err(e),
            )?;
            return Ok(FieldSubsetOutcome::EarlyOutcome(Box::new(outcome)));
        }
        Err(_) => {
            return Ok(FieldSubsetOutcome::Mismatch(ReuseMismatch::new(
                "non_linear_problem",
                format!("failed to expand {} polynomials", zero.domain_tag()),
            )));
        }
    };
    let is_affine = eqs.iter().all(Poly::is_affine);
    let cur_law_digest = compute_ariadne_law_structure_digest(
        fctx.ctx.ir,
        fctx.lowered,
        fctx.resolved_ch,
        fctx.var_order,
        zero,
        fctx.allow_reparam,
    )?;
    let pos_slots_valid = check_positive_slots_subset(
        fctx.lowered,
        fctx.var_order,
        zero,
        fctx.cand_edge_set,
        fctx.cert.candidate_baselines,
        fctx.cert.candidate_post_exprs,
        fctx.allow_reparam,
    );
    Ok(FieldSubsetOutcome::Checked(FieldSubsetCheck {
        is_affine,
        cur_law_digest,
        pos_slots_valid,
    }))
}

fn resolve_explicit_scope_override(
    ctx: &CompileCtx<'_>,
    req: &SolveRequest,
    handle: &str,
    cert: &ParsedAriadneCert<'_>,
    cand_edge_set: &BTreeSet<String>,
    target_ch: &IrChange,
) -> IrResult<AriadneScopeOutcome> {
    if !req.change.is_empty() && target_ch.qname != cert.header.change {
        return Ok(AriadneScopeOutcome::Mismatch(ReuseMismatch::new(
            "change_mismatch",
            format!(
                "`--change {}` differs from handle change `{}` when using `--allow-scope`/`--freeze`",
                target_ch.qname, cert.header.change
            ),
        )));
    }
    if ctx.ir.ir_digest != cert.ir_digest {
        return Ok(AriadneScopeOutcome::Mismatch(ReuseMismatch::new(
            "structure_digest_mismatch",
            format!(
                "workspace IR digest changed since handle `{handle}`; cannot reuse certificate without re-verifying structure"
            ),
        )));
    }
    let scope = if let Some(allowed) = &req.allow_scope {
        let mut s = BTreeSet::new();
        for slot in allowed {
            if !cand_edge_set.contains(slot) {
                return Err(IrError::usage(
                    "unknown_scope_slot",
                    format!(
                        "`--allow-scope` slot `{slot}` is not in handle candidate edges [{}]",
                        cert.candidate_edges.join(", ")
                    ),
                ));
            }
            s.insert(slot.clone());
        }
        s
    } else {
        let mut frozen = BTreeSet::new();
        for slot in &req.freeze_slots {
            if !cand_edge_set.contains(slot) {
                return Err(IrError::usage(
                    "unknown_scope_slot",
                    format!(
                        "`--freeze` slot `{slot}` is not in handle candidate edges [{}]",
                        cert.candidate_edges.join(", ")
                    ),
                ));
            }
            frozen.insert(slot.clone());
        }
        cand_edge_set.difference(&frozen).cloned().collect()
    };
    Ok(AriadneScopeOutcome::Ready {
        queried_scope: scope,
        subset_lowered: None,
    })
}

fn resolve_subset_change_scope(
    ctx: &CompileCtx<'_>,
    req: &SolveRequest,
    handle: &str,
    cert: &ParsedAriadneCert<'_>,
    cand_edge_set: &BTreeSet<String>,
    target_snap: &str,
    resolved_ch: &IrChange,
) -> IrResult<AriadneScopeOutcome> {
    if resolved_ch.qname == cert.header.change && ctx.ir.ir_digest == cert.ir_digest {
        return Ok(AriadneScopeOutcome::Ready {
            queried_scope: cand_edge_set.clone(),
            subset_lowered: None,
        });
    }
    if !cert.allow_vars_disjoint {
        return Ok(AriadneScopeOutcome::Mismatch(ReuseMismatch::new(
            "shared_allow_params",
            format!(
                "source handle `{handle}` shares parameters across allow clauses; cannot safely reuse for another `--change`"
            ),
        )));
    }
    let lowered = match lower_solve_problem_in_module(
        ctx.ir,
        target_snap,
        resolved_ch,
        &req.targets,
        req.law_module.as_deref().or(cert.header.law_module),
        &req.bindings,
        ctx.control,
    )? {
        SolveLowerOutcome::Ready(p) => p,
        _ => {
            return Ok(AriadneScopeOutcome::Mismatch(ReuseMismatch::new(
                "lowering_not_ready",
                format!(
                    "change `{}` did not lower cleanly to algebraic system",
                    resolved_ch.qname
                ),
            )));
        }
    };
    if lowered.domain != cert.header.domain {
        return Ok(AriadneScopeOutcome::Mismatch(ReuseMismatch::new(
            "domain_mismatch",
            format!(
                "change `{}` domain `{}` differs from handle domain `{}`",
                resolved_ch.qname,
                format_coeff_domain_tag(&lowered.domain),
                cert.header.domain_str
            ),
        )));
    }
    if !lowered.discrete_params.is_empty()
        || !lowered.inequalities_le_zero.is_empty()
        || !lowered.invertibles.is_empty()
    {
        return Ok(AriadneScopeOutcome::Mismatch(ReuseMismatch::new(
            "non_linear_or_mixed_constraints",
            format!(
                "change `{}` contains discrete, inequality, or invertible constraints outside Ariadne linear reuse scope",
                resolved_ch.qname
            ),
        )));
    }
    // 全 `allow` 句（ゼロコスト・正コスト双方）の変数共有を禁止（Major-3）
    if let Err(reason) = all_allow_vars_disjoint(&lowered) {
        return Ok(AriadneScopeOutcome::Mismatch(ReuseMismatch::new(
            "shared_allow_params",
            reason,
        )));
    }
    let cur_goal_refs_scalar = change_goals_reference_scalar_params(resolved_ch);
    if cur_goal_refs_scalar != cert.goal_refs_scalar {
        return Ok(AriadneScopeOutcome::Mismatch(ReuseMismatch::new(
            "structure_mismatch",
            "goal scalar-parameter reference structure differs from source handle",
        )));
    }
    let allow_reparam = !cert.goal_refs_scalar;
    let var_order = VarOrder::new(lowered.search_vars.clone())
        .map_err(|e| IrError::invalid("var_order", e.to_string()))?;
    let canon_err = req.canonical_args(target_snap, &resolved_ch.qname);

    let fctx = FieldSubsetCtx {
        ctx,
        handle,
        cert,
        lowered: &lowered,
        resolved_ch,
        var_order: &var_order,
        cand_edge_set,
        canon_err: &canon_err,
        allow_reparam,
    };
    let field_outcome = match &lowered.domain {
        CoeffDomain::Q => verify_subset_change_over_field(&fctx, &Rat::zero())?,
        CoeffDomain::Fp(p) => {
            let Ok(zero_fp) = FpElem::try_zero(p.clone()) else {
                return Ok(AriadneScopeOutcome::Mismatch(ReuseMismatch::new(
                    "domain_mismatch",
                    "invalid Fp modulus",
                )));
            };
            verify_subset_change_over_field(&fctx, &zero_fp)?
        }
        CoeffDomain::Z => {
            return Ok(AriadneScopeOutcome::Mismatch(ReuseMismatch::new(
                "domain_mismatch",
                "integer domain Z is outside Ariadne field reuse",
            )));
        }
    };
    let FieldSubsetCheck {
        is_affine,
        cur_law_digest,
        pos_slots_valid,
    } = match field_outcome {
        FieldSubsetOutcome::Checked(c) => c,
        FieldSubsetOutcome::Mismatch(m) => return Ok(AriadneScopeOutcome::Mismatch(m)),
        FieldSubsetOutcome::EarlyOutcome(out) => return Ok(AriadneScopeOutcome::EarlyOutcome(out)),
    };
    if !is_affine {
        return Ok(AriadneScopeOutcome::Mismatch(ReuseMismatch::new(
            "non_linear_problem",
            format!(
                "change `{}` has non-linear equations; cannot reuse linear Ariadne certificate",
                resolved_ch.qname
            ),
        )));
    }
    if cur_law_digest != cert.header.law_structure_digest {
        return Ok(AriadneScopeOutcome::Mismatch(ReuseMismatch::new(
            "structure_mismatch",
            format!(
                "change `{}` law/view/goal/zero-cost-allow structure differs from handle `{handle}`",
                resolved_ch.qname
            ),
        )));
    }
    let sub_scope = match pos_slots_valid {
        Ok(s) => s,
        Err(reason) => {
            return Ok(AriadneScopeOutcome::Mismatch(ReuseMismatch::new(
                "scope_not_subset",
                reason,
            )));
        }
    };
    // `goal` がスカラー引数を直接参照している場合、正コスト `allow` の削除により
    // 当該引数がスロットから切り離されて自由変数化し得るため安全側にフォールバックする（Major-2）
    if cert.goal_refs_scalar && &sub_scope != cand_edge_set {
        return Ok(AriadneScopeOutcome::Mismatch(ReuseMismatch::new(
            "goal_scalar_param_subset_change",
            format!(
                "change `{}` omits positive-cost allow slot(s) while `goal` directly references scalar parameters; falling back to avoid uncoupled parameter mismatch",
                resolved_ch.qname
            ),
        )));
    }
    Ok(AriadneScopeOutcome::Ready {
        queried_scope: sub_scope,
        subset_lowered: Some(Box::new((*lowered, var_order))),
    })
}

struct AriadneDualVerdict {
    globally_infeasible: bool,
    obstructions: Vec<Vec<String>>,
    matching_minimal_scopes: Vec<Vec<String>>,
    blocking_obstructions: Vec<Vec<String>>,
    hitting_ok: bool,
    containment_ok: bool,
}

fn evaluate_ariadne_dual_certificate(
    a_obj: &WireJsonObject,
    handle: &str,
    queried_scope: &BTreeSet<String>,
) -> IrResult<Result<AriadneDualVerdict, ReuseMismatch>> {
    let globally_infeasible = a_obj
        .get("globally_infeasible")
        .and_then(|v| v.as_bool("globally_infeasible").ok())
        .unwrap_or(false);
    let cert_verified = a_obj
        .get("verified")
        .and_then(|v| v.as_bool("verified").ok())
        .unwrap_or(false);
    if !cert_verified {
        return Ok(Err(ReuseMismatch::new(
            "unverified_source_certificate",
            format!("Ariadne certificate in handle `{handle}` is not marked verified"),
        )));
    }

    let minimal_scopes: Vec<Vec<String>> = req_arr(a_obj, "minimal_scopes")?
        .iter()
        .map(|row| {
            row.as_arr("scope")?
                .iter()
                .map(|el| el.as_str("edge").map(ToOwned::to_owned))
                .collect::<IrResult<Vec<_>>>()
        })
        .collect::<IrResult<Vec<_>>>()?;

    let obstructions: Vec<Vec<String>> = req_arr(a_obj, "obstruction_hyperedges")?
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
            req_str_vec(oo, "support_edges", "edge")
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
        return Ok(Err(ReuseMismatch::new(
            "dual_certificate_inconsistent",
            format!(
                "Theorem 4.7 cross-check failed on handle `{handle}`: hitting_ok={hitting_ok} != containment_ok={containment_ok}"
            ),
        )));
    }
    Ok(Ok(AriadneDualVerdict {
        globally_infeasible,
        obstructions,
        matching_minimal_scopes,
        blocking_obstructions,
        hitting_ok,
        containment_ok,
    }))
}

pub(super) fn reuse_ariadne_impossibility_cert(
    ctx: &CompileCtx<'_>,
    req: &SolveRequest,
    handle: &str,
    a_obj: &WireJsonObject,
    reuse_w: &WireJson,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    // モード適合性検査（Major-6）
    validate_ariadne_reuse_mode(&req.mode, handle)?;

    let cert = ParsedAriadneCert::parse(reuse_w)?;

    // 前提 1: 線形性
    if !cert.header.linear {
        return handle_precondition_mismatch(
            ctx,
            req,
            handle,
            "non_linear_problem",
            "saved Ariadne certificate is not marked linear".to_owned(),
        );
    }

    // 前提 2: スナップショット名・値一致
    let target_snap = match verify_reuse_snapshot(ctx, req, handle, &cert.header)? {
        Ok(s) => s,
        Err(m) => return handle_precondition_mismatch(ctx, req, handle, m.code, m.detail),
    };

    // 前提 3: law_module / --bind / --target 一致（全分岐で厳密照合: Major-3）
    if let Err(m) = verify_reuse_law_module(req, &cert.header) {
        return handle_precondition_mismatch(ctx, req, handle, m.code, m.detail);
    }
    if let Err(m) = verify_reuse_bindings(req, handle, &cert.header) {
        return handle_precondition_mismatch(ctx, req, handle, m.code, m.detail);
    }

    let effective_law_mod = req.law_module.as_deref().or(cert.header.law_module);
    let target_ch_for_targets = if req.change.is_empty() {
        match ctx.ir.change_model.changes.get(cert.header.change) {
            Some(ch) => ch,
            None => {
                return handle_precondition_mismatch(
                    ctx,
                    req,
                    handle,
                    "change_missing",
                    format!(
                        "saved change `{}` not found in current workspace",
                        cert.header.change
                    ),
                );
            }
        }
    } else {
        resolve_change_in_mod(ctx.ir, &req.change, effective_law_mod)?
    };
    let (active_invs, _) = resolve_active_targets(
        ctx.ir,
        target_ch_for_targets,
        &req.targets,
        effective_law_mod,
    )?;
    let mut cur_active_targets: Vec<String> = active_invs.iter().map(|i| i.qname.clone()).collect();
    cur_active_targets.sort();
    cur_active_targets.dedup();
    if cur_active_targets != cert.targets {
        return handle_precondition_mismatch(
            ctx,
            req,
            handle,
            "targets_mismatch",
            format!("active target invariants differ from source handle `{handle}`"),
        );
    }

    // 対象 change の決定と構造・線形性・係数域・範囲部分集合検査
    let cand_edge_set: BTreeSet<String> = cert.candidate_edges.iter().cloned().collect();
    let effective_change_name = if req.change.is_empty() {
        cert.header.change.to_owned()
    } else {
        target_ch_for_targets.qname.clone()
    };

    let scope_outcome = if req.allow_scope.is_some() || !req.freeze_slots.is_empty() {
        resolve_explicit_scope_override(
            ctx,
            req,
            handle,
            &cert,
            &cand_edge_set,
            target_ch_for_targets,
        )?
    } else if !req.change.is_empty() {
        resolve_subset_change_scope(
            ctx,
            req,
            handle,
            &cert,
            &cand_edge_set,
            &target_snap,
            target_ch_for_targets,
        )?
    } else if ctx.ir.ir_digest != cert.ir_digest {
        AriadneScopeOutcome::Mismatch(ReuseMismatch::new(
            "structure_digest_mismatch",
            format!("workspace IR digest changed since handle `{handle}`"),
        ))
    } else {
        AriadneScopeOutcome::Ready {
            queried_scope: cand_edge_set.clone(),
            subset_lowered: None,
        }
    };

    let (queried_scope, subset_lowered) = match scope_outcome {
        AriadneScopeOutcome::Ready {
            queried_scope,
            subset_lowered,
        } => (queried_scope, subset_lowered),
        AriadneScopeOutcome::Mismatch(m) => {
            return handle_precondition_mismatch(ctx, req, handle, m.code, m.detail);
        }
        AriadneScopeOutcome::EarlyOutcome(out) => return Ok(*out),
    };

    // 定理 4.7 / AAT 定理 11.8 の双対判定（不能ハイパー辺ヒット検査 + 極小範囲包含検査の二重独立検証）
    let dual = match evaluate_ariadne_dual_certificate(a_obj, handle, &queried_scope)? {
        Ok(d) => d,
        Err(m) => return handle_precondition_mismatch(ctx, req, handle, m.code, m.detail),
    };

    finalize_ariadne_reuse_outcome(AriadneFinalizeArgs {
        ctx,
        req,
        handle,
        cert: &cert,
        target_snap: &target_snap,
        effective_change_name: &effective_change_name,
        queried_scope: &queried_scope,
        subset_lowered: subset_lowered.as_deref(),
        dual: &dual,
    })
}

struct AriadneFinalizeArgs<'a> {
    ctx: &'a CompileCtx<'a>,
    req: &'a SolveRequest,
    handle: &'a str,
    cert: &'a ParsedAriadneCert<'a>,
    target_snap: &'a str,
    effective_change_name: &'a str,
    queried_scope: &'a BTreeSet<String>,
    subset_lowered: Option<&'a (LoweredSolveProblem, VarOrder)>,
    dual: &'a AriadneDualVerdict,
}

fn finalize_ariadne_reuse_outcome(
    args: AriadneFinalizeArgs<'_>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let AriadneFinalizeArgs {
        ctx,
        req,
        handle,
        cert,
        target_snap,
        effective_change_name,
        queried_scope,
        subset_lowered,
        dual,
    } = args;
    let queried_scope_vec: Vec<String> = queried_scope.iter().cloned().collect();
    let canon = req.canonical_args(target_snap, effective_change_name);
    let inputs_doc = WireJson::obj([
        ("from_handle", WireJson::Str(handle.to_owned())),
        ("change", WireJson::Str(effective_change_name.to_owned())),
        ("snapshot", WireJson::Str(target_snap.to_owned())),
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
        ("domain", WireJson::Str(cert.header.domain_str.to_owned())),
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
        ("feasible", WireJson::Bool(dual.hitting_ok)),
        ("hitting_check", WireJson::Bool(dual.hitting_ok)),
        ("containment_check", WireJson::Bool(dual.containment_ok)),
        (
            "obstruction_count",
            WireJson::Nat(dual.obstructions.len() as u64),
        ),
        (
            "matching_minimal_scopes",
            WireJson::Arr(
                dual.matching_minimal_scopes
                    .iter()
                    .map(|m| WireJson::Arr(m.iter().cloned().map(WireJson::Str).collect()))
                    .collect(),
            ),
        ),
        (
            "blocking_obstructions",
            WireJson::Arr(
                dual.blocking_obstructions
                    .iter()
                    .map(|b| WireJson::Arr(b.iter().cloned().map(WireJson::Str).collect()))
                    .collect(),
            ),
        ),
    ]);

    let mut certs = BTreeMap::new();
    certs.insert("structural_reuse".to_owned(), reuse_cert.clone());

    if dual.hitting_ok {
        let max_cands = req.max_candidates().unwrap_or(usize::MAX);
        let cands = match subset_lowered {
            Some((sub_prob, sub_vo)) => match restore_subset_change_candidates(
                ctx,
                sub_prob,
                sub_vo,
                cert.minimal_scope_witnesses,
                queried_scope,
                max_cands,
            )? {
                Ok(cs) => cs,
                Err(reason) => {
                    return handle_precondition_mismatch(
                        ctx,
                        req,
                        handle,
                        "subset_candidate_restore_failed",
                        reason,
                    );
                }
            },
            None => {
                extract_witness_candidates(cert.minimal_scope_witnesses, queried_scope, max_cands)?
            }
        };
        if cands.is_empty() {
            return handle_precondition_mismatch(
                ctx,
                req,
                handle,
                "missing_witness_candidates",
                format!(
                    "handle `{handle}` has matching minimal scopes but no restorable witness candidates"
                ),
            );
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
                    dual.matching_minimal_scopes.len()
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
                        dual.obstructions.len()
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
        let blocking_desc: Vec<String> = dual
            .blocking_obstructions
            .iter()
            .map(|b| format!("{{{}}}", b.join(", ")))
            .collect();
        let detail_msg = if dual.globally_infeasible {
            format!(
                "scope [{}] is infeasible because source Ariadne certificate `{handle}` is globally infeasible",
                queried_scope_vec.join(", ")
            )
        } else {
            format!(
                "scope [{}] misses {} unfreezable obstruction tuple(s): {}",
                queried_scope_vec.join(", "),
                dual.blocking_obstructions.len(),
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
                dual.blocking_obstructions.len()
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
                    options: dual
                        .blocking_obstructions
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
                        dual.blocking_obstructions.len()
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
    base_post_exprs: &WireJsonObject,
    allow_reparam: bool,
) -> Result<BTreeSet<String>, String> {
    let mut sub = BTreeSet::new();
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
        if allow_reparam {
            let tag = canonical_allow_post_tag(slot, var_order, zero, true);
            if tag.as_deref() != Some("surjective_affine_1var") {
                return Err(format!(
                    "positive-cost allow slot `{label}` does not have a 1-variable invertible affine post expression"
                ));
            }
        } else {
            let cur_expr = format!("{:?}", slot.post_poly);
            let saved_expr = base_post_exprs
                .get(&label)
                .and_then(|v| v.as_str("post_expr").ok());
            if saved_expr != Some(cur_expr.as_str()) {
                return Err(format!(
                    "positive-cost allow slot `{label}` expression differs while `goal` references scalar parameters"
                ));
            }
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

/// 同一 `change`（`--allow-scope` / `--freeze` 等）の再利用時に `minimal_scope_witnesses` から候補を復元する。
fn extract_witness_candidates(
    witnesses: &[WireJson],
    queried_scope: &BTreeSet<String>,
    max_cands: usize,
) -> IrResult<Vec<CandidateEntry>> {
    let mut out = Vec::new();
    for w in witnesses {
        if out.len() >= max_cands {
            break;
        }
        let wo = w.as_obj("witness")?;
        let edges = req_arr(wo, "edges")?;
        let fits = edges
            .iter()
            .all(|e| e.as_str("edge").is_ok_and(|s| queried_scope.contains(s)));
        if !fits {
            continue;
        }
        let label = wo
            .get("label")
            .and_then(|v| v.as_str("label").ok())
            .unwrap_or("reused_scope")
            .to_owned();
        let cost = match wo.get("cost") {
            Some(WireJson::Str(s)) => Some(s.clone()),
            _ => None,
        };
        let payload = wo
            .get("payload")
            .cloned()
            .ok_or_else(|| IrError::invalid("corrupt_reuse_cert", "witness missing `payload`"))?;
        out.push(CandidateEntry {
            index: out.len(),
            kind: "repair".to_owned(),
            label,
            cost,
            payload,
        });
    }
    Ok(out)
}

/// `--change <SubsetChange>` 再利用時、保存済み証人のスロット事後値から `SubsetChange` のパラメータを
/// 逆算し、`restore_and_reeval_candidate` で独立再評価した正当な候補群を構築する（Major-5）。
fn restore_subset_change_candidates(
    ctx: &CompileCtx<'_>,
    sub_prob: &LoweredSolveProblem,
    sub_vo: &VarOrder,
    witnesses: &[WireJson],
    queried_scope: &BTreeSet<String>,
    max_cands: usize,
) -> IrResult<Result<Vec<CandidateEntry>, String>> {
    let mut out = Vec::new();
    for w in witnesses {
        if out.len() >= max_cands {
            break;
        }
        let wo = w.as_obj("witness")?;
        let edges = req_arr(wo, "edges")?;
        let fits = edges
            .iter()
            .all(|e| e.as_str("edge").is_ok_and(|s| queried_scope.contains(s)));
        if !fits {
            continue;
        }
        let payload = req_obj(wo, "payload")?;
        let assigns = req_arr(payload, "assignments")?;
        let mut slot_vals: BTreeMap<String, &WireJson> = BTreeMap::new();
        for a in assigns {
            let ao = a.as_obj("assignment")?;
            let subj = req_str(ao, "subject")?;
            let field = req_str(ao, "field")?;
            let val = ao
                .get("value")
                .ok_or_else(|| IrError::invalid("corrupt_reuse_cert", "missing `value`"))?;
            slot_vals.insert(format!("{subj}.{field}"), val);
        }

        let pmap = match recover_subset_params(sub_prob, sub_vo, &slot_vals) {
            Ok(m) => m,
            Err(reason) => return Ok(Err(reason)),
        };
        let restored = match restore_and_reeval_candidate(ctx, sub_prob, out.len(), &pmap) {
            Ok(r) => r,
            Err(e) => return Ok(Err(format!("subset candidate reevaluation error: {e}"))),
        };
        if !restored.reeval_ok {
            return Ok(Err(format!(
                "subset candidate failed independent reevaluation: {}",
                restored.detail_msg
            )));
        }
        let mut entry = restored.entry;
        let scope_edges_vec: Vec<String> = edges
            .iter()
            .filter_map(|e| e.as_str("edge").ok().map(ToOwned::to_owned))
            .collect();
        let scope_id = if scope_edges_vec.is_empty() {
            "scope_empty".to_owned()
        } else {
            format!("ariadne_reuse_{}:{}", out.len(), scope_edges_vec.join("+"))
        };
        if let WireJson::Obj(ref mut eo) = entry.payload {
            eo.insert("scope_id".to_owned(), WireJson::Str(scope_id.clone()));
            eo.insert("edges".to_owned(), WireJson::Arr(edges.to_vec()));
            eo.insert(
                "scope_cost".to_owned(),
                WireJson::Str(entry.cost.clone().unwrap_or_else(|| "0".to_owned())),
            );
        }
        entry.label = format!(
            "{} (cost={})",
            scope_id,
            entry.cost.as_deref().unwrap_or("0")
        );
        out.push(entry);
    }
    Ok(Ok(out))
}

fn decode_wire_scalar<C: AriadneCoeff>(
    val: &WireJson,
    domain: &CoeffDomain,
    zero: &C,
) -> Option<C> {
    let vo = val.as_obj("value").ok()?;
    match (vo.get("kind")?.as_str("kind").ok()?, domain) {
        ("q", CoeffDomain::Q) => {
            let num = BigInt::from_str(vo.get("num")?.as_str("num").ok()?).ok()?;
            let den = BigInt::from_str(vo.get("den")?.as_str("den").ok()?).ok()?;
            let lit = ScalarLit::rat(num, den)?;
            zero.lit_to_coeff(&lit)
        }
        ("z", CoeffDomain::Q) => {
            let n = BigInt::from_str(vo.get("v")?.as_str("v").ok()?).ok()?;
            let lit = ScalarLit::rat(n, BigInt::from(1))?;
            zero.lit_to_coeff(&lit)
        }
        ("fp", CoeffDomain::Fp(p)) => {
            let stored_p = num_bigint::BigUint::from_str(vo.get("p")?.as_str("p").ok()?).ok()?;
            if &stored_p != p {
                return None;
            }
            let v = BigInt::from_str(vo.get("v")?.as_str("v").ok()?).ok()?;
            let lit = ScalarLit::fp(v, p.clone())?;
            zero.lit_to_coeff(&lit)
        }
        _ => None,
    }
}

fn recover_subset_params_coeff<C: AriadneCoeff>(
    sub_prob: &LoweredSolveProblem,
    sub_vo: &VarOrder,
    slot_vals: &BTreeMap<String, &WireJson>,
    zero: &C,
) -> Result<BTreeMap<String, ScalarLit>, String> {
    let mut pmap: BTreeMap<String, ScalarLit> = BTreeMap::new();
    let bindings = ExprBindings::params_only(sub_vo);
    for slot in &sub_prob.allow_slots {
        let label = format!("{}.{}", slot.subject_id, slot.field_name);
        let Some(&val_w) = slot_vals.get(&label) else {
            return Err(format!("witness missing assignment for slot `{label}`"));
        };
        let Some(target_c) = decode_wire_scalar::<C>(val_w, &sub_prob.domain, zero) else {
            return Err(format!(
                "failed to decode scalar value for slot `{label}` in domain `{:?}`",
                sub_prob.domain
            ));
        };
        let vars = collect_poly_vars(&slot.post_poly);
        let poly = zero
            .poly_from_expr(&slot.post_poly, &bindings)
            .map_err(|e| format!("failed to lower allow expr for `{label}`: {e}"))?;
        if vars.is_empty() {
            let (_, neg_c) = poly
                .try_affine_row(sub_vo.len())
                .ok_or_else(|| format!("non-affine constant allow for `{label}`"))?;
            let const_c = neg_c.neg_ref();
            if const_c != target_c {
                return Err(format!(
                    "constant allow slot `{label}` value mismatch against witness"
                ));
            }
            continue;
        }
        if vars.len() != 1 || !poly.is_affine() {
            return Err(format!(
                "allow slot `{label}` is not a 1-variable invertible affine expression"
            ));
        }
        let vn = vars.iter().next().expect("len == 1");
        let vi = sub_vo
            .vars()
            .iter()
            .position(|x| x == vn)
            .ok_or_else(|| format!("unknown var `{vn}` in VarOrder"))?;
        let (row, neg_b) = poly
            .try_affine_row(sub_vo.len())
            .ok_or_else(|| format!("non-affine allow expr for `{label}`"))?;
        // poly = a * x + b, where neg_b = -b => a * x = target_c - b = target_c + neg_b
        let a = &row[vi];
        let Some(a_inv) = a.coeff_inv() else {
            return Err(format!("non-invertible coefficient in allow `{label}`"));
        };
        let x_val = target_c.add_ref(&neg_b).mul_ref(&a_inv);
        pmap.insert(vn.clone(), x_val.to_scalar_lit());
    }
    for sv in &sub_prob.search_vars {
        if !pmap.contains_key(sv) {
            return Err(format!(
                "subset change search variable `{sv}` is not determined by any allow slot"
            ));
        }
    }
    Ok(pmap)
}

fn recover_subset_params(
    sub_prob: &LoweredSolveProblem,
    sub_vo: &VarOrder,
    slot_vals: &BTreeMap<String, &WireJson>,
) -> Result<BTreeMap<String, ScalarLit>, String> {
    match &sub_prob.domain {
        CoeffDomain::Q => recover_subset_params_coeff(sub_prob, sub_vo, slot_vals, &Rat::zero()),
        CoeffDomain::Fp(p) => {
            let zero_fp =
                FpElem::try_zero(p.clone()).map_err(|e| format!("invalid Fp modulus: {e}"))?;
            recover_subset_params_coeff(sub_prob, sub_vo, slot_vals, &zero_fp)
        }
        CoeffDomain::Z => Err("integer domain Z unsupported for Ariadne subset restore".to_owned()),
    }
}
