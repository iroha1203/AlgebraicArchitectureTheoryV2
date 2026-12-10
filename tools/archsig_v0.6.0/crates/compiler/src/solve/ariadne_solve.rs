//! アリアドネ局所消去・木分解合成・双対極小範囲（第11章 定理11.7・11.8）のコンパイラ接続。
//!
//! - `cost == 0` スロットを常時許容内部/共有変数、`cost > 0` スロットを候補辺 $\mathsf E$ として抽出し、
//!   第 2 段 IR 部分グラフ DAG キャッシュ（`ariadne_cache`）経由で局所消去と木合成を行う。
//! - `--no-cache` 実行時と stdout / `evidence.json` が 1 バイト単位で完全一致するよう、
//!   キャッシュ命中統計は出力封筒・証跡 JSON へ一切含めない。

use crate::poly_lower::scalar_from_typed_ir_value;
use crate::shigure_bridge::CompileCtx;
use crate::solve::SolveRequest;
use crate::solve::algebraic_finalize::DomainDispatchCtx;
use crate::solve::ariadne_cache::{
    AriadneCacheError, AriadneCoeff, SubgraphCacheStats, eliminate_leaf_cached,
    synthesize_merge_cached,
};
use crate::solve::ariadne_finalize::{
    finish_dual_scope_classification, finish_plain_ariadne_solve, handle_diag_eval_error,
    run_ariadne_alg, run_ariadne_cached,
};
use crate::solve::lower::LoweredSolveProblem;
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{BackendKind, EvidenceDoc, IrChange, IrResult, ResponseEnvelope, WireJson};
use archsig_shigure::algebra::ariadne::{
    AriadneLocalSummary, AriadneMergeNode, AriadnePatchInput, AriadneTreeResult,
    build_ariadne_merge_tree, partition_patch_vars,
};
use archsig_shigure::algebra::poly::{AlgebraError, Poly, VarOrder};
use archsig_shigure::algebra::scalar::{FpElem, Rat, RingCoeff};
use std::collections::{BTreeMap, BTreeSet};

/// 候補辺変数 $y_e = w_e - v_0$ と元探索変数 $x_r = \alpha y_e + \beta$ の対応。
#[derive(Clone, Debug)]
pub(super) struct EdgeVarShift<C: RingCoeff> {
    pub(super) var_idx: usize,
    pub(super) alpha: C,
    pub(super) beta: C,
}

#[derive(Clone, Debug)]
pub(crate) struct PreparedAriadne<C: RingCoeff> {
    pub(crate) patches: Vec<AriadnePatchInput<C>>,
    pub(crate) candidate_vars: Vec<usize>,
    pub(super) candidate_labels: Vec<String>,
    pub(super) shifts: Vec<EdgeVarShift<C>>,
    pub(super) var_names: Vec<String>,
}

/// 第 2 段キャッシュ統計つきテスト検証用の実行結果（通常の CLI/コンパイラ経路では統計を捨てる）。
pub struct AriadneBenchRun {
    pub envelope: ResponseEnvelope,
    pub evidence: EvidenceDoc,
    pub cache_stats: SubgraphCacheStats,
}

/// 標準 `solve`（`Q` / `Fp` アフィン閉条件）向けアリアドネ試行。適用外なら `Ok(None)` を返し通常経路へフォールバック。
pub(crate) fn try_ariadne_solve<C: AriadneCoeff>(
    dctx: &DomainDispatchCtx<'_>,
    eqs: &[Poly<C>],
    zero: &C,
    from_optimize_scope: bool,
    eqs_q_diag: &[Poly<Rat>],
) -> IrResult<Option<(ResponseEnvelope, EvidenceDoc, SubgraphCacheStats)>> {
    let ctx = dctx.ctx;
    let prob = dctx.prob;
    let num_vars = dctx.var_order.len();
    if num_vars == 0 || eqs.is_empty() || !eqs.iter().all(Poly::is_affine) {
        return Ok(None);
    }

    let require_candidates = from_optimize_scope || has_heterogeneous_allow_costs(prob);
    let prep = match run_ariadne_alg(dctx, || {
        prepare_ariadne_problem(ctx, prob, eqs, dctx.var_order, require_candidates, zero)
    })? {
        Ok(Some(p)) => p,
        Ok(None) => return Ok(None),
        Err(early) => return Ok(Some((early.0, early.1, SubgraphCacheStats::default()))),
    };

    let limits = ctx.ir.limits.clone();
    let cand_set: BTreeSet<usize> = prep.candidate_vars.iter().copied().collect();
    let parts = partition_patch_vars(&prep.patches, &cand_set);
    let total_internal: usize = parts.iter().map(|(x, _)| x.len()).sum();
    if prep.patches.len() < 2 || total_internal == 0 {
        return Ok(None);
    }

    let mut stats = SubgraphCacheStats::default();
    let tree_res = match run_ariadne_cached(dctx, || {
        run_cached_tree(ctx, &prep, &parts, &cand_set, zero, &limits, &mut stats)
    })? {
        Ok(tr) => tr,
        Err(early) => return Ok(Some((early.0, early.1, stats))),
    };

    if !prep.candidate_vars.is_empty() {
        let out = finish_dual_scope_classification(
            dctx,
            &prep,
            &tree_res,
            zero,
            &limits,
            from_optimize_scope,
            eqs_q_diag,
        )?;
        return Ok(Some((out.0, out.1, stats)));
    }

    let out = finish_plain_ariadne_solve(dctx, &prep, &tree_res, zero, &limits, eqs_q_diag)?;
    Ok(Some((out.0, out.1, stats)))
}

/// `solve --optimize scope` 向けアリアドネ直接エントリ（既に低下済みの `LoweredSolveProblem` を再利用）。
pub(crate) fn try_ariadne_optimize_scope_from_prob(
    ctx: &CompileCtx<'_>,
    prob: &LoweredSolveProblem,
    canon: &str,
    cache_key: Option<&CommandCacheKey>,
    req: &SolveRequest,
) -> IrResult<Option<AriadneBenchRun>> {
    if req.optimize.len() != 1 || req.optimize.first().map(String::as_str) != Some("scope") {
        return Ok(None);
    }
    if !prob.discrete_params.is_empty()
        || !prob.inequalities_le_zero.is_empty()
        || !prob.invertibles.is_empty()
        || !has_heterogeneous_allow_costs(prob)
    {
        return Ok(None);
    }
    let inputs_doc = WireJson::obj([
        ("change", WireJson::Str(prob.change_qname.clone())),
        ("snapshot", WireJson::Str(prob.snapshot_id.clone())),
        (
            "optimize",
            WireJson::Arr(vec![WireJson::Str("scope".to_owned())]),
        ),
    ]);
    let var_order = VarOrder::new(prob.search_vars.clone())
        .map_err(|e| archsig_ir::IrError::invalid("var_order", e.to_string()))?;
    let bindings = archsig_shigure::algebra::ExprBindings::params_only(&var_order);
    let max_cands = req.max_candidates.unwrap_or(8);
    let dctx = DomainDispatchCtx {
        ctx,
        prob,
        var_order: &var_order,
        bindings: &bindings,
        max_cands,
        req,
        canon,
        cache_key,
        inputs_doc,
    };

    match &prob.domain {
        archsig_shigure::ir::term::CoeffDomain::Q => {
            let (eqs_q, ineqs_q, invs_q) =
                match crate::solve::algebraic_finalize::expand_q_polys(ctx, prob, &bindings) {
                    Ok(v) => v,
                    Err(
                        err @ (archsig_eval::EvalError::Interrupted { .. }
                        | archsig_eval::EvalError::Undetermined {
                            code: archsig_ir::UndeterminedCode::ResourceLimitExceeded,
                            ..
                        }),
                    ) => {
                        let (envelope, evidence) =
                            handle_diag_eval_error(&dctx, vec![BackendKind::ShigureSolve], err)?;
                        return Ok(Some(AriadneBenchRun {
                            envelope,
                            evidence,
                            cache_stats: SubgraphCacheStats::default(),
                        }));
                    }
                    Err(_) => return Ok(None),
                };
            if !ineqs_q.is_empty() || !invs_q.is_empty() {
                return Ok(None);
            }
            if let Some((envelope, evidence, cache_stats)) =
                try_ariadne_solve(&dctx, &eqs_q, &Rat::zero(), true, &eqs_q)?
            {
                return Ok(Some(AriadneBenchRun {
                    envelope,
                    evidence,
                    cache_stats,
                }));
            }
            Ok(None)
        }
        archsig_shigure::ir::term::CoeffDomain::Fp(modulus) => {
            let (eqs_fp, invs_fp) = match crate::solve::algebraic_finalize::expand_fp_polys(
                ctx, prob, &bindings, modulus,
            ) {
                Ok(v) => v,
                Err(
                    err @ (archsig_eval::EvalError::Interrupted { .. }
                    | archsig_eval::EvalError::Undetermined {
                        code: archsig_ir::UndeterminedCode::ResourceLimitExceeded,
                        ..
                    }),
                ) => {
                    let (envelope, evidence) =
                        handle_diag_eval_error(&dctx, vec![BackendKind::ShigureSolve], err)?;
                    return Ok(Some(AriadneBenchRun {
                        envelope,
                        evidence,
                        cache_stats: SubgraphCacheStats::default(),
                    }));
                }
                Err(_) => return Ok(None),
            };
            if !invs_fp.is_empty() {
                return Ok(None);
            }
            let zero_fp = match run_ariadne_alg(&dctx, || FpElem::try_zero(modulus.clone()))? {
                Ok(z) => z,
                Err((envelope, evidence)) => {
                    return Ok(Some(AriadneBenchRun {
                        envelope,
                        evidence,
                        cache_stats: SubgraphCacheStats::default(),
                    }));
                }
            };
            if let Some((envelope, evidence, cache_stats)) =
                try_ariadne_solve(&dctx, &eqs_fp, &zero_fp, true, &[])?
            {
                return Ok(Some(AriadneBenchRun {
                    envelope,
                    evidence,
                    cache_stats,
                }));
            }
            Ok(None)
        }
        archsig_shigure::ir::term::CoeffDomain::Z => Ok(None),
    }
}

/// `solve --optimize scope` 向けアリアドネ直接エントリ（検証用に `SubgraphCacheStats` も返す）。
pub fn run_ariadne_optimize_scope_with_stats(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    ch: &IrChange,
    canon: &str,
    cache_key: Option<&CommandCacheKey>,
    req: &SolveRequest,
) -> IrResult<Option<AriadneBenchRun>> {
    let prob = match crate::solve::lower::lower_solve_problem(
        ctx.ir,
        snap_id,
        ch,
        &req.targets,
        &req.bindings,
        ctx.control,
    )? {
        crate::solve::lower::SolveLowerOutcome::Ready(p) => p,
        _ => return Ok(None),
    };
    try_ariadne_optimize_scope_from_prob(ctx, &prob, canon, cache_key, req)
}

fn has_heterogeneous_allow_costs(prob: &LoweredSolveProblem) -> bool {
    let has_zero = prob
        .allow_slots
        .iter()
        .any(|s| s.cost.num().sign() == num_bigint::Sign::NoSign);
    let has_pos = prob
        .allow_slots
        .iter()
        .any(|s| s.cost.num().sign() == num_bigint::Sign::Plus);
    has_zero && has_pos
}

fn prepare_ariadne_problem<C: AriadneCoeff>(
    ctx: &CompileCtx<'_>,
    prob: &LoweredSolveProblem,
    eqs: &[Poly<C>],
    var_order: &VarOrder,
    extract_candidates: bool,
    zero: &C,
) -> Result<Option<PreparedAriadne<C>>, AlgebraError> {
    let n = var_order.len();
    let var_names = var_order.vars().to_vec();
    let Some((mut mat, mut rhs)) = archsig_shigure::algebra::poly::try_affine_rows(eqs, n) else {
        return Ok(None);
    };

    let mut shifts = Vec::new();
    let mut candidate_vars = Vec::new();
    let mut candidate_labels = Vec::new();
    let mut candidate_set = BTreeSet::new();

    // 各探索変数を唯一所有する allow_slot があるか検査
    let mut var_slot_map: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    let mut slot_expr_vars: Vec<Option<(usize, C, C)>> = vec![None; prob.allow_slots.len()];
    for (si, slot) in prob.allow_slots.iter().enumerate() {
        let vars: BTreeSet<String> = {
            let mut acc = BTreeSet::new();
            collect_param_vars_in_poly(&slot.post_poly, &mut acc);
            acc
        };
        if vars.len() == 1
            && let Some(vn) = vars.iter().next()
            && let Some(vi) = var_names.iter().position(|x| x == vn)
        {
            var_slot_map.entry(vi).or_default().push(si);
            match zero.poly_from_expr(
                &slot.post_poly,
                &archsig_shigure::algebra::ExprBindings::params_only(var_order),
            ) {
                Ok(poly) if poly.is_affine() => {
                    let Some((row, neg_c)) = poly.try_affine_row(n) else {
                        return Ok(None);
                    };
                    let c_r = row[vi].clone();
                    if let Some(alpha) = c_r.coeff_inv() {
                        let b_r = neg_c.neg_ref();
                        slot_expr_vars[si] = Some((vi, alpha, b_r));
                    }
                }
                Ok(_) => {}
                Err(
                    e @ (AlgebraError::Cancelled { .. }
                    | AlgebraError::ResourceLimitExceeded { .. }),
                ) => {
                    return Err(e);
                }
                Err(_) => {}
            }
        }
    }

    if extract_candidates {
        for (si, slot) in prob.allow_slots.iter().enumerate() {
            if slot.cost.num().sign() != num_bigint::Sign::Plus {
                continue;
            }
            let Some(&(vi, ref alpha, ref b_r)) = slot_expr_vars[si].as_ref() else {
                return Ok(None);
            };
            if var_slot_map.get(&vi).is_some_and(|xs| xs.len() > 1) {
                return Ok(None);
            }
            let Some(baseline) = slot.baseline.as_ref() else {
                return Ok(None);
            };
            let Some(v0_lit) = scalar_from_typed_ir_value(baseline, &slot.field_ty, &prob.domain)
            else {
                return Ok(None);
            };
            let Some(v0) = zero.lit_to_coeff(&v0_lit) else {
                return Ok(None);
            };
            // x_r = alpha * y_e + beta, beta = (v0 - b_r) * alpha
            let beta = v0.sub_ref(b_r).mul_ref(alpha);
            if candidate_set.insert(vi) {
                candidate_vars.push(vi);
                candidate_labels.push(format!("{}.{}", slot.subject_id, slot.field_name));
                shifts.push(EdgeVarShift {
                    var_idx: vi,
                    alpha: alpha.clone(),
                    beta,
                });
            }
        }
        // y_e への変数変換 x_r = alpha * y_e + beta を全方程式に適用
        for s in &shifts {
            for (row, r) in mat.iter_mut().zip(rhs.iter_mut()) {
                let a = row[s.var_idx].clone();
                if !a.coeff_is_zero() {
                    *r = r.sub_ref(&a.mul_ref(&s.beta));
                    row[s.var_idx] = a.mul_ref(&s.alpha);
                }
            }
        }
    }

    let patches = build_closed_patch_cover(ctx, prob, &mat, &rhs, &candidate_set, &var_names, zero);
    if patches.len() < 2 {
        return Ok(None);
    }
    Ok(Some(PreparedAriadne {
        patches,
        candidate_vars,
        candidate_labels,
        shifts,
        var_names,
    }))
}

fn build_closed_patch_cover<C: AriadneCoeff>(
    ctx: &CompileCtx<'_>,
    prob: &LoweredSolveProblem,
    mat: &[Vec<C>],
    rhs: &[C],
    candidate_set: &BTreeSet<usize>,
    var_names: &[String],
    _zero: &C,
) -> Vec<AriadnePatchInput<C>> {
    let snap = &ctx.ir.object_model.snapshots[&prob.snapshot_id];
    let mut var_subject: BTreeMap<usize, String> = BTreeMap::new();
    let mut var_type_field: BTreeMap<usize, (String, String)> = BTreeMap::new();
    for slot in &prob.allow_slots {
        let mut acc = BTreeSet::new();
        collect_param_vars_in_poly(&slot.post_poly, &mut acc);
        let tq = snap
            .subjects
            .get(&slot.subject_id)
            .map_or_else(String::new, |s| s.type_qname.clone());
        for vn in acc {
            if let Some(vi) = var_names.iter().position(|x| x == &vn) {
                var_subject
                    .entry(vi)
                    .or_insert_with(|| slot.subject_id.clone());
                var_type_field
                    .entry(vi)
                    .or_insert_with(|| (tq.clone(), slot.field_name.clone()));
            }
        }
    }

    let cech = &ctx.ir.visibility_cover.cech_cover;
    if !cech.auto_generated && cech.patches.len() >= 2 {
        let mut by_expose: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        let mut all_matched = true;
        for (ei, row) in mat.iter().enumerate() {
            let touched: Vec<usize> = row
                .iter()
                .enumerate()
                .filter(|(_, c)| !c.coeff_is_zero())
                .map(|(i, _)| i)
                .collect();
            let mut best: Option<(usize, &String)> = None;
            for (pid, pfields) in &cech.patches {
                let score = touched
                    .iter()
                    .filter(|vi| {
                        !candidate_set.contains(vi)
                            && var_type_field
                                .get(vi)
                                .is_some_and(|tf| pfields.contains(tf))
                    })
                    .count();
                if score > 0 && best.is_none_or(|(bs, bp)| (score, bp) > (bs, pid)) {
                    best = Some((score, pid));
                }
            }
            if let Some((_, pid)) = best {
                by_expose.entry(pid.clone()).or_default().push(ei);
            } else {
                all_matched = false;
                break;
            }
        }
        if all_matched && by_expose.len() >= 2 {
            let built = materialize_patches(by_expose, mat, rhs);
            let parts = partition_patch_vars(&built, candidate_set);
            if parts.iter().any(|(x, _)| !x.is_empty()) {
                return built;
            }
        }
    }

    // 主体単位グループ化（単一エンティティ型×多数サブジェクト・境界結合を厳密分割）
    let mut non_cand_freq: BTreeMap<usize, usize> = BTreeMap::new();
    for row in mat {
        for (vi, c) in row.iter().enumerate() {
            if !c.coeff_is_zero() && !candidate_set.contains(&vi) {
                *non_cand_freq.entry(vi).or_insert(0) += 1;
            }
        }
    }
    let mut by_subj: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (ei, row) in mat.iter().enumerate() {
        let mut subj_counts: BTreeMap<&str, (usize, usize)> = BTreeMap::new();
        for (vi, c) in row.iter().enumerate() {
            if c.coeff_is_zero() {
                continue;
            }
            if let Some(sub) = var_subject.get(&vi) {
                let is_internal = usize::from(!candidate_set.contains(&vi));
                let entry = subj_counts.entry(sub.as_str()).or_insert((0, 0));
                entry.0 += is_internal * 100 + 1;
                entry.1 += usize::from(non_cand_freq.get(&vi).copied().unwrap_or(99) == 1);
            }
        }
        let owner = subj_counts
            .into_iter()
            .max_by(|(sa, ca), (sb, cb)| ca.cmp(cb).then_with(|| sb.cmp(sa)))
            .map(|(s, _)| format!("subj::{s}"))
            .unwrap_or_else(|| "subj::_shared".to_owned());
        by_subj.entry(owner).or_default().push(ei);
    }
    materialize_patches(by_subj, mat, rhs)
}

fn materialize_patches<C: RingCoeff>(
    grouped: BTreeMap<String, Vec<usize>>,
    mat: &[Vec<C>],
    rhs: &[C],
) -> Vec<AriadnePatchInput<C>> {
    grouped
        .into_iter()
        .map(|(patch_id, eq_indices)| {
            let mut vars_set = BTreeSet::new();
            for &ei in &eq_indices {
                for (vi, c) in mat[ei].iter().enumerate() {
                    if !c.coeff_is_zero() {
                        vars_set.insert(vi);
                    }
                }
            }
            let var_indices: Vec<usize> = vars_set.into_iter().collect();
            let equations = eq_indices
                .into_iter()
                .map(|ei| {
                    let row = var_indices.iter().map(|&vi| mat[ei][vi].clone()).collect();
                    (row, rhs[ei].clone())
                })
                .collect();
            AriadnePatchInput {
                patch_id,
                var_indices,
                equations,
            }
        })
        .collect()
}

fn run_cached_tree<C: AriadneCoeff>(
    ctx: &CompileCtx<'_>,
    prep: &PreparedAriadne<C>,
    parts: &[(Vec<usize>, Vec<usize>)],
    candidate_set: &BTreeSet<usize>,
    zero: &C,
    limits: &archsig_shigure::limits::ShigureLimits,
    stats: &mut SubgraphCacheStats,
) -> Result<AriadneTreeResult<C>, AriadneCacheError> {
    let mut leaf_summaries = Vec::with_capacity(prep.patches.len());
    for (patch, (x_vars, z_vars)) in prep.patches.iter().zip(parts) {
        leaf_summaries.push(eliminate_leaf_cached(
            ctx,
            patch,
            x_vars,
            z_vars,
            &prep.var_names,
            zero,
            limits,
            stats,
        )?);
    }
    let pub_lists: Vec<Vec<usize>> = leaf_summaries
        .iter()
        .map(|s| s.public_vars.clone())
        .collect();
    let tree = build_ariadne_merge_tree(&pub_lists, candidate_set);
    let mut merge_summaries = Vec::new();
    let (root_summary, depth) = eval_merge_cached(
        ctx,
        &tree,
        &leaf_summaries,
        &prep.var_names,
        &mut merge_summaries,
        zero,
        limits,
        stats,
    )?;
    Ok(AriadneTreeResult {
        tree,
        leaf_summaries,
        merge_summaries,
        root_vars: root_summary.public_vars,
        root_equations: root_summary.public_equations,
        root_inconsistent: root_summary.public_inconsistent,
        root_inconsistency_cert: root_summary.inconsistency_cert,
        tree_depth: depth,
    })
}

#[allow(clippy::too_many_arguments)]
fn eval_merge_cached<C: AriadneCoeff>(
    ctx: &CompileCtx<'_>,
    node: &AriadneMergeNode,
    leaves: &[AriadneLocalSummary<C>],
    var_names: &[String],
    merge_out: &mut Vec<AriadneLocalSummary<C>>,
    zero: &C,
    limits: &archsig_shigure::limits::ShigureLimits,
    stats: &mut SubgraphCacheStats,
) -> Result<(AriadneLocalSummary<C>, usize), AriadneCacheError> {
    match node {
        AriadneMergeNode::Leaf(idx) => Ok((leaves[*idx].clone(), 1)),
        AriadneMergeNode::Merge {
            id,
            children,
            eliminated_vars,
            public_vars,
        } => {
            archsig_shigure::control::check_cancelled("ariadne_merge_cached")?;
            let mut ch_sums = Vec::with_capacity(children.len());
            let mut max_d = 0usize;
            for ch in children {
                let (s, d) =
                    eval_merge_cached(ctx, ch, leaves, var_names, merge_out, zero, limits, stats)?;
                max_d = max_d.max(d);
                ch_sums.push(s);
            }
            let sum = synthesize_merge_cached(
                ctx,
                id,
                &ch_sums,
                eliminated_vars,
                public_vars,
                var_names,
                zero,
                limits,
                stats,
            )?;
            merge_out.push(sum.clone());
            Ok((sum, max_d + 1))
        }
    }
}

fn collect_param_vars_in_poly(
    pe: &archsig_shigure::ir::term::PolyExpr,
    out: &mut BTreeSet<String>,
) {
    use archsig_shigure::ir::term::PolyExpr;
    match pe {
        PolyExpr::Const(_) | PolyExpr::Unobserved { .. } => {}
        PolyExpr::ParamVar(v) | PolyExpr::ArgVar(v) | PolyExpr::StateVar(v) => {
            out.insert(v.clone());
        }
        PolyExpr::Neg(a) | PolyExpr::Pow(a, _) => collect_param_vars_in_poly(a, out),
        PolyExpr::Add(a, b) | PolyExpr::Sub(a, b) | PolyExpr::Mul(a, b) => {
            collect_param_vars_in_poly(a, out);
            collect_param_vars_in_poly(b, out);
        }
    }
}
