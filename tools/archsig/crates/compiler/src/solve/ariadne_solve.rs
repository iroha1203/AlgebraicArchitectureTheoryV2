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
    AriadneCacheCtx, AriadneCacheError, AriadneCoeff, SubgraphCacheStats, build_merge_tree_cached,
    eliminate_leaf_cached, synthesize_merge_cached,
};
use crate::solve::ariadne_finalize::{
    AriadneFinalizeCtx, finish_dual_scope_classification, finish_plain_ariadne_solve,
    handle_diag_eval_error, run_ariadne_alg, run_ariadne_cached,
};
use crate::solve::lower::LoweredSolveProblem;
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{BackendKind, EvidenceDoc, IrChange, IrResult, ResponseEnvelope, WireJson};
use archsig_shigure::algebra::ariadne::{
    AriadneLocalSummary, AriadneMergeNode, AriadnePatchInput, AriadneTreeResult,
    eliminate_local_patch, partition_patch_vars,
};
use archsig_shigure::algebra::poly::{AlgebraError, Poly, VarOrder};
use archsig_shigure::algebra::scalar::{FpElem, Rat, RingCoeff};
use std::collections::{BTreeMap, BTreeSet};

/// 局所消去 vs 全体消去の決定論的自動切替戦略（入力構造のみに依存し `--no-cache` バイト一致を厳守）。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EliminationStrategy {
    LocalTree,
    GlobalDirect,
}

/// パッチ数・内部変数数・構造的キャッシュ再利用見込みに基づき局所消去と全体消去を自動選択する。
///
/// 注意: ディスク上のキャッシュ有無や `no_cache` フラグは一切参照しない。これにより
/// キャッシュ有無での戦略一致と出力封筒・証跡の `--no-cache` バイト完全一致を厳守する。
pub fn select_elimination_strategy(
    patch_count: usize,
    total_internal: usize,
    total_vars: usize,
    total_eqs: usize,
    has_candidates: bool,
) -> EliminationStrategy {
    if patch_count < 2 || total_internal == 0 {
        return EliminationStrategy::GlobalDirect;
    }
    // 1 パッチ変更時の構造的キャッシュ命中見込み率（%）: (P - 1) / P
    let reuse_potential_pct = ((patch_count - 1) * 100) / patch_count;
    // 局所内部変数が全体の 20% 未満の密結合系では分割消去・木合成の利得が小さいため全体消去を選ぶ。
    if total_vars > 0 && total_internal.saturating_mul(5) < total_vars {
        return EliminationStrategy::GlobalDirect;
    }
    if has_candidates {
        return EliminationStrategy::LocalTree;
    }
    // 通常 `solve`: 再利用見込み 50% 以下かつ小規模（2 パッチ以下・16 式以下）は全体消去が高速。
    if reuse_potential_pct <= 50 && total_eqs <= 16 && total_vars <= 24 {
        return EliminationStrategy::GlobalDirect;
    }
    EliminationStrategy::LocalTree
}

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
    let total_eqs: usize = prep.patches.iter().map(|p| p.equations.len()).sum();
    let has_candidates = !prep.candidate_vars.is_empty();
    if prep.patches.len() < 2 || total_internal == 0 {
        return Ok(None);
    }

    let strategy = select_elimination_strategy(
        prep.patches.len(),
        total_internal,
        num_vars,
        total_eqs,
        has_candidates,
    );

    if strategy == EliminationStrategy::GlobalDirect && !has_candidates {
        return Ok(None);
    }

    let mut stats = SubgraphCacheStats::default();
    let tree_res = match strategy {
        EliminationStrategy::LocalTree => match run_ariadne_cached(dctx, || {
            run_cached_tree(ctx, &prep, &parts, &cand_set, zero, &limits, &mut stats)
        })? {
            Ok(tr) => tr,
            Err(early) => return Ok(Some((early.0, early.1, stats))),
        },
        EliminationStrategy::GlobalDirect => {
            match run_ariadne_alg(dctx, || {
                run_global_direct_elimination(&prep, &cand_set, zero, &limits)
            })? {
                Ok(tr) => tr,
                Err(early) => return Ok(Some((early.0, early.1, stats))),
            }
        }
    };

    let fctx = AriadneFinalizeCtx {
        dctx,
        prep: &prep,
        tree_res: &tree_res,
        strategy,
        orig_eqs: eqs,
        zero,
        limits: &limits,
        eqs_q_diag,
    };
    if has_candidates {
        let out = finish_dual_scope_classification(&fctx, from_optimize_scope)?;
        return Ok(Some((out.0, out.1, stats)));
    }

    let out = finish_plain_ariadne_solve(&fctx)?;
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
    let crate::solve::SolveMode::Optimize {
        axes,
        max_candidates,
    } = &req.mode
    else {
        return Ok(None);
    };
    if axes.len() != 1 || axes.first().map(String::as_str) != Some("scope") {
        return Ok(None);
    }
    let max_cands = max_candidates.unwrap_or(8);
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
    let prob = match crate::solve::lower::lower_solve_problem_in_module_with_freeze(
        ctx.ir,
        &crate::solve::lower::SolveLowerRequest {
            snap_id,
            ch,
            targets: &req.targets,
            law_module: req.law_module.as_deref(),
            explicit_bindings: &req.bindings,
            freeze_slots: &req.freeze_slots,
            control: ctx.control,
        },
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
    let var_index: BTreeMap<&str, usize> = var_names
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_str(), i))
        .collect();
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
            && let Some(&vi) = var_index.get(vn.as_str())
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

    let patches = build_closed_patch_cover(ctx, prob, &mat, &rhs, &candidate_set, &var_index, zero);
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
    var_index: &BTreeMap<&str, usize>,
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
            if let Some(&vi) = var_index.get(vn.as_str()) {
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
        let mut field_to_patches: BTreeMap<&(String, String), Vec<&String>> = BTreeMap::new();
        for (pid, pfields) in &cech.patches {
            for tf in pfields {
                field_to_patches.entry(tf).or_default().push(pid);
            }
        }
        let mut by_expose: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        let mut all_matched = true;
        let mut patch_scores: BTreeMap<&String, usize> = BTreeMap::new();
        for (ei, row) in mat.iter().enumerate() {
            patch_scores.clear();
            for (vi, c) in row.iter().enumerate() {
                if c.coeff_is_zero() || candidate_set.contains(&vi) {
                    continue;
                }
                if let Some(tf) = var_type_field.get(&vi)
                    && let Some(pids) = field_to_patches.get(tf)
                {
                    for &pid in pids {
                        *patch_scores.entry(pid).or_insert(0) += 1;
                    }
                }
            }
            let mut best: Option<(usize, &String)> = None;
            for (&pid, &score) in &patch_scores {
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

/// 全体単一パス消去（`EliminationStrategy::GlobalDirect` 用）。
/// 全パッチ方程式を 1 つの系へ統合して非候補変数を一括消去し、同一の根系・復元切断を得る。
fn run_global_direct_elimination<C: AriadneCoeff>(
    prep: &PreparedAriadne<C>,
    candidate_set: &BTreeSet<usize>,
    zero: &C,
    limits: &archsig_shigure::limits::ShigureLimits,
) -> Result<AriadneTreeResult<C>, AlgebraError> {
    let mut all_vars_set = BTreeSet::new();
    for p in &prep.patches {
        all_vars_set.extend(p.var_indices.iter().copied());
    }
    let all_vars: Vec<usize> = all_vars_set.into_iter().collect();
    let var_pos: BTreeMap<usize, usize> =
        all_vars.iter().enumerate().map(|(i, &v)| (v, i)).collect();
    let mut internal_vars = Vec::new();
    let mut public_vars = Vec::new();
    for &v in &all_vars {
        if candidate_set.contains(&v) {
            public_vars.push(v);
        } else {
            internal_vars.push(v);
        }
    }
    let total_eqs: usize = prep.patches.iter().map(|p| p.equations.len()).sum();
    let mut combined_eqs = Vec::with_capacity(total_eqs);
    for p in &prep.patches {
        for (row, rhs) in &p.equations {
            let mut mapped = vec![zero.zero_like(); all_vars.len()];
            for (&gv, coeff) in p.var_indices.iter().zip(row) {
                if !coeff.coeff_is_zero() {
                    let pos = var_pos[&gv];
                    mapped[pos] = mapped[pos].add_ref(coeff);
                }
            }
            combined_eqs.push((mapped, rhs.clone()));
        }
    }
    let merged_patch = AriadnePatchInput {
        patch_id: "global_direct".to_owned(),
        var_indices: all_vars,
        equations: combined_eqs,
    };
    let summary = eliminate_local_patch(&merged_patch, &internal_vars, &public_vars, zero, limits)?;
    let root_vars = summary.public_vars.clone();
    let root_equations = summary.public_equations.clone();
    let root_inconsistent = summary.public_inconsistent;
    let root_inconsistency_cert = summary.inconsistency_cert.clone();
    Ok(AriadneTreeResult {
        tree: AriadneMergeNode::Leaf(0),
        leaf_summaries: vec![summary],
        merge_summaries: Vec::new(),
        root_vars,
        root_equations,
        root_inconsistent,
        root_inconsistency_cert,
        tree_depth: 1,
    })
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
    let ac = AriadneCacheCtx {
        ctx,
        var_names: &prep.var_names,
        zero,
        limits,
    };
    let mut leaf_summaries = Vec::with_capacity(prep.patches.len());
    for (patch, (x_vars, z_vars)) in prep.patches.iter().zip(parts) {
        leaf_summaries.push(eliminate_leaf_cached(&ac, patch, x_vars, z_vars, stats)?);
    }
    let pub_lists: Vec<Vec<usize>> = leaf_summaries
        .iter()
        .map(|s| s.public_vars.clone())
        .collect();
    let tree = build_merge_tree_cached(&ac, &pub_lists, candidate_set, stats)?;
    let mut merge_summaries = Vec::new();
    let (root_summary, depth) =
        eval_merge_cached(&ac, &tree, &leaf_summaries, &mut merge_summaries, stats)?;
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

fn eval_merge_cached<C: AriadneCoeff>(
    ac: &AriadneCacheCtx<'_, C>,
    node: &AriadneMergeNode,
    leaves: &[AriadneLocalSummary<C>],
    merge_out: &mut Vec<AriadneLocalSummary<C>>,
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
                let (s, d) = eval_merge_cached(ac, ch, leaves, merge_out, stats)?;
                max_d = max_d.max(d);
                ch_sums.push(s);
            }
            let sum =
                synthesize_merge_cached(ac, id, &ch_sums, eliminated_vars, public_vars, stats)?;
            merge_out.push(sum.clone());
            Ok((sum, max_d + 1))
        }
    }
}

fn collect_param_vars_in_poly(
    pe: &archsig_shigure::ir::term::PolyExpr,
    out: &mut BTreeSet<String>,
) {
    let mut states = BTreeSet::new();
    let mut args = BTreeSet::new();
    let mut params = BTreeSet::new();
    pe.collect_vars(&mut states, &mut args, &mut params);
    out.extend(states);
    out.extend(args);
    out.extend(params);
}
