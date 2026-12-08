//! アリアドネ局所消去・木分解合成・双対極小範囲（第11章 定理11.7・11.8）のコンパイラ接続。
//!
//! - `cost == 0` スロットを常時許容内部/共有変数、`cost > 0` スロットを候補辺 $\mathsf E$ として抽出し、
//!   第 2 段 IR 部分グラフ DAG キャッシュ（`ariadne_cache`）経由で局所消去と木合成を行う。
//! - `--no-cache` 実行時と stdout / `evidence.json` が 1 バイト単位で完全一致するよう、
//!   キャッシュ命中統計は出力封筒・証跡 JSON へ一切含めない。

use crate::poly_lower::{polys_to_affine_rows, scalar_from_typed_ir_value};
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, eval_err_to_ir, finalize_compute_outcome, finalize_interrupted,
};
use crate::solve::SolveRequest;
use crate::solve::algebraic_finalize::{
    DomainDispatchCtx, EstablishedArgs, RefutedDiagArgs, SilenceArgs, algebra_err_to_eval_err,
    finalize_candidates_established, finalize_refuted_with_diagnosis, finalize_silence,
    handle_alg_error,
};
use crate::solve::ariadne_cache::{
    AriadneCoeff, SubgraphCacheStats, eliminate_leaf_cached, synthesize_merge_cached,
};
use crate::solve::lower::LoweredSolveProblem;
use crate::solve::restore::restore_and_reeval_candidate;
use archsig_eval::EvalError;
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    ApplicabilityCheck, BackendKind, EvidenceDoc, HumanGate, IrChange, IrResult, NextAction,
    ProofScopeKind, ResponseEnvelope, UndeterminedCode, Verdict, WireJson,
};
use archsig_shigure::algebra::ariadne::{
    AriadneLocalSummary, AriadneMergeNode, AriadnePatchInput, AriadneTreeResult,
    build_ariadne_merge_tree, partition_patch_vars, recover_global_kernel_basis,
    recover_global_solution, verify_ariadne_global_solution,
};
use archsig_shigure::algebra::ariadne_dual::{AriadneDualClassification, compute_dual_minimal_scopes};
use archsig_shigure::algebra::artin::{AffineSolutionField, solve_affine_field};
use archsig_shigure::algebra::poly::{AlgebraError, Poly, VarOrder};
use archsig_shigure::algebra::scalar::{FpElem, Rat, RingCoeff};
use archsig_shigure::ir::provenance::MathClause;
use archsig_shigure::ir::term::ScalarLit;
use std::collections::{BTreeMap, BTreeSet};

/// 候補辺変数 $y_e = w_e - v_0$ と元探索変数 $x_r = \alpha y_e + \beta$ の対応。
#[derive(Clone, Debug)]
struct EdgeVarShift<C: RingCoeff> {
    var_idx: usize,
    alpha: C,
    beta: C,
}

#[derive(Clone, Debug)]
pub(crate) struct PreparedAriadne<C: RingCoeff> {
    pub(crate) patches: Vec<AriadnePatchInput<C>>,
    pub(crate) candidate_vars: Vec<usize>,
    candidate_labels: Vec<String>,
    shifts: Vec<EdgeVarShift<C>>,
    var_names: Vec<String>,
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
) -> IrResult<Option<(ResponseEnvelope, EvidenceDoc, SubgraphCacheStats)>> {
    let ctx = dctx.ctx;
    let prob = dctx.prob;
    let num_vars = dctx.var_order.len();
    if num_vars == 0 || eqs.is_empty() || !eqs.iter().all(Poly::is_affine) {
        return Ok(None);
    }

    let require_candidates = from_optimize_scope || has_heterogeneous_allow_costs(prob);
    let Some(prep) = prepare_ariadne_problem(ctx, prob, eqs, dctx.var_order, require_candidates, zero)
    else {
        return Ok(None);
    };

    let limits = ctx.ir.limits.clone();
    let cand_set: BTreeSet<usize> = prep.candidate_vars.iter().copied().collect();
    let parts = partition_patch_vars(&prep.patches, &cand_set);
    let total_internal: usize = parts.iter().map(|(x, _)| x.len()).sum();
    if prep.patches.len() < 2 || total_internal == 0 {
        return Ok(None);
    }

    let mut stats = SubgraphCacheStats::default();
    let tree_res = match run_cached_tree(ctx, &prep, &parts, &cand_set, zero, &limits, &mut stats) {
        Ok(tr) => tr,
        Err(AlgebraError::Cancelled { signal, detail }) => {
            let env = finalize_interrupted(
                ctx,
                "solve",
                dctx.canon,
                signal,
                detail,
                vec![BackendKind::ShigureSolve],
                dctx.inputs_doc.clone(),
            )?;
            return Ok(Some((env.0, env.1, stats)));
        }
        Err(e) => {
            let out = handle_alg_error(dctx, BackendKind::ShigureSolve, e)?;
            return Ok(Some((out.0, out.1, stats)));
        }
    };

    if !prep.candidate_vars.is_empty() {
        let out = finish_dual_scope_classification(
            dctx,
            &prep,
            &tree_res,
            zero,
            &limits,
            from_optimize_scope,
        )?;
        return Ok(Some((out.0, out.1, stats)));
    }

    let out = finish_plain_ariadne_solve(dctx, &prep, &tree_res, zero, &limits)?;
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
        ("optimize", WireJson::Arr(vec![WireJson::Str("scope".to_owned())])),
    ]);
    let var_order = VarOrder::new(prob.search_vars.clone())
        .map_err(|e| archsig_ir::IrError::invalid("var_order", e.to_string()))?;
    let bindings = archsig_shigure::algebra::ExprBindings::params_only(&var_order);
    let max_cands = req.max_candidates.unwrap_or(8).max(1);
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
            let Ok((eqs_q, ineqs_q, invs_q)) =
                crate::solve::algebraic_finalize::expand_q_polys(ctx, prob, &bindings)
            else {
                return Ok(None);
            };
            if !ineqs_q.is_empty() || !invs_q.is_empty() {
                return Ok(None);
            }
            if let Some((envelope, evidence, cache_stats)) =
                try_ariadne_solve(&dctx, &eqs_q, &Rat::zero(), true)?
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
            let Ok((eqs_fp, invs_fp)) =
                crate::solve::algebraic_finalize::expand_fp_polys(ctx, prob, &bindings, modulus)
            else {
                return Ok(None);
            };
            if !invs_fp.is_empty() {
                return Ok(None);
            }
            let Some(zero_fp) = FpElem::zero(modulus.clone()) else {
                return Ok(None);
            };
            if let Some((envelope, evidence, cache_stats)) =
                try_ariadne_solve(&dctx, &eqs_fp, &zero_fp, true)?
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
    let has_zero = prob.allow_slots.iter().any(|s| s.cost.num.sign() == num_bigint::Sign::NoSign);
    let has_pos = prob.allow_slots.iter().any(|s| s.cost.num.sign() == num_bigint::Sign::Plus);
    has_zero && has_pos
}

fn prepare_ariadne_problem<C: AriadneCoeff>(
    ctx: &CompileCtx<'_>,
    prob: &LoweredSolveProblem,
    eqs: &[Poly<C>],
    var_order: &VarOrder,
    extract_candidates: bool,
    zero: &C,
) -> Option<PreparedAriadne<C>> {
    let n = var_order.len();
    let var_names = var_order.vars().to_vec();
    let (mut mat, mut rhs) = polys_to_affine_rows(eqs, n, zero);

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
            if let Ok(poly) = zero.poly_from_expr(
                &slot.post_poly,
                &archsig_shigure::algebra::ExprBindings::params_only(var_order),
            ) && poly.is_affine()
            {
                let (row, neg_c) = crate::poly_lower::affine_row_from_poly(&poly, n, zero);
                let c_r = row[vi].clone();
                if let Some(alpha) = c_r.coeff_inv() {
                    let b_r = neg_c.neg_ref();
                    slot_expr_vars[si] = Some((vi, alpha, b_r));
                }
            }
        }
    }

    if extract_candidates {
        for (si, slot) in prob.allow_slots.iter().enumerate() {
            if slot.cost.num.sign() != num_bigint::Sign::Plus {
                continue;
            }
            let &(vi, ref alpha, ref b_r) = slot_expr_vars[si].as_ref()?;
            if var_slot_map.get(&vi).is_some_and(|xs| xs.len() > 1) {
                return None;
            }
            let baseline = slot.baseline.as_ref()?;
            let v0_lit = scalar_from_typed_ir_value(baseline, &slot.field_ty, &prob.domain)?;
            let v0 = zero.lit_to_coeff(&v0_lit)?;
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
        return None;
    }
    Some(PreparedAriadne {
        patches,
        candidate_vars,
        candidate_labels,
        shifts,
        var_names,
    })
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
                var_subject.entry(vi).or_insert_with(|| slot.subject_id.clone());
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
                            && var_type_field.get(vi).is_some_and(|tf| pfields.contains(tf))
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
) -> Result<AriadneTreeResult<C>, AlgebraError> {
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
    let pub_lists: Vec<Vec<usize>> = leaf_summaries.iter().map(|s| s.public_vars.clone()).collect();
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
) -> Result<(AriadneLocalSummary<C>, usize), AlgebraError> {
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

fn finish_dual_scope_classification<C: AriadneCoeff>(
    dctx: &DomainDispatchCtx<'_>,
    prep: &PreparedAriadne<C>,
    tree_res: &AriadneTreeResult<C>,
    zero: &C,
    limits: &archsig_shigure::limits::ShigureLimits,
    from_optimize_scope: bool,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let total_vars = prep.var_names.len();
    let cls = match crate::shigure_bridge::run_shigure_guarded(dctx.ctx.ir, dctx.ctx.control, || {
        compute_dual_minimal_scopes(
            &prep.patches,
            tree_res,
            &prep.candidate_vars,
            total_vars,
            zero,
            limits,
        )
    }) {
        Ok(Ok(c)) => c,
        Ok(Err(e)) => return handle_alg_error(dctx, BackendKind::ShigureSolve, e),
        Err(EvalError::Interrupted { signal, detail }) => {
            return finalize_interrupted(
                dctx.ctx,
                "solve",
                dctx.canon,
                signal,
                detail,
                vec![BackendKind::ShigureSolve],
                dctx.inputs_doc.clone(),
            );
        }
        Err(e) => return Err(eval_err_to_ir(e)),
    };

    let cert_json = ariadne_cert_json(prep, tree_res, Some(&cls));
    let mut certs = BTreeMap::new();
    certs.insert("ariadne".to_owned(), cert_json);

    let mut backends = vec![BackendKind::ShigureSolve, BackendKind::Preservation];
    if from_optimize_scope {
        backends.push(BackendKind::RepairObs);
    }

    if cls.globally_infeasible || cls.minimal_scopes.is_empty() {
        return finalize_refuted_with_diagnosis(
            dctx,
            RefutedDiagArgs {
                backends,
                eqs_q: &[],
                z_affine: None,
                has_open_conditions: false,
                has_ineq: false,
                certs,
                findings: Vec::new(),
                summary: format!(
                    "{}: Ariadne dual classification found no feasible scope (coker dim={})",
                    dctx.prob.change_qname, cls.cokernel_dim
                ),
            },
        );
    }

    let mut cands = Vec::with_capacity(cls.minimal_scopes.len());
    for (idx, sc) in cls.minimal_scopes.iter().enumerate() {
        if idx >= dctx.max_cands && !from_optimize_scope {
            break;
        }
        let unshifted = unshift_solution(&sc.global_solution, &prep.shifts);
        let pmap: BTreeMap<String, ScalarLit> = prep
            .var_names
            .iter()
            .zip(&unshifted)
            .map(|(n, v)| (n.clone(), v.to_scalar_lit()))
            .collect();
        let restored = match restore_and_reeval_candidate(dctx.ctx, dctx.prob, idx, &pmap) {
            Ok(c) => c,
            Err(EvalError::Interrupted { signal, detail }) => {
                return finalize_interrupted(
                    dctx.ctx,
                    "solve",
                    dctx.canon,
                    signal,
                    detail,
                    backends,
                    dctx.inputs_doc.clone(),
                );
            }
            Err(e) => return Err(eval_err_to_ir(e)),
        };
        if !restored.reeval_ok {
            return finalize_silence(SilenceArgs {
                ctx: dctx.ctx,
                change_qname: &dctx.prob.change_qname,
                canon: dctx.canon,
                cache_key: dctx.cache_key,
                backends,
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: format!(
                    "Ariadne recovered solution failed reevaluation: {}",
                    restored.detail_msg
                ),
                acts: Vec::new(),
                inputs_doc: dctx.inputs_doc.clone(),
            });
        }
        let mut entry = restored.entry;
        if from_optimize_scope {
            let scope_edges: Vec<WireJson> = sc
                .scope_edges
                .iter()
                .map(|&ei| WireJson::Str(prep.candidate_labels[ei].clone()))
                .collect();
            let scope_id = if sc.scope_edges.is_empty() {
                "scope_empty".to_owned()
            } else {
                let parts: Vec<&str> = sc
                    .scope_edges
                    .iter()
                    .map(|&ei| prep.candidate_labels[ei].as_str())
                    .collect();
                format!("ariadne_min_{idx}:{}", parts.join("+"))
            };
            let WireJson::Obj(ref mut obj) = entry.payload else {
                unreachable!("restore_and_reeval_candidate emits Obj");
            };
            obj.insert("scope_id".to_owned(), WireJson::Str(scope_id.clone()));
            obj.insert("edges".to_owned(), WireJson::Arr(scope_edges));
            obj.insert(
                "scope_cost".to_owned(),
                WireJson::Str(entry.cost.clone().unwrap_or_else(|| "0".to_owned())),
            );
            entry.label = format!("{} (cost={})", scope_id, entry.cost.as_deref().unwrap_or("0"));
        }
        cands.push(entry);
    }

    let next_actions = if cands.len() > 1 {
        vec![NextAction::AskHuman {
            gate: HumanGate::ChooseAmongSolutions,
            options: (0..cands.len()).map(|i| format!("#{i}")).collect(),
            reason: "multiple inclusion-minimal repairable scopes exist; choose one to apply"
                .to_owned(),
        }]
    } else {
        Vec::new()
    };

    finalize_compute_outcome(
        dctx.ctx,
        dctx.cache_key,
        ComputeOutcomeArgs {
            command: "solve",
            canonical_args: dctx.canon,
            verdict: Verdict::Established,
            interrupt_kind: None,
            summary: format!(
                "{}: Ariadne found {} inclusion-minimal repairable scope(s) across {} patches",
                dctx.prob.change_qname,
                cls.minimal_scopes.len(),
                prep.patches.len()
            ),
            findings: Vec::new(),
            candidates: cands,
            missing_slots: Vec::new(),
            next_actions,
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: backends,
            applicability_satisfied: true,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: true,
            caveat: "Ariadne local elimination + dual minimal hitting-set scopes with independent reevaluation".to_owned(),
            applicability_checks: vec![ApplicabilityCheck {
                name: "ariadne_local_elim_and_dual".to_owned(),
                passed: cls.verified,
                detail: format!(
                    "{} patches, tree depth {}, {} minimal scope(s)",
                    prep.patches.len(),
                    tree_res.tree_depth,
                    cls.minimal_scopes.len()
                ),
            }],
            certificates: certs,
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
            inputs_doc: dctx.inputs_doc.clone(),
        },
    )
}

fn finish_plain_ariadne_solve<C: AriadneCoeff>(
    dctx: &DomainDispatchCtx<'_>,
    prep: &PreparedAriadne<C>,
    tree_res: &AriadneTreeResult<C>,
    zero: &C,
    _limits: &archsig_shigure::limits::ShigureLimits,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let mut certs = BTreeMap::new();
    certs.insert("ariadne".to_owned(), ariadne_cert_json(prep, tree_res, None));
    if tree_res.root_inconsistent {
        return finalize_refuted_with_diagnosis(
            dctx,
            RefutedDiagArgs {
                backends: vec![BackendKind::ShigureSolve, BackendKind::Preservation],
                eqs_q: &[],
                z_affine: None,
                has_open_conditions: false,
                has_ineq: false,
                certs,
                findings: Vec::new(),
                summary: format!(
                    "{}: Ariadne tree synthesis proved global system inconsistent",
                    dctx.prob.change_qname
                ),
            },
        );
    }

    let r_n = tree_res.root_vars.len();
    let r_mat: Vec<Vec<C>> = tree_res.root_equations.iter().map(|(r, _)| r.clone()).collect();
    let r_rhs: Vec<C> = tree_res.root_equations.iter().map(|(_, b)| b.clone()).collect();
    let root_sol = solve_affine_field(&r_mat, &r_rhs, r_n, zero)
        .map_err(|e| eval_err_to_ir(algebra_err_to_eval_err(e)))?;

    match root_sol {
        AffineSolutionField::Inconsistent { .. } => finalize_refuted_with_diagnosis(
            dctx,
            RefutedDiagArgs {
                backends: vec![BackendKind::ShigureSolve, BackendKind::Preservation],
                eqs_q: &[],
                z_affine: None,
                has_open_conditions: false,
                has_ineq: false,
                certs,
                findings: Vec::new(),
                summary: format!(
                    "{}: Ariadne root system has no solution",
                    dctx.prob.change_qname
                ),
            },
        ),
        AffineSolutionField::Consistent {
            particular,
            kernel_basis,
            ..
        } => {
            let total = prep.var_names.len();
            let g_part = recover_global_solution(tree_res, total, &particular, zero)
                .map_err(|e| eval_err_to_ir(algebra_err_to_eval_err(e)))?;
            let g_ker = recover_global_kernel_basis(tree_res, total, &kernel_basis, zero)
                .map_err(|e| eval_err_to_ir(algebra_err_to_eval_err(e)))?;
            if !verify_ariadne_global_solution(&prep.patches, &g_part, zero) {
                return finalize_silence(SilenceArgs {
                    ctx: dctx.ctx,
                    change_qname: &dctx.prob.change_qname,
                    canon: dctx.canon,
                    cache_key: dctx.cache_key,
                    backends: vec![BackendKind::ShigureSolve],
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail: "Ariadne global recovery failed equation recheck".to_owned(),
                    acts: Vec::new(),
                    inputs_doc: dctx.inputs_doc.clone(),
                });
            }
            let pmap: BTreeMap<String, ScalarLit> = prep
                .var_names
                .iter()
                .zip(&g_part)
                .map(|(n, v)| (n.clone(), v.to_scalar_lit()))
                .collect();
            finalize_candidates_established(
                dctx,
                EstablishedArgs {
                    backends: vec![BackendKind::ShigureSolve, BackendKind::Preservation],
                    param_sets: vec![pmap],
                    has_freedom: !g_ker.is_empty(),
                    certs,
                    findings: Vec::new(),
                    summary: format!(
                        "{}: Ariadne local elimination solved {} patches cleanly (kernel_dim={})",
                        dctx.prob.change_qname,
                        prep.patches.len(),
                        g_ker.len()
                    ),
                },
            )
        }
    }
}

fn unshift_solution<C: RingCoeff>(sol: &[C], shifts: &[EdgeVarShift<C>]) -> Vec<C> {
    let mut out = sol.to_vec();
    for s in shifts {
        out[s.var_idx] = s.alpha.mul_ref(&sol[s.var_idx]).add_ref(&s.beta);
    }
    out
}

fn ariadne_cert_json<C: AriadneCoeff>(
    prep: &PreparedAriadne<C>,
    tree_res: &AriadneTreeResult<C>,
    cls: Option<&AriadneDualClassification<C>>,
) -> WireJson {
    let eliminated_total: usize = tree_res
        .leaf_summaries
        .iter()
        .map(|s| s.internal_vars.len())
        .sum::<usize>()
        + tree_res
            .merge_summaries
            .iter()
            .map(|s| s.internal_vars.len())
            .sum::<usize>();
    let mut fields = vec![
        (
            "clauses",
            WireJson::Arr(vec![
                WireJson::Str(MathClause::AatCh11Thm11Dot6.stable_id().to_owned()),
                WireJson::Str(MathClause::AatCh11Thm11Dot7.stable_id().to_owned()),
                WireJson::Str(MathClause::AatCh11Thm11Dot8.stable_id().to_owned()),
            ]),
        ),
        ("patch_count", WireJson::Nat(prep.patches.len() as u64)),
        ("tree_depth", WireJson::Nat(tree_res.tree_depth as u64)),
        (
            "eliminated_internal_vars",
            WireJson::Nat(eliminated_total as u64),
        ),
        ("root_vars", WireJson::Nat(tree_res.root_vars.len() as u64)),
        (
            "algorithm",
            WireJson::Str("ariadne_local_elimination".to_owned()),
        ),
    ];
    if let Some(c) = cls {
        fields.push(("globally_infeasible", WireJson::Bool(c.globally_infeasible)));
        fields.push(("cokernel_dim", WireJson::Nat(c.cokernel_dim as u64)));
        let scs = c
            .minimal_scopes
            .iter()
            .map(|sc| {
                WireJson::Arr(
                    sc.scope_edges
                        .iter()
                        .map(|&ei| WireJson::Str(prep.candidate_labels[ei].clone()))
                        .collect(),
                )
            })
            .collect();
        fields.push(("minimal_scopes", WireJson::Arr(scs)));
        let obs = c
            .obstruction_hyperedges
            .iter()
            .map(|ob| {
                WireJson::obj([
                    (
                        "support_edges",
                        WireJson::Arr(
                            ob.support_edges
                                .iter()
                                .map(|&ei| WireJson::Str(prep.candidate_labels[ei].clone()))
                                .collect(),
                        ),
                    ),
                    ("verified", WireJson::Bool(ob.verified)),
                ])
            })
            .collect();
        fields.push(("obstruction_hyperedges", WireJson::Arr(obs)));
        fields.push(("verified", WireJson::Bool(c.verified)));
    }
    WireJson::obj(fields)
}

fn collect_param_vars_in_poly(pe: &archsig_shigure::ir::term::PolyExpr, out: &mut BTreeSet<String>) {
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
