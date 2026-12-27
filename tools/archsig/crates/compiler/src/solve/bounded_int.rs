//! 有界整数・差分不等式ソルバ（Issue `#6249` A 案 / PRD C1）。
//!
//! `Z` 係数域で差分不等式（`x_i - x_j <= c`、厳密不等式は整数性により `c - 1`）、
//! 単変数上下限（`a * x_i <= b`）、および一般アフィン等式・不等式の連言を扱い、
//! 1. `BigInt` 差分グラフ Bellman–Ford 閉包（負閉路の厳密反証＋上下限導出）
//! 2. 一般アフィン等式・不等式に対する不動点区間伝播
//! 3. 全変数の有限有界性検査（未閉じ無限解系は fail-closed `IntegerInequalityOutOfScope`）
//! 4. 動的枝刈り付き有限列挙（`max_enum_points` / 協調中断検査）
//! 5. 通常 Evaluator による全件独立再検査（`CandidateSpace` と `SolutionSet` の厳密分離）
//!
//! 以上を厳密かつ決定論的に実行する。

use crate::shigure_bridge::{
    ComputeOutcomeArgs, finalize_compute_outcome, finalize_interrupted, run_shigure_guarded,
};
use crate::solve::algebraic_finalize::{
    DomainDispatchCtx, RefutedDiagArgs, SilenceArgs, finalize_refuted_with_diagnosis,
    finalize_silence, handle_alg_error, lift_poly_z_to_q,
};
use crate::solve::restore::{
    bigint_slice_to_param_map, restore_and_reeval_candidate, sort_and_reindex_candidates,
};
use archsig_common::control::{Checkpoint, Control, Signal};
use archsig_eval::EvalError;
use archsig_ir::{
    ApplicabilityCheck, BackendKind, EvidenceDoc, Finding, HumanGate, IrResult, NextAction,
    ProofScopeKind, ResourceLimitInfo, ResponseEnvelope, UndeterminedCode, Verdict, WireJson,
};
use archsig_shigure::algebra::poly::{AlgebraError, Poly, VarOrder};
use archsig_shigure::algebra::scalar::Rat;
use archsig_shigure::limits::{ShigureLimits, ShigureLimitsExt};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{Signed, Zero};
use std::collections::BTreeMap;

/// `sum_i coeffs[i] * x_i <= rhs`
#[derive(Clone, Debug)]
struct LinIneqZ {
    label: String,
    coeffs: Vec<BigInt>,
    rhs: BigInt,
}

/// `sum_i coeffs[i] * x_i == rhs`
#[derive(Clone, Debug)]
struct LinEqZ {
    coeffs: Vec<BigInt>,
    rhs: BigInt,
}

/// 差分グラフ辺: `x_to - x_from <= weight`（`0` は仮想零点 `x_0 = 0`、`i + 1` が変数 `x_i`）。
#[derive(Clone, Debug)]
struct DiffEdge {
    from: usize,
    to: usize,
    weight: BigInt,
    label: String,
}

#[derive(Debug)]
pub(crate) enum BoundedIntSolveOutcome {
    Solutions {
        solutions: Vec<Vec<BigInt>>,
        derived_bounds: Vec<(BigInt, BigInt)>,
        box_cardinality: BigInt,
    },
    Infeasible {
        reason: String,
        witness: WireJson,
    },
    OutOfScope {
        detail: String,
    },
    LimitExceeded {
        limit_info: ResourceLimitInfo,
        detail: String,
    },
    Interrupted {
        signal: Signal,
        detail: String,
    },
}

/// 純粋有界整数・差分不等式ソルバ本体（`solve` 本体および `coalgebra_solve` 枝求解で共用）。
pub(crate) fn solve_bounded_int_system(
    eqs_z: &[Poly<BigInt>],
    ineqs_z: &[(Poly<BigInt>, bool, String)],
    var_order: &VarOrder,
    limits: &ShigureLimits,
    control: &Control,
) -> Result<BoundedIntSolveOutcome, AlgebraError> {
    let n = var_order.len();
    let var_names = var_order.vars();

    let mut lin_eqs: Vec<LinEqZ> = Vec::with_capacity(eqs_z.len());
    let mut lin_ineqs: Vec<LinIneqZ> = Vec::with_capacity(ineqs_z.len() + eqs_z.len() * 2);

    for (idx, p) in eqs_z.iter().enumerate() {
        let Some((coeffs, rhs)) = p.try_affine_row(n) else {
            return Ok(BoundedIntSolveOutcome::OutOfScope {
                detail: "non-affine integer equality is outside bounded difference/affine integer solver"
                    .to_owned(),
            });
        };
        limits.check_bigint_bits(&rhs, "bounded_int_eq")?;
        for c in &coeffs {
            limits.check_bigint_bits(c, "bounded_int_eq")?;
        }
        let label = format!("eq_{idx}");
        if coeffs.iter().all(BigInt::is_zero) {
            if !rhs.is_zero() {
                return Ok(BoundedIntSolveOutcome::Infeasible {
                    reason: format!("constant equality contradiction in `{label}` (0 == {rhs})"),
                    witness: WireJson::obj([
                        ("kind", WireJson::Str("constant_contradiction".to_owned())),
                        ("constraint", WireJson::Str(label)),
                        ("rhs", WireJson::Str(rhs.to_string())),
                    ]),
                });
            }
            continue;
        }
        // 単一等式の GCD 可除性チェック
        let g = coeffs
            .iter()
            .fold(BigInt::zero(), |acc, c| acc.gcd(&c.abs()));
        if !g.is_zero() && !rhs.is_multiple_of(&g) {
            return Ok(BoundedIntSolveOutcome::Infeasible {
                reason: format!("gcd({label})={g} does not divide rhs={rhs}"),
                witness: WireJson::obj([
                    ("kind", WireJson::Str("gcd_indivisible".to_owned())),
                    ("constraint", WireJson::Str(label)),
                    ("gcd", WireJson::Str(g.to_string())),
                    ("rhs", WireJson::Str(rhs.to_string())),
                ]),
            });
        }
        lin_eqs.push(LinEqZ {
            coeffs: coeffs.clone(),
            rhs: rhs.clone(),
        });
        lin_ineqs.push(LinIneqZ {
            label: format!("{label}_le"),
            coeffs: coeffs.clone(),
            rhs: rhs.clone(),
        });
        lin_ineqs.push(LinIneqZ {
            label: format!("{label}_ge"),
            coeffs: coeffs.iter().map(|c| -c).collect(),
            rhs: -rhs,
        });
    }

    for (p, strict, label) in ineqs_z {
        let Some((coeffs, raw_rhs)) = p.try_affine_row(n) else {
            return Ok(BoundedIntSolveOutcome::OutOfScope {
                detail: "non-affine integer inequality is outside bounded difference/affine integer solver"
                    .to_owned(),
            });
        };
        let rhs = if *strict {
            raw_rhs - BigInt::from(1)
        } else {
            raw_rhs
        };
        limits.check_bigint_bits(&rhs, "bounded_int_ineq")?;
        for c in &coeffs {
            limits.check_bigint_bits(c, "bounded_int_ineq")?;
        }
        if coeffs.iter().all(BigInt::is_zero) {
            if rhs.is_negative() {
                return Ok(BoundedIntSolveOutcome::Infeasible {
                    reason: format!("constant inequality contradiction in `{label}` (0 <= {rhs})"),
                    witness: WireJson::obj([
                        ("kind", WireJson::Str("constant_contradiction".to_owned())),
                        ("constraint", WireJson::Str(label.clone())),
                        ("rhs", WireJson::Str(rhs.to_string())),
                    ]),
                });
            }
            continue;
        }
        lin_ineqs.push(LinIneqZ {
            label: label.clone(),
            coeffs,
            rhs,
        });
    }

    if n == 0 {
        return Ok(BoundedIntSolveOutcome::Solutions {
            solutions: vec![Vec::new()],
            derived_bounds: Vec::new(),
            box_cardinality: BigInt::from(1),
        });
    }

    // 1. 差分グラフ辺を抽出する（単変数 a*x_i <= b およびスケール差分 a*x_i - a*x_j <= b）
    let mut diff_edges: Vec<DiffEdge> = Vec::new();
    for ineq in &lin_ineqs {
        let nz: Vec<(usize, &BigInt)> = ineq
            .coeffs
            .iter()
            .enumerate()
            .filter(|(_, c)| !c.is_zero())
            .collect();
        match nz.as_slice() {
            [(i, a)] => {
                if a.is_positive() {
                    // a * x_i <= rhs => x_i - x_0 <= floor(rhs / a)
                    let w = ineq.rhs.div_floor(a);
                    diff_edges.push(DiffEdge {
                        from: 0,
                        to: i + 1,
                        weight: w,
                        label: ineq.label.clone(),
                    });
                } else {
                    // (-p) * x_i <= rhs => p * x_i >= -rhs => x_i >= ceil((-rhs)/p) => x_0 - x_i <= -ceil((-rhs)/p)
                    let p = -(*a);
                    let lb_val = (-&ineq.rhs).div_ceil(&p);
                    diff_edges.push(DiffEdge {
                        from: i + 1,
                        to: 0,
                        weight: -lb_val,
                        label: ineq.label.clone(),
                    });
                }
            }
            [(i, a), (j, b)] if **a == -(*b) => {
                if a.is_positive() {
                    // a * (x_i - x_j) <= rhs => x_i - x_j <= floor(rhs / a)
                    let w = ineq.rhs.div_floor(a);
                    diff_edges.push(DiffEdge {
                        from: j + 1,
                        to: i + 1,
                        weight: w,
                        label: ineq.label.clone(),
                    });
                } else {
                    // b > 0, b * (x_j - x_i) <= rhs => x_j - x_i <= floor(rhs / b)
                    let w = ineq.rhs.div_floor(b);
                    diff_edges.push(DiffEdge {
                        from: i + 1,
                        to: j + 1,
                        weight: w,
                        label: ineq.label.clone(),
                    });
                }
            }
            _ => {}
        }
    }

    // 2. Bellman-Ford による負閉路検出（単変数上下限がなくても差分矛盾を即反証できる）
    if let Some(cycle_witness) = detect_negative_cycle(n + 1, &diff_edges, limits, control)? {
        return Ok(cycle_witness);
    }

    // 3. 仮想零点 x_0 = 0 からの最短路で初期上下限を導出する
    let (mut lb, mut ub) = derive_bounds_from_diff_graph(n, &diff_edges, limits, control)?;

    // 4. 差分辺 + 一般アフィン等式・不等式に対する不動点区間伝播
    const MAX_PROP_ROUNDS: usize = 256;
    for _ in 0..MAX_PROP_ROUNDS {
        if let Err(sig) = control.checkpoint(Checkpoint::FiniteIteration) {
            return Ok(BoundedIntSolveOutcome::Interrupted {
                signal: sig,
                detail: "bounded integer bound propagation cancelled".to_owned(),
            });
        }
        let mut changed = false;

        // 差分辺伝播
        for e in &diff_edges {
            if e.from == 0 && e.to > 0 {
                let i = e.to - 1;
                if tighten_ub(&mut ub[i], &e.weight) {
                    changed = true;
                }
            } else if e.to == 0 && e.from > 0 {
                let i = e.from - 1;
                let cand_lb = -&e.weight;
                if tighten_lb(&mut lb[i], &cand_lb) {
                    changed = true;
                }
            } else if e.from > 0 && e.to > 0 {
                let j = e.from - 1;
                let i = e.to - 1;
                if let Some(uj) = ub[j].clone() {
                    let cand = uj + &e.weight;
                    limits.check_bigint_bits(&cand, "bounded_int_prop")?;
                    if tighten_ub(&mut ub[i], &cand) {
                        changed = true;
                    }
                }
                if let Some(li) = lb[i].clone() {
                    let cand = li - &e.weight;
                    limits.check_bigint_bits(&cand, "bounded_int_prop")?;
                    if tighten_lb(&mut lb[j], &cand) {
                        changed = true;
                    }
                }
            }
        }

        // 一般アフィン不等式・等式の区間伝播
        for ineq in &lin_ineqs {
            let mut missing_count = 0usize;
            let mut missing_idx = 0usize;
            let mut min_sum = BigInt::zero();
            for (k, a) in ineq.coeffs.iter().enumerate() {
                if a.is_zero() {
                    continue;
                }
                let term_min = if a.is_positive() {
                    lb[k].as_ref().map(|l| a * l)
                } else {
                    ub[k].as_ref().map(|u| a * u)
                };
                match term_min {
                    Some(v) => {
                        min_sum += v;
                        limits.check_bigint_bits(&min_sum, "bounded_int_prop")?;
                    }
                    None => {
                        missing_count += 1;
                        missing_idx = k;
                    }
                }
            }
            if missing_count == 0 {
                if min_sum > ineq.rhs {
                    return Ok(BoundedIntSolveOutcome::Infeasible {
                        reason: format!(
                            "interval contradiction on `{}` (min_lhs={min_sum} > rhs={})",
                            ineq.label, ineq.rhs
                        ),
                        witness: WireJson::obj([
                            ("kind", WireJson::Str("interval_contradiction".to_owned())),
                            ("constraint", WireJson::Str(ineq.label.clone())),
                            ("min_lhs", WireJson::Str(min_sum.to_string())),
                            ("rhs", WireJson::Str(ineq.rhs.to_string())),
                        ]),
                    });
                }
                for (j, a) in ineq.coeffs.iter().enumerate() {
                    if a.is_zero() {
                        continue;
                    }
                    let term_j = if a.is_positive() {
                        a * lb[j].as_ref().expect("bound present")
                    } else {
                        a * ub[j].as_ref().expect("bound present")
                    };
                    let rem = &ineq.rhs - (&min_sum - term_j);
                    limits.check_bigint_bits(&rem, "bounded_int_prop")?;
                    if a.is_positive() {
                        let cand_ub = rem.div_floor(a);
                        if tighten_ub(&mut ub[j], &cand_ub) {
                            changed = true;
                        }
                    } else {
                        let p = -a;
                        let cand_lb = (-rem).div_ceil(&p);
                        if tighten_lb(&mut lb[j], &cand_lb) {
                            changed = true;
                        }
                    }
                }
            } else if missing_count == 1 {
                let a = &ineq.coeffs[missing_idx];
                let rem = &ineq.rhs - &min_sum;
                limits.check_bigint_bits(&rem, "bounded_int_prop")?;
                if a.is_positive() {
                    let cand_ub = rem.div_floor(a);
                    if tighten_ub(&mut ub[missing_idx], &cand_ub) {
                        changed = true;
                    }
                } else {
                    let p = -a;
                    let cand_lb = (-rem).div_ceil(&p);
                    if tighten_lb(&mut lb[missing_idx], &cand_lb) {
                        changed = true;
                    }
                }
            }
        }

        // 空区間検査
        for i in 0..n {
            if let (Some(l), Some(u)) = (&lb[i], &ub[i])
                && l > u
            {
                return Ok(BoundedIntSolveOutcome::Infeasible {
                    reason: format!("empty integer interval for `{}`: [{l}, {u}]", var_names[i]),
                    witness: WireJson::obj([
                        ("kind", WireJson::Str("empty_interval".to_owned())),
                        ("variable", WireJson::Str(var_names[i].clone())),
                        ("lower_bound", WireJson::Str(l.to_string())),
                        ("upper_bound", WireJson::Str(u.to_string())),
                    ]),
                });
            }
        }

        if !changed {
            break;
        }
    }

    // 5. 全変数が有限上下限で閉じているか厳密検査（未閉じは fail-closed）
    let mut unbounded_vars = Vec::new();
    let mut derived_bounds = Vec::with_capacity(n);
    for i in 0..n {
        match (&lb[i], &ub[i]) {
            (Some(l), Some(u)) => derived_bounds.push((l.clone(), u.clone())),
            _ => unbounded_vars.push(var_names[i].clone()),
        }
    }
    if !unbounded_vars.is_empty() {
        return Ok(BoundedIntSolveOutcome::OutOfScope {
            detail: format!(
                "integer inequality system has unbounded variable(s) ({}); finite bounds required (fail-closed)",
                unbounded_vars.join(", ")
            ),
        });
    }

    // 6. 候補直積ボックス濃度と動的枝刈り付き全解列挙
    let mut box_cardinality = BigInt::from(1);
    for (l, u) in &derived_bounds {
        let width = u - l + BigInt::from(1);
        box_cardinality *= width;
        limits.check_bigint_bits(&box_cardinality, "bounded_int_box_card")?;
    }

    // 探索順: 区間幅が狭い変数から先に割り当て（同幅は変数番号順で完全決定論）
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by(|&a, &b| {
        let wa = &derived_bounds[a].1 - &derived_bounds[a].0;
        let wb = &derived_bounds[b].1 - &derived_bounds[b].0;
        wa.cmp(&wb).then_with(|| a.cmp(&b))
    });

    let init_lb: Vec<BigInt> = derived_bounds.iter().map(|(l, _)| l.clone()).collect();
    let init_ub: Vec<BigInt> = derived_bounds.iter().map(|(_, u)| u.clone()).collect();
    let max_solutions = limits.max_enum_points;
    let max_nodes = limits.max_enum_points.saturating_mul(64).max(100_000);
    let mut state = EnumState {
        order: &order,
        diff_edges: &diff_edges,
        lin_eqs: &lin_eqs,
        lin_ineqs: &lin_ineqs,
        max_solutions,
        max_nodes,
        visited_nodes: 0,
        solutions: Vec::new(),
        limits,
        control,
    };
    match backtrack_enum(0, init_lb, init_ub, &mut state)? {
        EnumStep::Done => {}
        EnumStep::LimitExceeded { observed, detail } => {
            return Ok(BoundedIntSolveOutcome::LimitExceeded {
                limit_info: ResourceLimitInfo::new(
                    "max_enum_points",
                    limits.max_enum_points as u64,
                    observed,
                ),
                detail,
            });
        }
        EnumStep::Interrupted { signal, detail } => {
            return Ok(BoundedIntSolveOutcome::Interrupted { signal, detail });
        }
    }

    if state.solutions.is_empty() {
        return Ok(BoundedIntSolveOutcome::Infeasible {
            reason: "bounded integer box contains zero solutions satisfying all constraints"
                .to_owned(),
            witness: WireJson::obj([
                ("kind", WireJson::Str("bounded_box_empty".to_owned())),
                (
                    "box_cardinality",
                    WireJson::Str(box_cardinality.to_string()),
                ),
                ("solution_set_cardinality", WireJson::Nat(0)),
            ]),
        });
    }

    Ok(BoundedIntSolveOutcome::Solutions {
        solutions: state.solutions,
        derived_bounds,
        box_cardinality,
    })
}

fn tighten_ub(slot: &mut Option<BigInt>, cand: &BigInt) -> bool {
    match slot {
        None => {
            *slot = Some(cand.clone());
            true
        }
        Some(cur) if cand < cur => {
            *cur = cand.clone();
            true
        }
        _ => false,
    }
}

fn tighten_lb(slot: &mut Option<BigInt>, cand: &BigInt) -> bool {
    match slot {
        None => {
            *slot = Some(cand.clone());
            true
        }
        Some(cur) if cand > cur => {
            *cur = cand.clone();
            true
        }
        _ => false,
    }
}

fn detect_negative_cycle(
    num_nodes: usize,
    edges: &[DiffEdge],
    limits: &ShigureLimits,
    control: &Control,
) -> Result<Option<BoundedIntSolveOutcome>, AlgebraError> {
    if edges.is_empty() {
        return Ok(None);
    }
    let mut dist = vec![BigInt::zero(); num_nodes];
    let mut pred: Vec<Option<(usize, usize)>> = vec![None; num_nodes];

    for iter in 0..num_nodes {
        if let Err(sig) = control.checkpoint(Checkpoint::FiniteIteration) {
            return Ok(Some(BoundedIntSolveOutcome::Interrupted {
                signal: sig,
                detail: "bounded integer Bellman-Ford cancelled".to_owned(),
            }));
        }
        let mut updated_node: Option<usize> = None;
        for (eidx, e) in edges.iter().enumerate() {
            let cand = &dist[e.from] + &e.weight;
            limits.check_bigint_bits(&cand, "bounded_int_bf")?;
            if cand < dist[e.to] {
                dist[e.to] = cand;
                pred[e.to] = Some((e.from, eidx));
                updated_node = Some(e.to);
            }
        }
        if updated_node.is_none() {
            return Ok(None);
        }
        if iter + 1 == num_nodes
            && let Some(mut v) = updated_node
        {
            for _ in 0..num_nodes {
                if let Some((prev, _)) = pred[v] {
                    v = prev;
                }
            }
            let start = v;
            let mut cycle_labels = Vec::new();
            let mut weight_sum = BigInt::zero();
            let mut cur = start;
            for _ in 0..=num_nodes {
                if let Some((prev, eidx)) = pred[cur] {
                    cycle_labels.push(edges[eidx].label.clone());
                    weight_sum += &edges[eidx].weight;
                    cur = prev;
                    if cur == start {
                        break;
                    }
                } else {
                    break;
                }
            }
            cycle_labels.reverse();
            return Ok(Some(BoundedIntSolveOutcome::Infeasible {
                reason: format!(
                    "negative difference cycle detected (weight_sum={weight_sum}): {}",
                    cycle_labels.join(" -> ")
                ),
                witness: WireJson::obj([
                    (
                        "kind",
                        WireJson::Str("negative_difference_cycle".to_owned()),
                    ),
                    ("weight_sum", WireJson::Str(weight_sum.to_string())),
                    (
                        "cycle_constraints",
                        WireJson::Arr(cycle_labels.into_iter().map(WireJson::Str).collect()),
                    ),
                ]),
            }));
        }
    }
    Ok(None)
}

type OptBoundsPair = (Vec<Option<BigInt>>, Vec<Option<BigInt>>);

fn derive_bounds_from_diff_graph(
    n: usize,
    edges: &[DiffEdge],
    limits: &ShigureLimits,
    control: &Control,
) -> Result<OptBoundsPair, AlgebraError> {
    let nodes = n + 1;
    // 0 からの最短路 => 上界 ub[i] = dist_from_zero[i + 1]
    let mut dist_from: Vec<Option<BigInt>> = vec![None; nodes];
    dist_from[0] = Some(BigInt::zero());
    for _ in 0..nodes {
        if let Err(sig) = control.checkpoint(Checkpoint::FiniteIteration) {
            return Err(AlgebraError::Cancelled {
                signal: sig,
                detail: "bounded integer upper-bound derivation cancelled".to_owned(),
            });
        }
        let mut changed = false;
        for e in edges {
            if let Some(df) = &dist_from[e.from] {
                let cand = df + &e.weight;
                limits.check_bigint_bits(&cand, "bounded_int_ub")?;
                if dist_from[e.to].as_ref().is_none_or(|cur| &cand < cur) {
                    dist_from[e.to] = Some(cand);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    // 0 への最短路（逆辺）=> 下界 lb[i] = -dist_to_zero[i + 1]
    let mut dist_to: Vec<Option<BigInt>> = vec![None; nodes];
    dist_to[0] = Some(BigInt::zero());
    for _ in 0..nodes {
        if let Err(sig) = control.checkpoint(Checkpoint::FiniteIteration) {
            return Err(AlgebraError::Cancelled {
                signal: sig,
                detail: "bounded integer lower-bound derivation cancelled".to_owned(),
            });
        }
        let mut changed = false;
        for e in edges {
            if let Some(dt) = &dist_to[e.to] {
                let cand = dt + &e.weight;
                limits.check_bigint_bits(&cand, "bounded_int_lb")?;
                if dist_to[e.from].as_ref().is_none_or(|cur| &cand < cur) {
                    dist_to[e.from] = Some(cand);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    let mut lb = Vec::with_capacity(n);
    let mut ub = Vec::with_capacity(n);
    for i in 0..n {
        lb.push(dist_to[i + 1].as_ref().map(|d| -d));
        ub.push(dist_from[i + 1].clone());
    }
    Ok((lb, ub))
}

struct EnumState<'a> {
    order: &'a [usize],
    diff_edges: &'a [DiffEdge],
    lin_eqs: &'a [LinEqZ],
    lin_ineqs: &'a [LinIneqZ],
    max_solutions: usize,
    max_nodes: usize,
    visited_nodes: usize,
    solutions: Vec<Vec<BigInt>>,
    limits: &'a ShigureLimits,
    control: &'a Control,
}

enum EnumStep {
    Done,
    LimitExceeded { observed: u64, detail: String },
    Interrupted { signal: Signal, detail: String },
}

fn propagate_box_in_place(
    lb: &mut [BigInt],
    ub: &mut [BigInt],
    diff_edges: &[DiffEdge],
    lin_ineqs: &[LinIneqZ],
    limits: &ShigureLimits,
) -> Result<bool, AlgebraError> {
    for _ in 0..8 {
        let mut changed = false;
        for e in diff_edges {
            if e.from > 0 && e.to > 0 {
                let j = e.from - 1;
                let i = e.to - 1;
                let cand_ub = &ub[j] + &e.weight;
                if cand_ub < ub[i] {
                    ub[i] = cand_ub;
                    changed = true;
                }
                let cand_lb = &lb[i] - &e.weight;
                if cand_lb > lb[j] {
                    lb[j] = cand_lb;
                    changed = true;
                }
                if lb[i] > ub[i] || lb[j] > ub[j] {
                    return Ok(false);
                }
            }
        }
        for ineq in lin_ineqs {
            let mut min_sum = BigInt::zero();
            for (k, a) in ineq.coeffs.iter().enumerate() {
                if a.is_positive() {
                    min_sum += a * &lb[k];
                } else if a.is_negative() {
                    min_sum += a * &ub[k];
                }
            }
            if min_sum > ineq.rhs {
                return Ok(false);
            }
            for (j, a) in ineq.coeffs.iter().enumerate() {
                if a.is_zero() {
                    continue;
                }
                let term_j = if a.is_positive() {
                    a * &lb[j]
                } else {
                    a * &ub[j]
                };
                let rem = &ineq.rhs - (&min_sum - term_j);
                limits.check_bigint_bits(&rem, "bounded_int_enum_prop")?;
                if a.is_positive() {
                    let cand_ub = rem.div_floor(a);
                    if cand_ub < ub[j] {
                        ub[j] = cand_ub;
                        changed = true;
                    }
                } else {
                    let p = -a;
                    let cand_lb = (-rem).div_ceil(&p);
                    if cand_lb > lb[j] {
                        lb[j] = cand_lb;
                        changed = true;
                    }
                }
                if lb[j] > ub[j] {
                    return Ok(false);
                }
            }
        }
        if !changed {
            break;
        }
    }
    Ok(true)
}

fn backtrack_enum(
    depth: usize,
    lb: Vec<BigInt>,
    ub: Vec<BigInt>,
    state: &mut EnumState<'_>,
) -> Result<EnumStep, AlgebraError> {
    if let Err(sig) = state.control.checkpoint(Checkpoint::FiniteIteration) {
        return Ok(EnumStep::Interrupted {
            signal: sig,
            detail: "bounded integer enumeration cancelled".to_owned(),
        });
    }
    if depth == state.order.len() {
        let pt = lb;
        for eq in state.lin_eqs {
            let mut sum = BigInt::zero();
            for (c, x) in eq.coeffs.iter().zip(&pt) {
                if !c.is_zero() {
                    sum += c * x;
                }
            }
            if sum != eq.rhs {
                return Ok(EnumStep::Done);
            }
        }
        for ineq in state.lin_ineqs {
            let mut sum = BigInt::zero();
            for (c, x) in ineq.coeffs.iter().zip(&pt) {
                if !c.is_zero() {
                    sum += c * x;
                }
            }
            if sum > ineq.rhs {
                return Ok(EnumStep::Done);
            }
        }
        state.solutions.push(pt);
        if state.solutions.len() > state.max_solutions {
            return Ok(EnumStep::LimitExceeded {
                observed: state.solutions.len() as u64,
                detail: format!(
                    "bounded integer solution count exceeds max_enum_points={}",
                    state.max_solutions
                ),
            });
        }
        return Ok(EnumStep::Done);
    }

    let var_idx = state.order[depth];
    let mut cur = lb[var_idx].clone();
    let end = ub[var_idx].clone();
    let one = BigInt::from(1);
    while cur <= end {
        if let Err(sig) = state.control.checkpoint(Checkpoint::FiniteIteration) {
            return Ok(EnumStep::Interrupted {
                signal: sig,
                detail: "bounded integer enumeration cancelled".to_owned(),
            });
        }
        state.visited_nodes += 1;
        if state.visited_nodes > state.max_nodes {
            return Ok(EnumStep::LimitExceeded {
                observed: state.visited_nodes as u64,
                detail: format!(
                    "bounded integer search nodes ({}) exceeded limit (max_enum_points={})",
                    state.visited_nodes, state.max_solutions
                ),
            });
        }
        let mut next_lb = lb.clone();
        let mut next_ub = ub.clone();
        next_lb[var_idx] = cur.clone();
        next_ub[var_idx] = cur.clone();
        if propagate_box_in_place(
            &mut next_lb,
            &mut next_ub,
            state.diff_edges,
            state.lin_ineqs,
            state.limits,
        )? {
            match backtrack_enum(depth + 1, next_lb, next_ub, state)? {
                EnumStep::Done => {}
                stop => return Ok(stop),
            }
        }
        cur += &one;
    }
    Ok(EnumStep::Done)
}

/// `solve` の `Z` 不等式ディスパッチ入口。
/// 全候補を通常 Evaluator で全件再検査し、`CandidateSpace` と `SolutionSet` を厳密分離して返す。
pub(crate) fn run_solve_bounded_int(
    dctx: &DomainDispatchCtx<'_>,
    eqs_z: &[Poly<BigInt>],
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let ctx = dctx.ctx;
    let prob = dctx.prob;
    let ineqs_z: Vec<(Poly<BigInt>, bool, String)> =
        match run_shigure_guarded(ctx.ir, ctx.control, || {
            prob.inequalities_le_zero
                .iter()
                .map(|c| {
                    Poly::from_expr_z(&c.poly, dctx.bindings)
                        .map(|p| (p, c.strict, c.label.clone()))
                })
                .collect::<Result<Vec<_>, _>>()
        }) {
            Ok(Ok(v)) => v,
            Ok(Err(e)) => return handle_alg_error(dctx, BackendKind::Snf, e),
            Err(e) => {
                return crate::solve::ariadne_finalize::handle_diag_eval_error(
                    dctx,
                    vec![BackendKind::Snf],
                    e,
                );
            }
        };

    let outcome = match run_shigure_guarded(ctx.ir, ctx.control, || {
        solve_bounded_int_system(eqs_z, &ineqs_z, dctx.var_order, &ctx.ir.limits, ctx.control)
    }) {
        Ok(Ok(o)) => o,
        Ok(Err(e)) => return handle_alg_error(dctx, BackendKind::Snf, e),
        Err(e) => {
            return crate::solve::ariadne_finalize::handle_diag_eval_error(
                dctx,
                vec![BackendKind::Snf],
                e,
            );
        }
    };

    match outcome {
        BoundedIntSolveOutcome::Interrupted { signal, detail } => finalize_interrupted(
            ctx,
            "solve",
            dctx.canon,
            signal,
            detail,
            vec![BackendKind::Snf],
            dctx.inputs_doc.clone(),
        ),
        BoundedIntSolveOutcome::OutOfScope { detail } => finalize_silence(SilenceArgs {
            ctx,
            change_qname: &prob.change_qname,
            canon: dctx.canon,
            cache_key: dctx.cache_key,
            backends: vec![BackendKind::Snf],
            code: UndeterminedCode::IntegerInequalityOutOfScope,
            limit_info: None,
            detail,
            acts: Vec::new(),
            inputs_doc: dctx.inputs_doc.clone(),
        }),
        BoundedIntSolveOutcome::LimitExceeded { limit_info, detail } => {
            finalize_silence(SilenceArgs {
                ctx,
                change_qname: &prob.change_qname,
                canon: dctx.canon,
                cache_key: dctx.cache_key,
                backends: vec![BackendKind::Snf],
                code: UndeterminedCode::ResourceLimitExceeded,
                limit_info: Some(limit_info),
                detail,
                acts: Vec::new(),
                inputs_doc: dctx.inputs_doc.clone(),
            })
        }
        BoundedIntSolveOutcome::Infeasible { reason, witness } => {
            let mut certs = BTreeMap::new();
            certs.insert("empty_witness".to_owned(), witness.clone());
            certs.insert(
                "bounded_int_difference".to_owned(),
                WireJson::obj([
                    (
                        "candidate_space",
                        WireJson::Str(format!("Z^{}", dctx.var_order.len())),
                    ),
                    ("solution_set_cardinality", WireJson::Nat(0)),
                    ("unique_solution", WireJson::Bool(false)),
                    ("infeasible_witness", witness),
                ]),
            );
            let eqs_q: Vec<Poly<Rat>> = eqs_z.iter().map(lift_poly_z_to_q).collect();
            let detail_msg = format!(
                "{}: no integer solution satisfies bounded difference/affine constraints ({reason})",
                prob.change_qname
            );
            let finding = archsig_ir::Finding {
                id: "solve.bounded_int.infeasible".to_owned(),
                kind: archsig_ir::FindingKind::Obstruction,
                severity: archsig_ir::Severity::Blocking,
                code: archsig_ir::FindingCode::Domain(
                    archsig_ir::DomainFindingCode::FiniteRepairUnsatisfiable,
                ),
                title: detail_msg.clone(),
                detail: WireJson::obj([
                    ("detail", WireJson::Str(detail_msg.clone())),
                    ("change", WireJson::Str(prob.change_qname.clone())),
                    ("reason", WireJson::Str(reason)),
                ]),
                locations: Vec::new(),
            };
            finalize_refuted_with_diagnosis(
                dctx,
                RefutedDiagArgs {
                    backends: vec![BackendKind::Snf],
                    eqs_q: &eqs_q,
                    z_affine: None,
                    has_open_conditions: false,
                    has_ineq: true,
                    certs,
                    findings: vec![finding],
                    summary: detail_msg,
                },
            )
        }
        BoundedIntSolveOutcome::Solutions {
            solutions,
            derived_bounds,
            box_cardinality,
        } => {
            let mut verified = Vec::with_capacity(solutions.len());
            for (idx, pt) in solutions.iter().enumerate() {
                if let Err(sig) = ctx.control.checkpoint(Checkpoint::FiniteIteration) {
                    return finalize_interrupted(
                        ctx,
                        "solve",
                        dctx.canon,
                        sig,
                        "bounded integer candidate verification cancelled".to_owned(),
                        vec![BackendKind::Snf],
                        dctx.inputs_doc.clone(),
                    );
                }
                let pmap = bigint_slice_to_param_map(dctx.var_order.vars(), pt);
                let cand = match restore_and_reeval_candidate(ctx, prob, idx, &pmap) {
                    Ok(c) => c,
                    Err(EvalError::Interrupted { signal, detail }) => {
                        return finalize_interrupted(
                            ctx,
                            "solve",
                            dctx.canon,
                            signal,
                            detail,
                            vec![BackendKind::Snf],
                            dctx.inputs_doc.clone(),
                        );
                    }
                    Err(EvalError::Undetermined {
                        code,
                        limit_info,
                        detail,
                        missing_slots,
                        guarded_operations,
                    }) => {
                        return crate::solve::algebraic_finalize::finalize_eval_undetermined(
                            dctx,
                            vec![BackendKind::Snf],
                            crate::solve::algebraic_finalize::EvalUndetArgs {
                                code,
                                limit_info,
                                detail,
                                missing_slots: &missing_slots,
                                guarded_operations,
                            },
                        );
                    }
                    Err(e) => return Err(crate::shigure_bridge::eval_err_to_ir(e)),
                };
                if cand.reeval_ok {
                    verified.push(cand);
                }
            }

            let bounds_json = WireJson::obj(dctx.var_order.vars().iter().zip(&derived_bounds).map(
                |(v, (l, u))| {
                    (
                        v.as_str(),
                        WireJson::obj([
                            ("min", WireJson::Str(l.to_string())),
                            ("max", WireJson::Str(u.to_string())),
                        ]),
                    )
                },
            ));

            if verified.is_empty() {
                let mut certs = BTreeMap::new();
                let witness = WireJson::obj([
                    ("kind", WireJson::Str("bounded_int_reeval_empty".to_owned())),
                    (
                        "enumerated_algebraic_points",
                        WireJson::Nat(solutions.len() as u64),
                    ),
                    ("solution_set_cardinality", WireJson::Nat(0)),
                ]);
                certs.insert("empty_witness".to_owned(), witness);
                certs.insert(
                    "bounded_int_difference".to_owned(),
                    WireJson::obj([
                        (
                            "candidate_space",
                            WireJson::Str(format!("Z^{}", dctx.var_order.len())),
                        ),
                        ("derived_bounds", bounds_json),
                        (
                            "box_cardinality",
                            WireJson::Str(box_cardinality.to_string()),
                        ),
                        ("solution_set_cardinality", WireJson::Nat(0)),
                        ("unique_solution", WireJson::Bool(false)),
                        ("all_solutions_verified", WireJson::Bool(true)),
                    ]),
                );
                let eqs_q: Vec<Poly<Rat>> = eqs_z.iter().map(lift_poly_z_to_q).collect();
                let detail_msg = format!(
                    "{}: bounded integer search enumerated {} point(s), 0 passed exact model reevaluation",
                    prob.change_qname,
                    solutions.len()
                );
                let finding = archsig_ir::Finding {
                    id: "solve.bounded_int.reeval_refuted".to_owned(),
                    kind: archsig_ir::FindingKind::Obstruction,
                    severity: archsig_ir::Severity::Blocking,
                    code: archsig_ir::FindingCode::Domain(
                        archsig_ir::DomainFindingCode::FiniteRepairUnsatisfiable,
                    ),
                    title: detail_msg.clone(),
                    detail: WireJson::obj([
                        ("detail", WireJson::Str(detail_msg.clone())),
                        ("change", WireJson::Str(prob.change_qname.clone())),
                        ("enumerated_points", WireJson::Nat(solutions.len() as u64)),
                    ]),
                    locations: Vec::new(),
                };
                return finalize_refuted_with_diagnosis(
                    dctx,
                    RefutedDiagArgs {
                        backends: vec![BackendKind::Snf],
                        eqs_q: &eqs_q,
                        z_affine: None,
                        has_open_conditions: false,
                        has_ineq: true,
                        certs,
                        findings: vec![finding],
                        summary: detail_msg,
                    },
                );
            }

            sort_and_reindex_candidates(&mut verified);
            let total_verified = verified.len();
            let unique_solution = total_verified == 1;
            let has_freedom = total_verified > 1;
            let truncated = total_verified > dctx.max_cands;
            let candidates: Vec<_> = verified
                .into_iter()
                .take(dctx.max_cands)
                .map(|r| r.entry)
                .collect();

            let mut certs = BTreeMap::new();
            certs.insert(
                "bounded_int_difference".to_owned(),
                WireJson::obj([
                    (
                        "candidate_space",
                        WireJson::Str(format!("Z^{}", dctx.var_order.len())),
                    ),
                    ("derived_bounds", bounds_json),
                    (
                        "box_cardinality",
                        WireJson::Str(box_cardinality.to_string()),
                    ),
                    (
                        "solution_set_cardinality",
                        WireJson::Nat(total_verified as u64),
                    ),
                    ("unique_solution", WireJson::Bool(unique_solution)),
                    (
                        "displayed_candidates",
                        WireJson::Nat(candidates.len() as u64),
                    ),
                    ("truncated_display", WireJson::Bool(truncated)),
                    ("all_solutions_verified", WireJson::Bool(true)),
                ]),
            );

            let mut backends = vec![BackendKind::Snf];
            let mut findings: Vec<Finding> = Vec::new();
            if dctx.req.is_diagnose()
                && let Err(eval_err) = crate::solve::tower_diag::append_tower_lim1_diagnostics(
                    ctx,
                    prob,
                    false,
                    &mut backends,
                    &mut findings,
                    &mut certs,
                )
            {
                return crate::solve::ariadne_finalize::handle_diag_eval_error(
                    dctx, backends, eval_err,
                );
            }
            if dctx.req.is_diagnose()
                && let Err(eval_err) = crate::solve::tor1_diag::append_derived_tor1_diagnostics(
                    ctx,
                    prob,
                    &mut backends,
                    &mut findings,
                    &mut certs,
                )
            {
                return crate::solve::ariadne_finalize::handle_diag_eval_error(
                    dctx, backends, eval_err,
                );
            }
            if dctx.req.is_diagnose()
                && let Err(eval_err) = crate::solve::syzygy_diag::append_linear_syzygy_diagnostics(
                    ctx,
                    prob,
                    &mut backends,
                    &mut findings,
                    &mut certs,
                )
            {
                return crate::solve::ariadne_finalize::handle_diag_eval_error(
                    dctx, backends, eval_err,
                );
            }

            let next_actions = if has_freedom {
                vec![NextAction::AskHuman {
                    gate: HumanGate::ChooseAmongSolutions,
                    options: (0..candidates.len()).map(|i| format!("#{i}")).collect(),
                    reason: format!(
                        "{total_verified} valid bounded integer solution(s) exist; choose one to verify or apply"
                    ),
                }]
            } else {
                Vec::new()
            };

            let summary = if unique_solution {
                format!(
                    "{}: bounded integer difference solver found unique exact integer solution (1/1 verified)",
                    prob.change_qname
                )
            } else {
                format!(
                    "{}: bounded integer difference solver found {total_verified} exact integer solution(s) (showing {})",
                    prob.change_qname,
                    candidates.len()
                )
            };

            finalize_compute_outcome(
                ctx,
                dctx.cache_key,
                ComputeOutcomeArgs {
                    command: "solve",
                    canonical_args: dctx.canon,
                    verdict: Verdict::Established,
                    interrupt_kind: None,
                    summary,
                    findings,
                    candidates,
                    missing_slots: Vec::new(),
                    next_actions,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    backends_used: backends,
                    applicability_satisfied: true,
                    bounded: false,
                    vacuously_true_empty_fiber: false,
                    reevaluation_verified: true,
                    caveat: "exact bounded integer difference/affine solver with exhaustive independent model reevaluation"
                        .to_owned(),
                    applicability_checks: vec![ApplicabilityCheck {
                        name: "bounded_int_exhaustive_reeval".to_owned(),
                        passed: true,
                        detail: format!(
                            "verified all {total_verified} solution(s) in finite Z^{} box",
                            dctx.var_order.len()
                        ),
                    }],
                    certificates: certs,
                    reevaluation_doc: WireJson::obj([
                        ("checked", WireJson::Bool(true)),
                        ("verified_solutions", WireJson::Nat(total_verified as u64)),
                    ]),
                    inputs_doc: dctx.inputs_doc.clone(),
                },
            )
        }
    }
}
