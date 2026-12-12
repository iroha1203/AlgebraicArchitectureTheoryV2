//! `solve --diagnose` の反復矢印連鎖に対する Mittag–Leffler / $\lim^1$ 大域整合診断（第13章 定理13.5・命題13.7）。

use crate::compose::tower_lim1::tower_report_to_finding;
use crate::poly_lower::poly_to_affine_row;
use crate::shigure_bridge::{CompileCtx, run_shigure_guarded};
use crate::solve::algebraic_finalize::algebra_err_to_eval_err;
use crate::solve::lower::LoweredSolveProblem;
use archsig_eval::EvalError;
use archsig_ir::{BackendKind, Finding, Severity, WireJson};
use archsig_shigure::algebra::poly::VarOrder;
use archsig_shigure::algebra::tower_lim1::{
    PeriodicTowerSpec, TowerStepSpec, analyze_periodic_tower_lim1,
};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use std::collections::{BTreeMap, BTreeSet};

/// `solve --diagnose` の反復矢印連鎖に対する Mittag–Leffler / $\lim^1$ 大域整合診断（第13章 定理13.5・命題13.7）。
pub(crate) fn append_tower_lim1_diagnostics(
    ctx: &CompileCtx<'_>,
    prob: &LoweredSolveProblem,
    refuted: bool,
    backends: &mut Vec<BackendKind>,
    findings: &mut Vec<Finding>,
    certs: &mut BTreeMap<String, WireJson>,
) -> Result<(), EvalError> {
    let Some(spec) = extract_chain_tower_from_solve(ctx, prob)? else {
        return Ok(());
    };
    let limits = ctx.ir.limits.clone();
    let report = match run_shigure_guarded(ctx.ir, ctx.control, || {
        analyze_periodic_tower_lim1(&spec, &limits)
    }) {
        Ok(Ok(r)) => r,
        Ok(Err(e)) => return Err(algebra_err_to_eval_err(e)),
        Err(e) => return Err(e),
    };
    if !backends.contains(&BackendKind::Diagnostics) {
        backends.push(BackendKind::Diagnostics);
    }
    certs.insert("tower_lim1".to_owned(), report.to_json());
    let severity = if refuted {
        Severity::Blocking
    } else {
        Severity::Warning
    };
    if let Some(f) = tower_report_to_finding(&report, severity)
        && !findings.iter().any(|existing| existing.code == f.code)
    {
        findings.push(f);
    }
    Ok(())
}

fn extract_chain_tower_from_solve(
    ctx: &CompileCtx<'_>,
    prob: &LoweredSolveProblem,
) -> Result<Option<PeriodicTowerSpec>, EvalError> {
    if !prob.inequalities_le_zero.is_empty() || !prob.invertibles.is_empty() {
        return Ok(None);
    }
    let Some(snap) = ctx.ir.object_model.snapshots.get(&prob.snapshot_id) else {
        return Ok(None);
    };
    let mut succ: BTreeMap<&str, &str> = BTreeMap::new();
    let mut indeg: BTreeMap<&str, usize> = BTreeMap::new();
    for subj in snap.subjects.values() {
        if subj.is_arrow {
            let Some((Some(from_id), Some(to_id))) = &subj.arrow_endpoints else {
                return Ok(None);
            };
            if from_id == to_id || succ.contains_key(from_id.as_str()) {
                return Ok(None);
            }
            succ.insert(from_id.as_str(), to_id.as_str());
            *indeg.entry(to_id.as_str()).or_insert(0) += 1;
            indeg.entry(from_id.as_str()).or_insert(0);
        }
    }
    if succ.len() < 2 || indeg.values().any(|&deg| deg > 1) {
        return Ok(None);
    }
    let roots: Vec<&str> = indeg
        .iter()
        .filter(|&(s, deg)| *deg == 0 && succ.contains_key(*s))
        .map(|(s, _)| *s)
        .collect();
    let [start] = roots.as_slice() else {
        return Ok(None);
    };

    let mut chain = vec![(*start).to_owned()];
    let mut cur = *start;
    let mut visited = BTreeSet::new();
    visited.insert(cur);
    while let Some(&next) = succ.get(cur) {
        if !visited.insert(next) {
            return Ok(None);
        }
        chain.push(next.to_owned());
        cur = next;
    }
    if chain.len() != succ.len() + 1 || chain.len() < 3 {
        return Ok(None);
    }

    // 各ステージ主体の探索変数列（直接 `ParamVar` のみ・連鎖内の全探索変数と 1 対 1）
    let mut subj_vars: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();
    let mut assigned_vars = BTreeSet::new();
    for slot in &prob.allow_slots {
        let PolyExpr::ParamVar(ref vn) = slot.post_poly else {
            return Ok(None);
        };
        if !assigned_vars.insert(vn.clone()) {
            return Ok(None);
        }
        subj_vars
            .entry(slot.subject_id.clone())
            .or_default()
            .push((slot.field_name.clone(), vn.clone()));
    }
    for vars in subj_vars.values_mut() {
        vars.sort_by(|a, b| a.0.cmp(&b.0));
    }
    let Some(first_list) = subj_vars.get(&chain[0]) else {
        return Ok(None);
    };
    let first_fields: Vec<String> = first_list.iter().map(|(f, _)| f.clone()).collect();
    let d = first_fields.len();
    if d == 0 || prob.search_vars.len() != d * chain.len() {
        return Ok(None);
    }
    for sid in &chain {
        let Some(slist) = subj_vars.get(sid) else {
            return Ok(None);
        };
        let fs: Vec<String> = slist.iter().map(|(f, _)| f.clone()).collect();
        if fs != first_fields {
            return Ok(None);
        }
    }

    let Ok(var_order) = VarOrder::new(prob.search_vars.clone()) else {
        return Ok(None);
    };
    let n_total = var_order.len();
    let var_pos: BTreeMap<&str, usize> = prob
        .search_vars
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_str(), i))
        .collect();

    let mut step_data = Vec::with_capacity(chain.len() - 1);
    let mut consumed_eqs = BTreeSet::new();
    let Ok(zero_lit) = ScalarLit::zero_for(&prob.domain) else {
        return Ok(None);
    };
    for w in chain.windows(2) {
        let left_s = &w[0];
        let right_s = &w[1];
        let left_indices: Vec<usize> = subj_vars[left_s]
            .iter()
            .filter_map(|(_, vn)| var_pos.get(vn.as_str()).copied())
            .collect();
        let right_indices: Vec<usize> = subj_vars[right_s]
            .iter()
            .filter_map(|(_, vn)| var_pos.get(vn.as_str()).copied())
            .collect();
        if left_indices.len() != d || right_indices.len() != d {
            return Ok(None);
        }
        let allowed: BTreeSet<usize> = left_indices.iter().chain(&right_indices).copied().collect();
        let mut pair_eqs = Vec::new();
        for (eq_idx, c) in prob.equalities.iter().enumerate() {
            let row_res = run_shigure_guarded(ctx.ir, ctx.control, || {
                poly_to_affine_row(&c.poly, var_order.vars(), &prob.domain)
            })?;
            let (row, rhs) = match row_res {
                Ok(pair) => pair,
                Err(crate::poly_lower::PolyLowerError::Cancelled { signal, detail }) => {
                    return Err(archsig_eval::EvalError::interrupted(signal, detail));
                }
                Err(crate::poly_lower::PolyLowerError::ResourceLimitExceeded { info, detail }) => {
                    return Err(archsig_eval::EvalError::resource_limit(info, detail));
                }
                Err(_) => return Ok(None),
            };
            let touches_left = left_indices.iter().any(|&i| !row[i].is_zero());
            let touches_right = right_indices.iter().any(|&i| !row[i].is_zero());
            let outside = (0..n_total).any(|i| !allowed.contains(&i) && !row[i].is_zero());
            if touches_left && touches_right && !outside {
                consumed_eqs.insert(eq_idx);
                pair_eqs.push((row, rhs));
            }
        }
        if pair_eqs.len() != d {
            return Ok(None);
        }
        let Some(step) = rows_to_step(
            &pair_eqs,
            &left_indices,
            &right_indices,
            &prob.domain,
            &zero_lit,
        ) else {
            return Ok(None);
        };
        step_data.push(step);
    }
    if consumed_eqs.len() != prob.equalities.len() {
        return Ok(None);
    }

    // 周期 T = 1 または T = 2 を検出
    for period in [1usize, 2usize] {
        if step_data.len() >= period * 2
            && step_data
                .iter()
                .enumerate()
                .all(|(i, s)| s == &step_data[i % period])
        {
            return Ok(Some(PeriodicTowerSpec {
                domain: prob.domain.clone(),
                stage_dim: d,
                period_steps: step_data[..period].to_vec(),
                free_tail_dim: 0,
                degreewise_surjective: true,
            }));
        }
    }
    Ok(None)
}

fn rows_to_step(
    pair_eqs: &[(Vec<ScalarLit>, ScalarLit)],
    left_indices: &[usize],
    right_indices: &[usize],
    domain: &CoeffDomain,
    zero_lit: &ScalarLit,
) -> Option<TowerStepSpec> {
    let d = left_indices.len();
    let mut matrix = vec![vec![zero_lit.clone(); d]; d];
    let mut forcing = vec![zero_lit.clone(); d];
    let mut seen = vec![false; d];
    for (row, rhs) in pair_eqs {
        let left_nz: Vec<usize> = (0..d)
            .filter(|&k| !row[left_indices[k]].is_zero())
            .collect();
        let [coord] = left_nz.as_slice() else {
            return None;
        };
        let coeff_l = &row[left_indices[*coord]];
        let sign = if coeff_l.is_one_in(domain) {
            1i8
        } else if coeff_l.is_neg_one_in(domain) {
            -1i8
        } else {
            return None;
        };
        if seen[*coord] {
            return None;
        }
        seen[*coord] = true;
        forcing[*coord] = if sign == 1 {
            rhs.clone()
        } else {
            rhs.neg_in(domain).ok()?
        };
        for j in 0..d {
            let cj = &row[right_indices[j]];
            matrix[*coord][j] = if sign == 1 {
                cj.neg_in(domain).ok()?
            } else {
                cj.clone()
            };
        }
    }
    if !seen.iter().all(|&b| b) {
        return None;
    }
    Some(TowerStepSpec { matrix, forcing })
}
