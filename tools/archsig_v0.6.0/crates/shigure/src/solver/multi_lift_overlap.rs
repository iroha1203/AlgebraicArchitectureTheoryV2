//! AAT 第12章 §12.9（命題 12.18・例 12.19）有限自己同型群による非可換重なりの三重整合判定。
//! $c'_{ijk} = a_{ij}\psi_{ij}(a_{jk})c_{ijk}a_{ik}^{-1} = 1$ の全解・整合族と可換時 Čech 一致を検証する。

use super::multi_lift::map_algebra_err;
use crate::ir::multi_lift::MultiLiftOverlapSpec;
use crate::ir::provenance::MathClause;
use crate::ir::result::{ApplicabilityCheck, ReevalCheck, SilenceReason};
use crate::ir::result_ch12::{
    NonAbelianOverlapDetail, OverlapCocycleEntry, OverlapCorrectionEntry,
};
use crate::limits::ShigureLimits;
use std::collections::{BTreeSet, HashMap};

const SAMPLE_CORRECTIONS_CAP: usize = 16;

struct GroupTable<'a> {
    elements: &'a [String],
    id: usize,
    mul: &'a [Vec<usize>],
    inv: Vec<usize>,
    is_abelian: bool,
}

impl<'a> GroupTable<'a> {
    fn from_spec(spec: &'a MultiLiftOverlapSpec) -> Self {
        let n = spec.elements.len();
        let mut inv = vec![spec.identity; n];
        for (a, inv_a) in inv.iter_mut().enumerate() {
            for (b, row_b) in spec.mul_table.iter().enumerate() {
                if spec.mul_table[a][b] == spec.identity && row_b[a] == spec.identity {
                    *inv_a = b;
                    break;
                }
            }
        }
        let mut is_abelian = true;
        'outer: for a in 0..n {
            for b in (a + 1)..n {
                if spec.mul_table[a][b] != spec.mul_table[b][a] {
                    is_abelian = false;
                    break 'outer;
                }
            }
        }
        Self {
            elements: &spec.elements,
            id: spec.identity,
            mul: &spec.mul_table,
            inv,
            is_abelian,
        }
    }

    fn conj(&self, g: usize, a: usize) -> usize {
        self.mul[self.mul[g][a]][self.inv[g]]
    }
}

struct SearchCtx<'a> {
    g: &'a GroupTable<'a>,
    m: usize,
    psis: &'a [Vec<Vec<usize>>],
    cocycles: &'a [Vec<Vec<usize>>],
    allowed: &'a [Vec<Vec<usize>>],
    limits: &'a ShigureLimits,
    steps: usize,
    count: usize,
    samples: Vec<Vec<Vec<usize>>>,
    all_solutions: Option<Vec<Vec<Vec<usize>>>>,
}

impl<'a> SearchCtx<'a> {
    fn check_triple(&self, chosen: &[Vec<usize>], i: usize, j: usize, k: usize) -> bool {
        let a_ij = chosen[i][j];
        let a_jk = chosen[j][k];
        let a_ik = chosen[i][k];
        let psi_ajk = self.psis[i][j][a_jk];
        let lhs = self.g.mul[self.g.mul[a_ij][psi_ajk]][self.cocycles[i][j][k]];
        let res = self.g.mul[lhs][self.g.inv[a_ik]];
        res == self.g.id
    }

    fn dfs(
        &mut self,
        pairs: &[(usize, usize)],
        idx: usize,
        chosen: &mut Vec<Vec<usize>>,
        max_for_classes: bool,
    ) -> Result<(), SilenceReason> {
        self.steps += 1;
        if self.steps & 1023 == 0 {
            crate::control::check_cancelled("multi_lift_overlap_dfs").map_err(map_algebra_err)?;
        }
        if self.steps > self.limits.max_nonabelian_group_search {
            let detail = format!(
                "nonabelian_overlap search steps {} exceed max_nonabelian_group_search ({})",
                self.steps, self.limits.max_nonabelian_group_search
            );
            return Err(SilenceReason::ResourceLimitExceeded {
                limit_name: "max_nonabelian_group_search".to_owned(),
                limit: self.limits.max_nonabelian_group_search as u64,
                observed: self.steps as u64,
                detail,
            });
        }
        if idx == pairs.len() {
            self.count += 1;
            if self.samples.len() < SAMPLE_CORRECTIONS_CAP {
                self.samples.push(chosen.clone());
            }
            if let Some(all) = &mut self.all_solutions {
                if all.len() < self.limits.max_nonabelian_group_search && max_for_classes {
                    all.push(chosen.clone());
                } else {
                    self.all_solutions = None;
                }
            }
            return Ok(());
        }
        let (p_i, p_j) = pairs[idx];
        for &cand in &self.allowed[p_i][p_j] {
            chosen[p_i][p_j] = cand;
            // 右上順に走査するか、あるいは既決定ペアを含むすべての 3 組 (a < b < c) で p_i, p_j が完了したものだけ即時枝刈り
            // 辞書順 (0,1), (0,2), ..., (1,2)... の場合、c = p_j のときに k_mid = p_i となる前ペアはない。
            // 辞書順よりも (p_i, p_j) を p_j 昇順・p_i 昇順で並べれば、各ペアは常に最大の 3 番目ペアになり得る。
            // いまは全確定ペアにまたがる 3 組を安全に判定:
            let mut ok = true;
            for left in 0..p_i {
                if chosen[left][p_i] != usize::MAX
                    && chosen[left][p_j] != usize::MAX
                    && !self.check_triple(chosen, left, p_i, p_j)
                {
                    ok = false;
                    break;
                }
            }
            if ok {
                for mid in (p_i + 1)..p_j {
                    if chosen[p_i][mid] != usize::MAX
                        && chosen[mid][p_j] != usize::MAX
                        && !self.check_triple(chosen, p_i, mid, p_j)
                    {
                        ok = false;
                        break;
                    }
                }
            }
            if ok {
                for right in (p_j + 1)..self.m {
                    if chosen[p_i][right] != usize::MAX
                        && chosen[p_j][right] != usize::MAX
                        && !self.check_triple(chosen, p_i, p_j, right)
                    {
                        ok = false;
                        break;
                    }
                }
            }
            if ok {
                self.dfs(pairs, idx + 1, chosen, max_for_classes)?;
            }
            chosen[p_i][p_j] = usize::MAX;
        }
        Ok(())
    }
}

pub(super) fn solve_nonabelian_overlap(
    spec: &MultiLiftOverlapSpec,
    limits: &ShigureLimits,
    clauses: &mut Vec<MathClause>,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<NonAbelianOverlapDetail, SilenceReason> {
    let g = GroupTable::from_spec(spec);
    let n = spec.elements.len();
    let m = spec.patches.len();
    let patch_idx: HashMap<&str, usize> = spec
        .patches
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_str(), i))
        .collect();

    let id_vec: Vec<usize> = (0..n).collect();
    let mut psis = vec![vec![id_vec.clone(); m]; m];
    let mut cocycles = vec![vec![vec![g.id; m]; m]; m];

    if !spec.transitions.is_empty() {
        let mut trans = vec![vec![g.id; m]; m];
        for (i_s, j_s, el) in &spec.transitions {
            let i = patch_idx[i_s.as_str()];
            let j = patch_idx[j_s.as_str()];
            trans[i][j] = *el;
            trans[j][i] = g.inv[*el];
        }
        for i in 0..m {
            for j in (i + 1)..m {
                let g_ij = trans[i][j];
                psis[i][j] = (0..n).map(|a| g.conj(g_ij, a)).collect();
                for k in (j + 1)..m {
                    let c = g.mul[g.mul[trans[i][j]][trans[j][k]]][g.inv[trans[i][k]]];
                    cocycles[i][j][k] = c;
                }
            }
        }
    } else {
        for (i_s, j_s, map) in &spec.psis {
            let i = patch_idx[i_s.as_str()];
            let j = patch_idx[j_s.as_str()];
            psis[i][j] = map.clone();
        }
        for (i_s, j_s, k_s, el) in &spec.cocycles {
            let i = patch_idx[i_s.as_str()];
            let j = patch_idx[j_s.as_str()];
            let k = patch_idx[k_s.as_str()];
            cocycles[i][j][k] = *el;
        }
    }

    // 命題 12.18 両立条件検査:
    // (1) psi_{ij} o psi_{jk} == Ad(c_{ijk}) o psi_{ik}
    // (2) c_{ijk} c_{ikl} == psi_{ij}(c_{jkl}) c_{ijl}
    let mut violations = Vec::new();
    for i in 0..m {
        for j in (i + 1)..m {
            for k in (j + 1)..m {
                let c_ijk = cocycles[i][j][k];
                for a in 0..n {
                    let lhs = psis[i][j][psis[j][k][a]];
                    let rhs = g.conj(c_ijk, psis[i][k][a]);
                    if lhs != rhs {
                        violations.push(format!(
                            "psi({},{})*psi({},{})({}) = {} != Ad(c)psi({},{}) = {}",
                            spec.patches[i],
                            spec.patches[j],
                            spec.patches[j],
                            spec.patches[k],
                            spec.elements[a],
                            spec.elements[lhs],
                            spec.patches[i],
                            spec.patches[k],
                            spec.elements[rhs]
                        ));
                        break;
                    }
                }
                for l in (k + 1)..m {
                    let lhs = g.mul[c_ijk][cocycles[i][k][l]];
                    let rhs = g.mul[psis[i][j][cocycles[j][k][l]]][cocycles[i][j][l]];
                    if lhs != rhs {
                        violations.push(format!(
                            "4-patch cocycle identity fails on ({}, {}, {}, {})",
                            spec.patches[i], spec.patches[j], spec.patches[k], spec.patches[l]
                        ));
                    }
                }
            }
        }
    }
    let compatibility_verified = violations.is_empty();
    if !compatibility_verified {
        let detail = violations.join("; ");
        checks.push(ApplicabilityCheck::failed(
            "nonabelian_cocycle_compatibility",
            MathClause::AatCh12Prop12Dot18,
            &detail,
        ));
        return Err(SilenceReason::ApplicabilityConditionNotMet {
            condition: "nonabelian_cocycle_compatibility".to_owned(),
            detail,
        });
    }
    checks.push(ApplicabilityCheck::passed(
        "nonabelian_cocycle_compatibility",
        MathClause::AatCh12Prop12Dot18,
    ));

    if !spec.effective_descent {
        clauses.push(MathClause::AatCh12Ex12Dot19);
        let detail = "effective_descent = false (Example 12.19: automorphism cocycles alone cannot guarantee global gluing without effective descent structure)".to_owned();
        checks.push(ApplicabilityCheck::failed(
            "effective_descent_structure",
            MathClause::AatCh12Ex12Dot19,
            &detail,
        ));
        return Err(SilenceReason::ApplicabilityConditionNotMet {
            condition: "effective_descent_structure".to_owned(),
            detail,
        });
    }
    checks.push(ApplicabilityCheck::passed(
        "effective_descent_structure",
        MathClause::AatCh12Prop12Dot18,
    ));

    let full_allowed: Vec<usize> = (0..n).collect();
    let mut allowed = vec![vec![full_allowed; m]; m];
    for (i_s, j_s, els) in &spec.allowed {
        let i = patch_idx[i_s.as_str()];
        let j = patch_idx[j_s.as_str()];
        allowed[i][j] = els.clone();
    }

    // 枝刈りが最も効くよう j 昇順・i 昇順でペアを並べる
    let mut pairs = Vec::new();
    for j in 0..m {
        for i in 0..j {
            pairs.push((i, j));
        }
    }
    let max_vertex_search = (n as u64).checked_pow(m as u32).is_some_and(|v| v <= 4096);
    let mut ctx = SearchCtx {
        g: &g,
        m,
        psis: &psis,
        cocycles: &cocycles,
        allowed: &allowed,
        limits,
        steps: 0,
        count: 0,
        samples: Vec::new(),
        all_solutions: if max_vertex_search {
            Some(Vec::new())
        } else {
            None
        },
    };
    let mut chosen = vec![vec![usize::MAX; m]; m];
    ctx.dfs(&pairs, 0, &mut chosen, max_vertex_search)?;

    let mut cocycle_values = Vec::new();
    for (i, p_i) in spec.patches.iter().enumerate() {
        for (j, p_j) in spec.patches.iter().enumerate().skip(i + 1) {
            for (k, p_k) in spec.patches.iter().enumerate().skip(j + 1) {
                cocycle_values.push(OverlapCocycleEntry {
                    i: p_i.clone(),
                    j: p_j.clone(),
                    k: p_k.clone(),
                    value: g.elements[cocycles[i][j][k]].clone(),
                });
            }
        }
    }

    let mut sample_corrections = Vec::with_capacity(ctx.samples.len());
    let mut all_samples_ok = true;
    for sol in &ctx.samples {
        let mut verified = true;
        for i in 0..m {
            for j in (i + 1)..m {
                for k in (j + 1)..m {
                    if !ctx.check_triple(sol, i, j, k) {
                        verified = false;
                    }
                }
            }
        }
        if !verified {
            all_samples_ok = false;
        }
        let mut assigns = Vec::with_capacity(pairs.len());
        for (i, p_i) in spec.patches.iter().enumerate() {
            for (j, p_j) in spec.patches.iter().enumerate().skip(i + 1) {
                assigns.push((p_i.clone(), p_j.clone(), g.elements[sol[i][j]].clone()));
            }
        }
        sample_corrections.push(OverlapCorrectionEntry {
            pair_assignments: assigns,
            verified,
        });
    }

    let trivial_psis = psis
        .iter()
        .enumerate()
        .all(|(i, row)| ((i + 1)..m).all(|j| row[j] == id_vec));
    let abelian_cech_coincides = if g.is_abelian && trivial_psis {
        // 可換時は b_ij = a_ij^{-1} として g'_{ij} = g_{ij} b_{ij}^{-1} の加法式 a_ij * a_jk * a_ik^{-1} == c_ijk^{-1} と一致
        let mut coincides = true;
        for sol in &ctx.samples {
            for i in 0..m {
                for j in (i + 1)..m {
                    for k in (j + 1)..m {
                        let sum_a = g.mul[g.mul[sol[i][j]][sol[j][k]]][g.inv[sol[i][k]]];
                        if g.mul[sum_a][cocycles[i][j][k]] != g.id {
                            coincides = false;
                        }
                    }
                }
            }
        }
        Some(coincides)
    } else {
        None
    };

    // b_i * g'_{ij} = g''_{ij} * b_j つまり transition 座標で a'_{ij} * t_{ij} = b_i^{-1} a_{ij} t_{ij} b_j による groupoid 同値類
    let groupoid_equivalence_classes = if !spec.transitions.is_empty()
        && let Some(all_sols) = &ctx.all_solutions
    {
        if all_sols.is_empty() {
            Some(0)
        } else {
            let mut trans = vec![vec![g.id; m]; m];
            for (i_s, j_s, el) in &spec.transitions {
                let i = patch_idx[i_s.as_str()];
                let j = patch_idx[j_s.as_str()];
                trans[i][j] = *el;
            }
            let mut canonical_classes: BTreeSet<Vec<usize>> = BTreeSet::new();
            let total_b = n.pow(m as u32);
            let mut budget_exceeded = false;
            'outer: for sol in all_sols {
                let mut best: Option<Vec<usize>> = None;
                for mut code in 0..total_b {
                    ctx.steps += 1;
                    if ctx.steps & 1023 == 0 {
                        crate::control::check_cancelled("multi_lift_overlap_groupoid")
                            .map_err(map_algebra_err)?;
                    }
                    if ctx.steps > limits.max_nonabelian_group_search {
                        budget_exceeded = true;
                        break 'outer;
                    }
                    let mut b = Vec::with_capacity(m);
                    for _ in 0..m {
                        b.push(code % n);
                        code /= n;
                    }
                    // g'_ij = a_ij g_ij -> b_i^{-1} g'_ij b_j = (b_i^{-1} a_ij g_ij b_j g_ij^{-1}) g_ij
                    let mut sig = Vec::with_capacity(pairs.len());
                    for i in 0..m {
                        for j in (i + 1)..m {
                            let gp = g.mul[sol[i][j]][trans[i][j]];
                            let gpp = g.mul[g.mul[g.inv[b[i]]][gp]][b[j]];
                            let a_pp = g.mul[gpp][g.inv[trans[i][j]]];
                            sig.push(a_pp);
                        }
                    }
                    if best.as_ref().is_none_or(|cur| sig < *cur) {
                        best = Some(sig);
                    }
                }
                if let Some(b) = best {
                    canonical_classes.insert(b);
                }
            }
            if budget_exceeded {
                None
            } else {
                Some(canonical_classes.len())
            }
        }
    } else {
        None
    };

    Ok(NonAbelianOverlapDetail {
        group_order: n,
        group_is_abelian: g.is_abelian,
        effective_descent_assumed: spec.effective_descent,
        compatibility_verified,
        compatibility_violations: violations,
        cocycle_values,
        gluing_correction_exists: ctx.count > 0,
        solution_count: ctx.count,
        sample_corrections,
        groupoid_equivalence_classes,
        abelian_cech_coincides,
        reevaluation: ReevalCheck {
            checked: true,
            matched: all_samples_ok && abelian_cech_coincides.unwrap_or(true),
            detail: format!(
                "checked compatibility and {} triple gluing solution(s) over finite group of order {n}",
                ctx.count
            ),
        },
    })
}
