//! 可視変更群・連結成分・経路評価・中心化群・垂直群構成ヘルパ。

use super::{ProtocolEdgeSpec, ReversibleProtocolSpec, StepRef};
use crate::algebra::poly::AlgebraError;
use crate::control::check_cancelled;
use crate::limits::ShigureLimits;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

type VisibleGroup = (
    Vec<(Vec<usize>, Vec<usize>)>,
    Vec<String>,
    Vec<Vec<usize>>,
    Vec<usize>,
);

pub(super) fn generate_visible_group(
    spec: &ReversibleProtocolSpec,
    limits: &ShigureLimits,
) -> Result<VisibleGroup, AlgebraError> {
    let nv = spec.vertices.len();
    let ne = spec.edges.len();
    let id = ((0..nv).collect::<Vec<_>>(), (0..ne).collect::<Vec<_>>());
    let mut elems = vec![id.clone()];
    let mut words = vec!["id".to_owned()];
    let mut map: BTreeMap<(Vec<usize>, Vec<usize>), usize> = BTreeMap::from([(id, 0)]);
    let mut q = VecDeque::from([0usize]);
    let mut gen_indices = Vec::new();
    for g in &spec.visible_generators {
        let pair = (g.vertex_perm.clone(), g.edge_perm.clone());
        if let Some(&idx) = map.get(&pair) {
            if idx != 0 && !gen_indices.contains(&idx) {
                gen_indices.push(idx);
            }
            continue;
        }
        let idx = elems.len();
        if idx >= limits.max_enum_points {
            return Err(AlgebraError::ResourceLimitExceeded {
                limit_name: "max_enum_points".to_owned(),
                limit: limits.max_enum_points as u64,
                observed: idx as u64,
                detail: "visible symmetry group exceeds max_enum_points".to_owned(),
            });
        }
        elems.push(pair.clone());
        words.push(g.name.clone());
        map.insert(pair, idx);
        gen_indices.push(idx);
        q.push_back(idx);
    }

    while let Some(u) = q.pop_front() {
        check_cancelled("visible_group_closure")?;
        for &gi in &gen_indices {
            for (lhs, rhs, joiner) in [(u, gi, true), (gi, u, false)] {
                let prod = (
                    compose_bijs(&[&elems[lhs].0, &elems[rhs].0]),
                    compose_bijs(&[&elems[lhs].1, &elems[rhs].1]),
                );
                if let std::collections::btree_map::Entry::Vacant(e) = map.entry(prod) {
                    let idx = elems.len();
                    if idx >= limits.max_enum_points {
                        return Err(AlgebraError::ResourceLimitExceeded {
                            limit_name: "max_enum_points".to_owned(),
                            limit: limits.max_enum_points as u64,
                            observed: idx as u64,
                            detail: "visible symmetry group exceeds max_enum_points".to_owned(),
                        });
                    }
                    let w = if lhs == 0 {
                        words[rhs].clone()
                    } else if rhs == 0 {
                        words[lhs].clone()
                    } else if joiner {
                        format!("{};{}", words[rhs], words[lhs])
                    } else {
                        format!("{};{}", words[lhs], words[rhs])
                    };
                    elems.push(e.key().clone());
                    words.push(w);
                    e.insert(idx);
                    q.push_back(idx);
                }
            }
        }
    }

    let n = elems.len();
    let mut mult = vec![vec![0usize; n]; n];
    for a in 0..n {
        for b in 0..n {
            let prod = (
                compose_bijs(&[&elems[a].0, &elems[b].0]),
                compose_bijs(&[&elems[a].1, &elems[b].1]),
            );
            mult[a][b] = map[&prod];
        }
    }
    Ok((elems, words, mult, gen_indices))
}

pub(super) fn find_components(nv: usize, edges: &[ProtocolEdgeSpec]) -> Vec<Vec<usize>> {
    let mut seen = vec![false; nv];
    let mut comps = Vec::new();
    for start in 0..nv {
        if seen[start] {
            continue;
        }
        let mut comp = Vec::new();
        let mut q = VecDeque::from([start]);
        seen[start] = true;
        while let Some(v) = q.pop_front() {
            comp.push(v);
            for e in edges {
                let next = if e.src == v {
                    e.dst
                } else if e.dst == v {
                    e.src
                } else {
                    continue;
                };
                if !seen[next] {
                    seen[next] = true;
                    q.push_back(next);
                }
            }
        }
        comp.sort_unstable();
        comps.push(comp);
    }
    comps
}

pub(super) fn eval_path(
    spec: &ReversibleProtocolSpec,
    edge_invs: &[Vec<usize>],
    start_len: usize,
    steps: &[StepRef],
) -> Vec<usize> {
    let mut cur: Vec<usize> = (0..start_len).collect();
    for s in steps {
        let step_map = if s.forward {
            &spec.edges[s.edge_idx].bijection
        } else {
            &edge_invs[s.edge_idx]
        };
        cur = cur.iter().map(|&x| step_map[x]).collect();
    }
    cur
}

pub(super) fn compute_centralizer(
    fsize: usize,
    gens: &[Vec<usize>],
    limits: &ShigureLimits,
) -> Result<Vec<Vec<usize>>, AlgebraError> {
    let mut out = Vec::new();
    let pairs: Vec<(Vec<usize>, Vec<usize>)> =
        gens.iter().map(|g| (g.clone(), g.clone())).collect();
    let mut perm = vec![usize::MAX; fsize];
    let mut used = vec![false; fsize];
    let mut steps = 0usize;
    enum_conjugators(
        &pairs,
        0,
        &mut perm,
        &mut used,
        Some(&mut out),
        &mut steps,
        limits,
    )?;
    // Move identity permutation to index 0
    if let Some(id_pos) = out
        .iter()
        .position(|p| p.iter().enumerate().all(|(i, &v)| i == v))
        && id_pos != 0
    {
        out.swap(0, id_pos);
    }
    Ok(out)
}

pub(super) fn find_conjugating_bijection(
    src_len: usize,
    dst_len: usize,
    pairs: &[(Vec<usize>, Vec<usize>)],
    limits: &ShigureLimits,
) -> Result<Option<Vec<usize>>, AlgebraError> {
    if src_len != dst_len {
        return Ok(None);
    }
    let mut perm = vec![usize::MAX; src_len];
    let mut used = vec![false; dst_len];
    let mut steps = 0usize;
    enum_conjugators(pairs, 0, &mut perm, &mut used, None, &mut steps, limits)
}

fn enum_conjugators(
    pairs: &[(Vec<usize>, Vec<usize>)],
    pos: usize,
    perm: &mut [usize],
    used: &mut [bool],
    mut all_out: Option<&mut Vec<Vec<usize>>>,
    steps: &mut usize,
    limits: &ShigureLimits,
) -> Result<Option<Vec<usize>>, AlgebraError> {
    let src_len = perm.len();
    let dst_len = used.len();
    if pos == src_len {
        if let Some(out) = all_out.as_deref_mut() {
            if out.len() >= limits.max_enum_points {
                return Err(AlgebraError::ResourceLimitExceeded {
                    limit_name: "max_enum_points".to_owned(),
                    limit: limits.max_enum_points as u64,
                    observed: (out.len() + 1) as u64,
                    detail: "centralizer size exceeded max_enum_points".to_owned(),
                });
            }
            out.push(perm.to_vec());
            return Ok(None);
        }
        return Ok(Some(perm.to_vec()));
    }
    let step_budget = limits.max_enum_points.saturating_mul(64);
    for cand in 0..dst_len {
        if used[cand] {
            continue;
        }
        *steps += 1;
        if *steps > step_budget {
            return Err(AlgebraError::ResourceLimitExceeded {
                limit_name: "max_enum_points".to_owned(),
                limit: limits.max_enum_points as u64,
                observed: *steps as u64,
                detail: "holonomy conjugator search exceeded step budget".to_owned(),
            });
        }
        if (*steps).is_multiple_of(64) {
            check_cancelled("holonomy_conjugator_search")?;
        }
        perm[pos] = cand;
        used[cand] = true;
        // Incremental check: b(l(x)) == l_g(b(x)) whenever l(x) is already assigned
        let ok = pairs.iter().all(|(la, lb)| {
            for x in 0..=pos {
                let lx = la[x];
                if perm[lx] != usize::MAX && perm[lx] != lb[perm[x]] {
                    return false;
                }
            }
            true
        });
        if ok
            && let Some(found) = enum_conjugators(
                pairs,
                pos + 1,
                perm,
                used,
                all_out.as_deref_mut(),
                steps,
                limits,
            )?
        {
            return Ok(Some(found));
        }
        used[cand] = false;
        perm[pos] = usize::MAX;
    }
    Ok(None)
}

type VerticalGroupData = (Vec<Vec<Vec<usize>>>, Vec<Vec<usize>>, bool);

pub(super) fn build_product_vertical_group(
    comp_cents: &[Vec<Vec<usize>>],
    limits: &ShigureLimits,
) -> Result<VerticalGroupData, AlgebraError> {
    let mut k_elems: Vec<Vec<Vec<usize>>> = vec![Vec::new()];
    for cent in comp_cents {
        let mut next = Vec::new();
        for prefix in &k_elems {
            for c in cent {
                if next.len() >= limits.max_enum_points {
                    return Err(AlgebraError::ResourceLimitExceeded {
                        limit_name: "max_enum_points".to_owned(),
                        limit: limits.max_enum_points as u64,
                        observed: (next.len() + 1) as u64,
                        detail: "vertical group K exceeded max_enum_points".to_owned(),
                    });
                }
                let mut np = prefix.clone();
                np.push(c.clone());
                next.push(np);
            }
        }
        k_elems = next;
    }
    let m = k_elems.len();
    let idx_map: BTreeMap<Vec<Vec<usize>>, usize> = k_elems
        .iter()
        .enumerate()
        .map(|(i, v)| (v.clone(), i))
        .collect();
    let mut mult = vec![vec![0usize; m]; m];
    for a in 0..m {
        for b in 0..m {
            let prod: Vec<Vec<usize>> = k_elems[a]
                .iter()
                .zip(&k_elems[b])
                .map(|(pa, pb)| compose_bijs(&[pa, pb]))
                .collect();
            mult[a][b] = idx_map[&prod];
        }
    }
    let abelian = (0..m).all(|a| (a + 1..m).all(|b| mult[a][b] == mult[b][a]));
    Ok((k_elems, mult, abelian))
}

pub(super) fn verify_lift_commutes(
    spec: &ReversibleProtocolSpec,
    v_perm: &[usize],
    e_perm: &[usize],
    a_maps: &[Vec<usize>],
) -> bool {
    for (ei, e) in spec.edges.iter().enumerate() {
        let ge = &spec.edges[e_perm[ei]];
        if ge.src != v_perm[e.src] || ge.dst != v_perm[e.dst] {
            return false;
        }
        let lhs = compose_bijs(&[&a_maps[e.dst], &e.bijection]);
        let rhs = compose_bijs(&[&ge.bijection, &a_maps[e.src]]);
        if lhs != rhs {
            return false;
        }
    }
    true
}

pub(super) fn invert_perm(p: &[usize]) -> Vec<usize> {
    let mut inv = vec![0usize; p.len()];
    for (i, &v) in p.iter().enumerate() {
        inv[v] = i;
    }
    inv
}

pub(super) fn is_bijection(p: &[usize], expected_len: usize) -> bool {
    if p.len() != expected_len {
        return false;
    }
    let mut seen = vec![false; expected_len];
    for &v in p {
        if v >= expected_len || seen[v] {
            return false;
        }
        seen[v] = true;
    }
    true
}

// =========================================================================
// 有限群拡大の H^2(H, K) 群切断判定（可換核 Z SNF・非可換核直接探索）
// =========================================================================

pub(super) fn compose_bijs(maps: &[&[usize]]) -> Vec<usize> {
    if maps.is_empty() {
        return Vec::new();
    }
    let n = maps.last().map_or(0, |m| m.len());
    let mut cur: Vec<usize> = (0..n).collect();
    for m in maps.iter().rev() {
        cur = cur.into_iter().map(|x| m[x]).collect();
    }
    cur
}

pub(super) fn generate_perm_subgroup(
    fsize: usize,
    gens: &[Vec<usize>],
    max_enum_points: usize,
) -> Result<Vec<Vec<usize>>, AlgebraError> {
    let id: Vec<usize> = (0..fsize).collect();
    let mut seen = BTreeSet::new();
    seen.insert(id.clone());
    let mut elems = vec![id];
    let mut q = VecDeque::from([0usize]);
    while let Some(u) = q.pop_front() {
        check_cancelled("perm_subgroup_closure")?;
        for g in gens {
            let prod = compose_bijs(&[g, &elems[u]]);
            if seen.insert(prod.clone()) {
                if elems.len() >= max_enum_points {
                    return Err(AlgebraError::ResourceLimitExceeded {
                        limit_name: "max_enum_points".to_owned(),
                        limit: max_enum_points as u64,
                        observed: (elems.len() + 1) as u64,
                        detail: "holonomy subgroup exceeded max_enum_points".to_owned(),
                    });
                }
                let idx = elems.len();
                elems.push(prod);
                q.push_back(idx);
            }
        }
    }
    Ok(elems)
}
