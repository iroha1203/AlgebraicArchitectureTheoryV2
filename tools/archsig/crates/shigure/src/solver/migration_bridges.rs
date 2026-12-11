//! AAT 付録 E §E.2 / §E.5: 名前付き接続を使う有限移行の幅とピーク資源最適化
//! （設定 E.3 / 定理 E.4 / 命題 E.7）。

use crate::ir::migration_plan::NamedBridgesSpec;
use crate::ir::provenance::MathClause;
use crate::ir::result::migration::{NamedBridgeStageEntry, NamedBridgesResult};
use crate::ir::result::{ApplicabilityCheck, SilenceReason};
use std::collections::{HashMap, HashSet};

const HARD_VERTEX_CAP: usize = 20;

/// `(result, refuted, empty_witness_note)`
pub(super) fn solve_named_bridges(
    spec: &NamedBridgesSpec,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<(NamedBridgesResult, bool, Option<String>), SilenceReason> {
    let n = spec.vertices.len();
    let limits = crate::limits::active_limits();
    if n > limits.max_migration_vertices {
        let reason = SilenceReason::ResourceLimitExceeded {
            limit_name: "max_migration_vertices".to_owned(),
            limit: limits.max_migration_vertices as u64,
            observed: n as u64,
            detail: format!(
                "named_bridges vertex count {n} exceeds limit ({})",
                limits.max_migration_vertices
            ),
        };
        checks.push(ApplicabilityCheck::failed(
            "migration_vertices_within_limit",
            MathClause::AatAppEThmEDot4,
            reason.code(),
        ));
        return Err(reason);
    }
    if n > HARD_VERTEX_CAP {
        return Err(SilenceReason::FiniteEnumerationOutOfScope {
            detail: format!(
                "named_bridges vertex count {n} exceeds bitmask cap ({HARD_VERTEX_CAP})"
            ),
        });
    }
    checks.push(ApplicabilityCheck::passed(
        "migration_vertices_within_limit",
        MathClause::AatAppEThmEDot4,
    ));

    let v_idx: HashMap<&str, usize> = spec
        .vertices
        .iter()
        .enumerate()
        .map(|(i, v)| (v.as_str(), i))
        .collect();
    let mut adj: Vec<u32> = vec![0; n];
    for e in &spec.edges {
        let iu = v_idx[e.u.as_str()];
        let iv = v_idx[e.v.as_str()];
        adj[iu] |= 1u32 << iv;
        adj[iv] |= 1u32 << iu;
    }

    // cut_size[mask] = |\partial_G M| を O(2^n) で前計算（M=0 は 0、1 ビットずつ増分更新）
    let total_masks = 1usize << n;
    let mut cut_size: Vec<usize> = vec![0; total_masks];
    for mask in 1..total_masks {
        if mask & 4095 == 0 {
            crate::control::check_cancelled_silence("named_bridges_cut")?;
        }
        let lsb = mask.trailing_zeros() as usize;
        let prev = mask ^ (1usize << lsb);
        let deg_out = ((adj[lsb] as usize) & !mask).count_ones() as usize;
        let deg_in = ((adj[lsb] as usize) & prev).count_ones() as usize;
        cut_size[mask] = cut_size[prev] + deg_out - deg_in;
    }

    let edge_count = spec.edges.len();
    let compute_for_width = |w: usize| -> Result<(u64, Vec<usize>), SilenceReason> {
        if n == 0 {
            return Ok((0, Vec::new()));
        }
        let w = w.min(n).max(1);
        let mut lo = 0usize;
        let mut hi = edge_count;
        let mut best_masks = Vec::new();
        while lo < hi {
            crate::control::check_cancelled_silence("named_bridges_dp")?;
            let mid = lo + (hi - lo) / 2;
            if let Some(masks) = find_stage_masks(n, w, mid, &cut_size)? {
                best_masks = masks;
                hi = mid;
            } else {
                lo = mid + 1;
            }
        }
        if best_masks.is_empty() {
            best_masks =
                find_stage_masks(n, w, lo, &cut_size)?.unwrap_or_else(|| vec![total_masks - 1]);
        }
        Ok((lo as u64, best_masks))
    };

    let mut min_peak_bridges = None;
    let mut optimal_stages = Vec::new();
    let mut feasible_within_budget = None;
    let mut refuted = false;
    let mut empty_witness_note = None;

    if let Some(w_u64) = spec.max_width {
        let w = usize::try_from(w_u64).unwrap_or(n).max(1);
        let (peak, stage_masks) = compute_for_width(w)?;
        min_peak_bridges = Some(peak);
        optimal_stages = build_stage_entries(&spec.vertices, &spec.edges, &v_idx, &stage_masks);
        if let Some(b) = spec.bridge_budget {
            let ok = peak <= b;
            feasible_within_budget = Some(ok);
            if !ok {
                refuted = true;
                empty_witness_note = Some(format!(
                    "named_bridges: minimal peak {peak} at max_width={w_u64} exceeds bridge_budget={b} (setting E.3)"
                ));
            }
        }
    }

    let min_required_width = if let Some(b) = spec.bridge_budget {
        if n == 0 {
            if min_peak_bridges.is_none() {
                min_peak_bridges = Some(0);
                feasible_within_budget = Some(true);
            }
            Some(0)
        } else {
            let mut lo = 1usize;
            let mut hi = n;
            while lo < hi {
                let mid = lo + (hi - lo) / 2;
                let (peak, _) = compute_for_width(mid)?;
                if peak <= b {
                    hi = mid;
                } else {
                    lo = mid + 1;
                }
            }
            let (check_peak, stage_masks) = compute_for_width(lo)?;
            if min_peak_bridges.is_none() {
                min_peak_bridges = Some(check_peak);
                optimal_stages =
                    build_stage_entries(&spec.vertices, &spec.edges, &v_idx, &stage_masks);
                feasible_within_budget = Some(check_peak <= b);
                if check_peak > b {
                    refuted = true;
                    empty_witness_note = Some(format!(
                        "named_bridges: even full width cannot achieve bridge_budget={b}"
                    ));
                }
            }
            Some(lo as u64)
        }
    } else {
        None
    };

    let mut fixed_stages_peak = None;
    let mut fixed_stage_entries = Vec::new();
    if let Some(stages) = &spec.fixed_stages {
        let mut masks = Vec::with_capacity(stages.len());
        let mut acc = 0usize;
        for st in stages {
            for v in st {
                acc |= 1usize << v_idx[v.as_str()];
            }
            masks.push(acc);
        }
        fixed_stage_entries = build_stage_entries(&spec.vertices, &spec.edges, &v_idx, &masks);
        let peak = fixed_stage_entries
            .iter()
            .map(|e| e.bridge_count as u64)
            .max()
            .unwrap_or(0);
        fixed_stages_peak = Some(peak);
    }

    let width_cap_for_verify = spec
        .max_width
        .map(|w| usize::try_from(w).unwrap_or(n))
        .unwrap_or(n.max(1));
    let optimal_ok = verify_stage_entries(
        &spec.vertices,
        &spec.edges,
        &optimal_stages,
        spec.max_width.map(|_| width_cap_for_verify),
        min_peak_bridges,
    );
    let fixed_ok = verify_stage_entries(
        &spec.vertices,
        &spec.edges,
        &fixed_stage_entries,
        None,
        fixed_stages_peak,
    );
    let reeval_verified = optimal_ok && fixed_ok;
    checks.push(if reeval_verified {
        ApplicabilityCheck::passed("named_bridges_law_verified", MathClause::AatAppEThmEDot4)
    } else {
        ApplicabilityCheck::failed(
            "named_bridges_law_verified",
            MathClause::AatAppEThmEDot4,
            "primitive bridge Law check failed",
        )
    });

    Ok((
        NamedBridgesResult {
            vertex_count: n,
            edge_count,
            max_width: spec.max_width,
            bridge_budget: spec.bridge_budget,
            min_peak_bridges,
            optimal_stages,
            feasible_within_budget,
            min_required_width,
            fixed_stages_peak,
            fixed_stage_entries,
            reeval_verified,
        },
        refuted,
        empty_witness_note,
    ))
}

/// 固定幅 w・資源上限 tau の下で (∅ -> V) の分割が存在すれば段階累積マスク列を返す（O(n 2^n) DP）。
fn find_stage_masks(
    n: usize,
    w: usize,
    tau: usize,
    cut_size: &[usize],
) -> Result<Option<Vec<usize>>, SilenceReason> {
    let total = 1usize << n;
    let target = total - 1;
    let inf = usize::MAX / 2;
    // dist[mask]: 直近 checkpoint (cut <= tau) 以降に動かした最小頂点数。w 未満なら次頂点遷移可。
    let mut dist = vec![inf; total];
    let mut origin_cp = vec![0usize; total];
    let mut cp_prev = vec![usize::MAX; total];
    dist[0] = 0;
    origin_cp[0] = 0;

    for mask in 0..total {
        if mask & 4095 == 0 {
            crate::control::check_cancelled_silence("named_bridges_dp")?;
        }
        let d = dist[mask];
        if d >= inf {
            continue;
        }
        // 新しい checkpoint としてリセットするか判定
        let (step_from_cp, cur_cp) =
            if mask != 0 && cut_size[mask] <= tau && origin_cp[mask] != mask {
                if d <= w {
                    cp_prev[mask] = origin_cp[mask];
                    (0, mask)
                } else {
                    continue;
                }
            } else if d < w {
                (d, origin_cp[mask])
            } else {
                continue;
            };

        if cur_cp == target {
            break;
        }
        if step_from_cp == w {
            continue;
        }
        let next_d = step_from_cp + 1;
        for v in 0..n {
            if (mask & (1usize << v)) != 0 {
                continue;
            }
            let next_mask = mask | (1usize << v);
            if dist[next_mask] == inf || next_d < dist[next_mask] {
                dist[next_mask] = next_d;
                origin_cp[next_mask] = cur_cp;
            }
        }
    }

    if dist[target] > w || cut_size[target] > tau {
        return Ok(None);
    }
    let mut masks = Vec::new();
    let mut cur = target;
    let mut prev = origin_cp[target];
    masks.push(cur);
    while prev != 0 {
        cur = prev;
        prev = cp_prev[cur];
        if prev == usize::MAX {
            return Ok(None);
        }
        masks.push(cur);
    }
    masks.reverse();
    Ok(Some(masks))
}

fn build_stage_entries(
    vertices: &[String],
    edges: &[crate::ir::migration_plan::NamedBridgeEdgeSpec],
    v_idx: &HashMap<&str, usize>,
    masks: &[usize],
) -> Vec<NamedBridgeStageEntry> {
    let mut out = Vec::with_capacity(masks.len());
    let mut prev_mask = 0usize;
    for (step_idx, &mask) in masks.iter().enumerate() {
        let delta = mask ^ prev_mask;
        let moved_vertices: Vec<String> = (0..vertices.len())
            .filter(|&i| (delta & (1usize << i)) != 0)
            .map(|i| vertices[i].clone())
            .collect();
        let cumulative_migrated: Vec<String> = (0..vertices.len())
            .filter(|&i| (mask & (1usize << i)) != 0)
            .map(|i| vertices[i].clone())
            .collect();
        let mut minimal_bridges = Vec::new();
        for e in edges {
            let su = (mask & (1usize << v_idx[e.u.as_str()])) != 0;
            let sv = (mask & (1usize << v_idx[e.v.as_str()])) != 0;
            if su != sv {
                minimal_bridges.push(e.id.clone());
            }
        }
        let bridge_count = minimal_bridges.len();
        out.push(NamedBridgeStageEntry {
            step_index: step_idx + 1,
            moved_vertices,
            cumulative_migrated,
            minimal_bridges,
            bridge_count,
        });
        prev_mask = mask;
    }
    out
}

fn verify_stage_entries(
    vertices: &[String],
    edges: &[crate::ir::migration_plan::NamedBridgeEdgeSpec],
    stages: &[NamedBridgeStageEntry],
    width_cap: Option<usize>,
    expected_peak: Option<u64>,
) -> bool {
    if stages.is_empty() {
        return vertices.is_empty() || expected_peak.is_none();
    }
    let mut seen = HashSet::new();
    let mut prev_cum = HashSet::new();
    let mut peak = 0u64;
    for st in stages {
        if st.moved_vertices.is_empty() {
            return false;
        }
        if let Some(w) = width_cap
            && st.moved_vertices.len() > w
        {
            return false;
        }
        for v in &st.moved_vertices {
            if !seen.insert(v.as_str()) {
                return false;
            }
            prev_cum.insert(v.as_str());
        }
        let cum_set: HashSet<&str> = st.cumulative_migrated.iter().map(String::as_str).collect();
        if cum_set != prev_cum {
            return false;
        }
        let active_bridges: HashSet<&str> = st.minimal_bridges.iter().map(String::as_str).collect();
        if active_bridges.len() != st.bridge_count {
            return false;
        }
        for e in edges {
            let su = cum_set.contains(e.u.as_str());
            let sv = cum_set.contains(e.v.as_str());
            // 原始 Law: a_e = 0 => s_u = s_v、および最小接続 A = \partial_G M
            if active_bridges.contains(e.id.as_str()) != (su != sv) {
                return false;
            }
        }
        peak = peak.max(st.bridge_count as u64);
    }
    if seen.len() != vertices.len() {
        return false;
    }
    if let Some(last) = stages.last()
        && last.bridge_count != 0
    {
        return false;
    }
    expected_peak.is_none_or(|exp| peak == exp)
}
