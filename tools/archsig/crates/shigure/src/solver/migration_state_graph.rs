//! AAT 付録 E §E.3: 有限状態有向多重グラフの資源・費用・全最適語グラフ（定理 E.5）。

use crate::algebra::scalar::Rat;
use crate::ir::migration_plan::{StateGraphEdgeSpec, StateGraphSpec};
use crate::ir::provenance::MathClause;
use crate::ir::result::migration::{
    OptimalWordEdgeEntry, OptimalWordGraphResult, StateGraphResult,
};
use crate::ir::result::{ApplicabilityCheck, SilenceReason};
use crate::limits::ShigureLimitsExt;
use num_bigint::BigInt;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap, HashMap, HashSet, VecDeque};

#[derive(Clone, Eq, PartialEq)]
struct HeapItem {
    dist: Rat,
    node: usize,
}

impl Ord for HeapItem {
    fn cmp(&self, other: &Self) -> Ordering {
        // BinaryHeap is max-heap -> reverse dist for min-heap, tie-break deterministically
        other
            .dist
            .cmp(&self.dist)
            .then_with(|| other.node.cmp(&self.node))
    }
}

impl PartialOrd for HeapItem {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// `(result, refuted, empty_witness_note)`
pub(super) fn solve_state_graph(
    spec: &StateGraphSpec,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<(StateGraphResult, bool, Option<String>), SilenceReason> {
    let n_states = spec.states.len();
    let limits = crate::limits::active_limits();
    if n_states > limits.max_migration_states {
        let reason = SilenceReason::ResourceLimitExceeded {
            limit_name: "max_migration_states".to_owned(),
            limit: limits.max_migration_states as u64,
            observed: n_states as u64,
            detail: format!(
                "state_graph state count {n_states} exceeds limit ({})",
                limits.max_migration_states
            ),
        };
        checks.push(ApplicabilityCheck::failed(
            "migration_states_within_limit",
            MathClause::AatAppEThmEDot5,
            reason.code(),
        ));
        return Err(reason);
    }
    checks.push(ApplicabilityCheck::passed(
        "migration_states_within_limit",
        MathClause::AatAppEThmEDot5,
    ));

    let s_idx: HashMap<&str, usize> = spec
        .states
        .iter()
        .enumerate()
        .map(|(i, s)| (s.id.as_str(), i))
        .collect();
    let start_i = s_idx[spec.start.as_str()];
    let goal_i = s_idx[spec.goal.as_str()];

    let filtered_edges: Vec<(usize, &StateGraphEdgeSpec, usize, usize)> = spec
        .edges
        .iter()
        .enumerate()
        .filter(|(_, e)| e.width <= spec.max_width)
        .map(|(idx, e)| (idx, e, s_idx[e.from.as_str()], s_idx[e.to.as_str()]))
        .collect();
    let filtered_edge_count = filtered_edges.len();

    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n_states];
    let mut rev_adj: Vec<Vec<usize>> = vec![Vec::new(); n_states];
    for (fi, &(_, _, u, v)) in filtered_edges.iter().enumerate() {
        adj[u].push(fi);
        rev_adj[v].push(fi);
    }

    // 候補資源閾値を昇順に整理し、二分探索で最小ピーク資源 \rho_* を探索
    let endpoint_min = spec.states[start_i]
        .resource
        .max(spec.states[goal_i].resource);
    let levels: Vec<u64> = {
        let set: BTreeSet<u64> = spec
            .states
            .iter()
            .map(|s| s.resource)
            .filter(|&r| r >= endpoint_min)
            .collect();
        set.into_iter().collect()
    };

    let can_reach = |rho: u64| -> bool {
        if spec.states[start_i].resource > rho || spec.states[goal_i].resource > rho {
            return false;
        }
        let mut vis = vec![false; n_states];
        let mut q = VecDeque::new();
        vis[start_i] = true;
        q.push_back(start_i);
        while let Some(u) = q.pop_front() {
            if u == goal_i {
                return true;
            }
            for &fi in &adj[u] {
                let v = filtered_edges[fi].3;
                if spec.states[v].resource <= rho && !vis[v] {
                    vis[v] = true;
                    q.push_back(v);
                }
            }
        }
        false
    };

    let reachable_at_max = levels.last().is_some_and(|&top| can_reach(top));
    if !reachable_at_max {
        checks.push(ApplicabilityCheck::passed(
            "state_graph_optimality_verified",
            MathClause::AatAppEThmEDot5,
        ));
        return Ok((
            StateGraphResult {
                state_count: n_states,
                filtered_edge_count,
                reachable: false,
                min_peak_resource: None,
                min_total_cost: None,
                witness_path_states: Vec::new(),
                witness_path_edges: Vec::new(),
                distances_from_start: BTreeMap::new(),
                distances_to_goal: BTreeMap::new(),
                optimal_word_graph: None,
                reeval_verified: true,
            },
            true,
            Some(format!(
                "state_graph: goal `{}` unreachable from `{}` under max_width={}",
                spec.goal, spec.start, spec.max_width
            )),
        ));
    }

    let mut lo = 0usize;
    let mut hi = levels.len() - 1;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if can_reach(levels[mid]) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    let rho_star = levels[lo];

    let forward = dijkstra_exact(
        n_states,
        start_i,
        rho_star,
        &spec.states,
        &filtered_edges,
        &adj,
        true,
    )?;
    let backward = dijkstra_exact(
        n_states,
        goal_i,
        rho_star,
        &spec.states,
        &filtered_edges,
        &rev_adj,
        false,
    )?;

    let d_star = forward.dist[goal_i]
        .as_ref()
        .cloned()
        .expect("reachable at rho_star must have finite d_star");

    // 証跡経路の復元（forward parent）
    let mut witness_path_states = Vec::new();
    let mut witness_path_edges = Vec::new();
    {
        let mut cur = goal_i;
        witness_path_states.push(spec.states[cur].id.clone());
        while cur != start_i {
            let (prev_node, fi) = forward.parent[cur].expect("forward parent must exist");
            witness_path_edges.push(filtered_edges[fi].1.id.clone());
            witness_path_states.push(spec.states[prev_node].id.clone());
            cur = prev_node;
        }
        witness_path_states.reverse();
        witness_path_edges.reverse();
    }

    let mut distances_from_start = BTreeMap::new();
    let mut distances_to_goal = BTreeMap::new();
    for (i, st) in spec.states.iter().enumerate() {
        if let Some(d) = &forward.dist[i] {
            distances_from_start.insert(st.id.clone(), d.to_string());
        }
        if let Some(d) = &backward.dist[i] {
            distances_to_goal.insert(st.id.clone(), d.to_string());
        }
    }

    // 最適語グラフ: d_a(s) + c(e) + d_b(t) == d_*
    let mut opt_edges = Vec::new();
    let mut opt_state_set = BTreeSet::new();
    let mut opt_adj_edges: Vec<Vec<(usize, &str, &Rat)>> = vec![Vec::new(); n_states];
    for &(_, e, u, v) in &filtered_edges {
        if spec.states[u].resource > rho_star || spec.states[v].resource > rho_star {
            continue;
        }
        if let (Some(da), Some(db)) = (&forward.dist[u], &backward.dist[v])
            && &(da + &e.cost) + db == d_star
        {
            opt_state_set.insert(spec.states[u].id.clone());
            opt_state_set.insert(spec.states[v].id.clone());
            opt_adj_edges[u].push((v, e.id.as_str(), &e.cost));
            opt_edges.push(OptimalWordEdgeEntry {
                edge_id: e.id.clone(),
                from: e.from.clone(),
                to: e.to.clone(),
                cost: e.cost.to_string(),
                width: e.width,
            });
        }
    }
    if d_star == Rat::from_int(BigInt::from(0)) {
        opt_state_set.insert(spec.start.clone());
        opt_state_set.insert(spec.goal.clone());
    }

    let (has_zero_cost_cycles, zero_cost_cycle_edges) =
        detect_zero_cost_cycles(n_states, &opt_adj_edges);

    let below_unreachable = lo == 0 || !can_reach(levels[lo - 1]);
    let witness_ok = verify_witness_path(WitnessPathVerifyInput {
        states: &spec.states,
        edges: &spec.edges,
        start: &spec.start,
        goal: &spec.goal,
        max_width: spec.max_width,
        rho_star,
        d_star: &d_star,
        path_states: &witness_path_states,
        path_edges: &witness_path_edges,
    });
    let opt_graph_ok = verify_optimal_graph(OptimalGraphVerifyInput {
        filtered_edges: &filtered_edges,
        states: &spec.states,
        start_i,
        goal_i,
        rho_star,
        da: &forward.dist,
        db: &backward.dist,
        d_star: &d_star,
        opt_edges: &opt_edges,
    });
    let reeval_verified = below_unreachable && witness_ok && opt_graph_ok;
    checks.push(if reeval_verified {
        ApplicabilityCheck::passed(
            "state_graph_optimality_verified",
            MathClause::AatAppEThmEDot5,
        )
    } else {
        ApplicabilityCheck::failed(
            "state_graph_optimality_verified",
            MathClause::AatAppEThmEDot5,
            "state_graph independent optimality check failed",
        )
    });

    Ok((
        StateGraphResult {
            state_count: n_states,
            filtered_edge_count,
            reachable: true,
            min_peak_resource: Some(rho_star),
            min_total_cost: Some(d_star.to_string()),
            witness_path_states,
            witness_path_edges,
            distances_from_start,
            distances_to_goal,
            optimal_word_graph: Some(OptimalWordGraphResult {
                states: opt_state_set.into_iter().collect(),
                edges: opt_edges,
                has_zero_cost_cycles,
                zero_cost_cycle_edges,
            }),
            reeval_verified,
        },
        false,
        None,
    ))
}

struct DijkstraOut {
    dist: Vec<Option<Rat>>,
    parent: Vec<Option<(usize, usize)>>,
}

fn dijkstra_exact(
    n_states: usize,
    source: usize,
    rho_star: u64,
    states: &[crate::ir::migration_plan::StateGraphStateSpec],
    filtered_edges: &[(usize, &StateGraphEdgeSpec, usize, usize)],
    adj: &[Vec<usize>],
    forward: bool,
) -> Result<DijkstraOut, SilenceReason> {
    let zero = Rat::from_int(BigInt::from(0));
    let mut dist: Vec<Option<Rat>> = vec![None; n_states];
    let mut parent: Vec<Option<(usize, usize)>> = vec![None; n_states];
    let mut heap = BinaryHeap::new();
    let limits = crate::limits::active_limits();

    dist[source] = Some(zero);
    heap.push(HeapItem {
        dist: Rat::from_int(BigInt::from(0)),
        node: source,
    });

    let mut steps = 0usize;
    while let Some(HeapItem { dist: d, node: u }) = heap.pop() {
        steps += 1;
        if steps & 63 == 0
            && let Some(sig) = crate::control::is_cancelled()
        {
            return Err(SilenceReason::ApplicabilityConditionNotMet {
                condition: format!("cancelled:{}", sig.wire()),
                detail: "state_graph Dijkstra interrupted".to_owned(),
            });
        }
        if dist[u].as_ref() != Some(&d) {
            continue;
        }
        for &fi in &adj[u] {
            let (_, e, from_i, to_i) = filtered_edges[fi];
            let v = if forward { to_i } else { from_i };
            if states[v].resource > rho_star {
                continue;
            }
            let cand = &d + &e.cost;
            if let Err(err) = limits.check_rat_bits(&cand, "state_graph distance") {
                return Err(crate::solver::preservation::map_algebra_silence(err));
            }
            let better = dist[v].as_ref().is_none_or(|cur| cand < *cur);
            if better {
                dist[v] = Some(cand.clone());
                parent[v] = Some((u, fi));
                heap.push(HeapItem {
                    dist: cand,
                    node: v,
                });
            }
        }
    }
    Ok(DijkstraOut { dist, parent })
}

/// 最適語グラフ上で Tarjan SCC により任意の閉路（総費用 0 の閉路のみ存在可）を検出する。
fn detect_zero_cost_cycles(
    n_states: usize,
    opt_adj: &[Vec<(usize, &str, &Rat)>],
) -> (bool, Vec<String>) {
    let index = 0usize;
    let mut indices = vec![None; n_states];
    let mut lowlink = vec![0usize; n_states];
    let mut on_stack = vec![false; n_states];
    let mut stack = Vec::new();
    let mut comp_id = vec![0usize; n_states];
    let mut comps: Vec<Vec<usize>> = Vec::new();

    struct TarjanState<'a> {
        index: usize,
        indices: &'a mut [Option<usize>],
        lowlink: &'a mut [usize],
        on_stack: &'a mut [bool],
        stack: &'a mut Vec<usize>,
        comp_id: &'a mut [usize],
        comps: &'a mut Vec<Vec<usize>>,
    }

    fn strongconnect(v: usize, opt_adj: &[Vec<(usize, &str, &Rat)>], st: &mut TarjanState<'_>) {
        st.indices[v] = Some(st.index);
        st.lowlink[v] = st.index;
        st.index += 1;
        st.stack.push(v);
        st.on_stack[v] = true;
        for &(w, _, _) in &opt_adj[v] {
            if st.indices[w].is_none() {
                strongconnect(w, opt_adj, st);
                st.lowlink[v] = st.lowlink[v].min(st.lowlink[w]);
            } else if st.on_stack[w] {
                st.lowlink[v] = st.lowlink[v].min(st.indices[w].unwrap());
            }
        }
        if st.lowlink[v] == st.indices[v].unwrap() {
            let cid = st.comps.len();
            let mut comp = Vec::new();
            while let Some(w) = st.stack.pop() {
                st.on_stack[w] = false;
                st.comp_id[w] = cid;
                comp.push(w);
                if w == v {
                    break;
                }
            }
            st.comps.push(comp);
        }
    }

    let mut st = TarjanState {
        index,
        indices: &mut indices,
        lowlink: &mut lowlink,
        on_stack: &mut on_stack,
        stack: &mut stack,
        comp_id: &mut comp_id,
        comps: &mut comps,
    };
    for v in 0..n_states {
        if st.indices[v].is_none() && !opt_adj[v].is_empty() {
            strongconnect(v, opt_adj, &mut st);
        }
    }

    let mut cyc_edges = BTreeSet::new();
    for (u, outs) in opt_adj.iter().enumerate() {
        for &(v, eid, _) in outs {
            if indices[u].is_some()
                && indices[v].is_some()
                && comp_id[u] == comp_id[v]
                && (u == v || comps[comp_id[u]].len() > 1)
            {
                cyc_edges.insert(eid.to_owned());
            }
        }
    }
    let has = !cyc_edges.is_empty();
    (has, cyc_edges.into_iter().collect())
}

struct WitnessPathVerifyInput<'a> {
    states: &'a [crate::ir::migration_plan::StateGraphStateSpec],
    edges: &'a [StateGraphEdgeSpec],
    start: &'a str,
    goal: &'a str,
    max_width: u64,
    rho_star: u64,
    d_star: &'a Rat,
    path_states: &'a [String],
    path_edges: &'a [String],
}

fn verify_witness_path(input: WitnessPathVerifyInput<'_>) -> bool {
    let WitnessPathVerifyInput {
        states,
        edges,
        start,
        goal,
        max_width,
        rho_star,
        d_star,
        path_states,
        path_edges,
    } = input;
    if path_states.first().map(String::as_str) != Some(start)
        || path_states.last().map(String::as_str) != Some(goal)
        || path_states.len() != path_edges.len() + 1
    {
        return false;
    }
    let st_map: HashMap<&str, u64> = states.iter().map(|s| (s.id.as_str(), s.resource)).collect();
    let e_map: HashMap<&str, &StateGraphEdgeSpec> =
        edges.iter().map(|e| (e.id.as_str(), e)).collect();
    for st in path_states {
        if st_map.get(st.as_str()).is_none_or(|&r| r > rho_star) {
            return false;
        }
    }
    let mut sum = Rat::from_int(BigInt::from(0));
    for (i, eid) in path_edges.iter().enumerate() {
        let Some(e) = e_map.get(eid.as_str()) else {
            return false;
        };
        if e.from != path_states[i] || e.to != path_states[i + 1] || e.width > max_width {
            return false;
        }
        sum = &sum + &e.cost;
    }
    sum == *d_star
}

struct OptimalGraphVerifyInput<'a> {
    filtered_edges: &'a [(usize, &'a StateGraphEdgeSpec, usize, usize)],
    states: &'a [crate::ir::migration_plan::StateGraphStateSpec],
    start_i: usize,
    goal_i: usize,
    rho_star: u64,
    da: &'a [Option<Rat>],
    db: &'a [Option<Rat>],
    d_star: &'a Rat,
    opt_edges: &'a [OptimalWordEdgeEntry],
}

fn verify_optimal_graph(input: OptimalGraphVerifyInput<'_>) -> bool {
    let OptimalGraphVerifyInput {
        filtered_edges,
        states,
        start_i,
        goal_i,
        rho_star,
        da,
        db,
        d_star,
        opt_edges,
    } = input;
    let zero = Rat::from_int(BigInt::from(0));
    if da[start_i].as_ref() != Some(&zero) || db[goal_i].as_ref() != Some(&zero) {
        return false;
    }
    if da[goal_i].as_ref() != Some(d_star) || db[start_i].as_ref() != Some(d_star) {
        return false;
    }
    let opt_ids: HashSet<&str> = opt_edges.iter().map(|e| e.edge_id.as_str()).collect();
    for &(_, e, u, v) in filtered_edges {
        if states[u].resource > rho_star || states[v].resource > rho_star {
            if opt_ids.contains(e.id.as_str()) {
                return false;
            }
            continue;
        }
        if let Some(du) = &da[u] {
            let Some(dv) = &da[v] else {
                return false;
            };
            if *dv > du + &e.cost {
                return false;
            }
        }
        if let Some(rv) = &db[v] {
            let Some(ru) = &db[u] else {
                return false;
            };
            if *ru > &e.cost + rv {
                return false;
            }
        }
        let cond = match (&da[u], &db[v]) {
            (Some(lu), Some(rv)) => &(&(lu + &e.cost) + rv) == d_star,
            _ => false,
        };
        if cond != opt_ids.contains(e.id.as_str()) {
            return false;
        }
        if cond
            && let (Some(du), Some(dv)) = (&da[u], &da[v])
            && &(du + &e.cost) != dv
        {
            return false;
        }
    }
    true
}
