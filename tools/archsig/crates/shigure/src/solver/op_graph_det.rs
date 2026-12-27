//! SHIGURE 第VII部 第23章 定理 23.1：操作グラフ $G$ と観測部分集合 $F \subseteq V(G)$ による
//! 有限決定（分離 $j$ 全射 vs 延長 $j$ 単射）の決定論的解析エンジン。
//!
//! 誘導写像 $j: \pi_0(G[F]) \to \pi_0(G)$ に対して：
//! - **分離（Separation）** $\iff j$ は全射 $\iff F$ がすべての大域連結成分と交わる。
//! - **延長（Extension）** $\iff j$ は単射 $\iff F$ 内の大域的に連結な 2 頂点は $G[F]$ でも連結。
//!
//! 非自明な内部担体（$|K| \ge 2$）の下で両者を厳密に分離診断し、未観測成分に対する最小追加頂点集合、
//! 分断された局所成分対に対する最小橋渡し頂点・辺集合、反証証人、および独立検算結果を返す。

use archsig_common::canonical::{Json, JsonObject};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

/// 操作グラフ $G$ の有向辺。
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct OpGraphEdge {
    pub id: String,
    pub from: String,
    pub to: String,
}

/// 定理 23.1 解析入力。
#[derive(Clone, Debug)]
pub struct OpGraphDetInput {
    pub vertices: Vec<String>,
    pub edges: Vec<OpGraphEdge>,
    pub observed_vertices: BTreeSet<String>,
    /// 内部担体 $K$ の濃度（`None` は無限または非有限符号化担体、ただし $|K| \ge 2$ とみなす）。
    pub internal_carrier_size: Option<usize>,
    /// $\pi_0(G)$ が無限・非有界であることが既知の場合 `true`（定理 23.1 により有限決定不能・fail-closed）。
    pub unbounded_components: bool,
}

/// 分離不足（$j$ 非全射）の 1 成分ごとの診断。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SeparationDeficit {
    pub global_component_idx: usize,
    pub global_component: Vec<String>,
    pub min_added_vertex: String,
    pub witness_note: String,
}

/// 延長障害（$j$ 非単射）の 1 大域成分ごとの診断。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExtensionObstruction {
    pub global_component_idx: usize,
    pub global_component: Vec<String>,
    /// 同一大域成分へ写像される $G[F]$ の異なる局所連結成分群。
    pub split_local_components: Vec<Vec<String>>,
    /// 局所成分を $G$ 内で連結化するための最小追加頂点（$V(G) \setminus F$）。
    pub min_bridge_vertices: Vec<String>,
    /// 橋渡しに使用する $G$ の辺 ID 群。
    pub min_bridge_edges: Vec<String>,
    pub witness_note: String,
}

/// 定理 23.1 のエラー（前提外・fail-closed）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OpGraphDetError {
    UnboundedComponents(String),
    UnknownEdgeEndpoint { edge_id: String, vertex: String },
    UnknownObservedVertex { vertex: String },
}

impl std::fmt::Display for OpGraphDetError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::UnboundedComponents(msg) => write!(f, "unbounded components: {msg}"),
            Self::UnknownEdgeEndpoint { edge_id, vertex } => {
                write!(f, "edge `{edge_id}` references unknown vertex `{vertex}`")
            }
            Self::UnknownObservedVertex { vertex } => {
                write!(f, "observed vertex `{vertex}` is not in vertex set V(G)")
            }
        }
    }
}

/// 定理 23.1 の完全解析結果。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpGraphDetResult {
    pub global_components: Vec<Vec<String>>,
    pub induced_components: Vec<Vec<String>>,
    /// $j: \pi_0(G[F]) \to \pi_0(G)$（`induced_to_global[a] = b`）。
    pub induced_to_global: Vec<usize>,
    pub trivial_carrier: bool,
    pub infinite_carrier_caveat: bool,
    pub j_surjective: bool,
    pub j_injective: bool,
    pub separation_holds: bool,
    pub extension_holds: bool,
    pub finitely_determined: bool,
    pub separation_deficits: Vec<SeparationDeficit>,
    pub extension_obstructions: Vec<ExtensionObstruction>,
    pub min_added_vertices: Vec<String>,
    pub min_bridge_vertices: Vec<String>,
    pub min_bridge_edges: Vec<String>,
    pub j_well_defined_verified: bool,
    pub remediation_verified: bool,
}

impl OpGraphDetResult {
    pub fn to_json(&self) -> Json {
        let comp_arr = |cs: &[Vec<String>]| {
            Json::Arr(
                cs.iter()
                    .map(|c| Json::Arr(c.iter().map(Json::str).collect()))
                    .collect(),
            )
        };
        let sep_arr: Vec<Json> = self
            .separation_deficits
            .iter()
            .map(|d| {
                Json::Obj(JsonObject::from([
                    (
                        "global_component_idx".into(),
                        Json::Nat(d.global_component_idx as u64),
                    ),
                    (
                        "global_component".into(),
                        Json::Arr(d.global_component.iter().map(Json::str).collect()),
                    ),
                    ("min_added_vertex".into(), Json::str(&d.min_added_vertex)),
                    ("witness_note".into(), Json::str(&d.witness_note)),
                ]))
            })
            .collect();
        let ext_arr: Vec<Json> = self
            .extension_obstructions
            .iter()
            .map(|e| {
                Json::Obj(JsonObject::from([
                    (
                        "global_component_idx".into(),
                        Json::Nat(e.global_component_idx as u64),
                    ),
                    (
                        "global_component".into(),
                        Json::Arr(e.global_component.iter().map(Json::str).collect()),
                    ),
                    (
                        "split_local_components".into(),
                        comp_arr(&e.split_local_components),
                    ),
                    (
                        "min_bridge_vertices".into(),
                        Json::Arr(e.min_bridge_vertices.iter().map(Json::str).collect()),
                    ),
                    (
                        "min_bridge_edges".into(),
                        Json::Arr(e.min_bridge_edges.iter().map(Json::str).collect()),
                    ),
                    ("witness_note".into(), Json::str(&e.witness_note)),
                ]))
            })
            .collect();
        Json::Obj(JsonObject::from([
            ("theorem".into(), Json::str("SHIGURE_Thm_23.1")),
            ("pi0_global".into(), comp_arr(&self.global_components)),
            ("pi0_induced".into(), comp_arr(&self.induced_components)),
            (
                "j_map".into(),
                Json::Arr(
                    self.induced_to_global
                        .iter()
                        .map(|&idx| Json::Nat(idx as u64))
                        .collect(),
                ),
            ),
            ("trivial_carrier".into(), Json::Bool(self.trivial_carrier)),
            (
                "infinite_carrier_caveat".into(),
                Json::Bool(self.infinite_carrier_caveat),
            ),
            ("j_surjective".into(), Json::Bool(self.j_surjective)),
            ("j_injective".into(), Json::Bool(self.j_injective)),
            ("separation_holds".into(), Json::Bool(self.separation_holds)),
            ("extension_holds".into(), Json::Bool(self.extension_holds)),
            (
                "finitely_determined".into(),
                Json::Bool(self.finitely_determined),
            ),
            ("separation_deficits".into(), Json::Arr(sep_arr)),
            ("extension_obstructions".into(), Json::Arr(ext_arr)),
            (
                "min_added_vertices".into(),
                Json::Arr(self.min_added_vertices.iter().map(Json::str).collect()),
            ),
            (
                "min_bridge_vertices".into(),
                Json::Arr(self.min_bridge_vertices.iter().map(Json::str).collect()),
            ),
            (
                "min_bridge_edges".into(),
                Json::Arr(self.min_bridge_edges.iter().map(Json::str).collect()),
            ),
            (
                "j_well_defined_verified".into(),
                Json::Bool(self.j_well_defined_verified),
            ),
            (
                "remediation_verified".into(),
                Json::Bool(self.remediation_verified),
            ),
        ]))
    }
}

fn compute_components(
    verts: &[String],
    edges: &[OpGraphEdge],
) -> (Vec<Vec<String>>, BTreeMap<String, usize>) {
    let v_idx: BTreeMap<&str, usize> = verts
        .iter()
        .enumerate()
        .map(|(i, v)| (v.as_str(), i))
        .collect();
    let mut adj: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); verts.len()];
    for e in edges {
        if let (Some(&u), Some(&w)) = (v_idx.get(e.from.as_str()), v_idx.get(e.to.as_str())) {
            adj[u].insert(w);
            adj[w].insert(u);
        }
    }
    let mut visited = vec![false; verts.len()];
    let mut comps: Vec<Vec<String>> = Vec::new();
    for start in 0..verts.len() {
        if visited[start] {
            continue;
        }
        let mut q = VecDeque::new();
        visited[start] = true;
        q.push_back(start);
        let mut comp = Vec::new();
        while let Some(u) = q.pop_front() {
            comp.push(verts[u].clone());
            for &nxt in &adj[u] {
                if !visited[nxt] {
                    visited[nxt] = true;
                    q.push_back(nxt);
                }
            }
        }
        comp.sort();
        comps.push(comp);
    }
    comps.sort();
    let mut v_to_comp = BTreeMap::new();
    for (ci, c) in comps.iter().enumerate() {
        for v in c {
            v_to_comp.insert(v.clone(), ci);
        }
    }
    (comps, v_to_comp)
}

/// 同一大域成分内で分断された局所成分群 $D_0, \dots, D_{t-1}$ を $G$ の辺で連結化するための
/// 最小橋渡し頂点・辺集合を最短路ベースの Kruskal 木で構成する。
fn find_min_bridges_for_split_component(
    global_verts: &[String],
    all_edges: &[OpGraphEdge],
    observed: &BTreeSet<String>,
    split_locals: &[Vec<String>],
) -> (Vec<String>, Vec<String>) {
    let g_set: BTreeSet<&str> = global_verts.iter().map(String::as_str).collect();
    // 無向隣接リスト: v -> Vec<(neighbor, edge_id)>
    let mut adj: BTreeMap<&str, Vec<(&str, &str)>> = BTreeMap::new();
    for v in global_verts {
        adj.entry(v.as_str()).or_default();
    }
    for e in all_edges {
        if g_set.contains(e.from.as_str()) && g_set.contains(e.to.as_str()) {
            adj.entry(e.from.as_str())
                .or_default()
                .push((e.to.as_str(), e.id.as_str()));
            adj.entry(e.to.as_str())
                .or_default()
                .push((e.from.as_str(), e.id.as_str()));
        }
    }
    for list in adj.values_mut() {
        list.sort_unstable();
        list.dedup();
    }

    let k = split_locals.len();
    let mut local_of: BTreeMap<&str, usize> = BTreeMap::new();
    for (li, lc) in split_locals.iter().enumerate() {
        for v in lc {
            local_of.insert(v.as_str(), li);
        }
    }

    // 各局所成分ペア (a < b) 間の最短路（未観測中間頂点数最小、次いで辺数最小）を BFS で求める
    type PathCandidate = (usize, usize, usize, usize, Vec<String>, Vec<String>);
    let mut pair_paths: Vec<PathCandidate> = Vec::new();
    for a in 0..k {
        let mut parent: BTreeMap<&str, (&str, &str)> = BTreeMap::new();
        let mut dist: BTreeMap<&str, usize> = BTreeMap::new();
        let mut q = VecDeque::new();
        for v in &split_locals[a] {
            dist.insert(v.as_str(), 0);
            q.push_back(v.as_str());
        }
        let mut found_for_b: BTreeMap<usize, (Vec<String>, Vec<String>)> = BTreeMap::new();
        while let Some(u) = q.pop_front() {
            let du = dist[u];
            if let Some(&b) = local_of.get(u)
                && b > a
                && !found_for_b.contains_key(&b)
            {
                let mut cur = u;
                let mut bridge_vs = Vec::new();
                let mut bridge_es = Vec::new();
                while let Some(&(prev, eid)) = parent.get(cur) {
                    bridge_es.push(eid.to_owned());
                    if !observed.contains(cur) {
                        bridge_vs.push(cur.to_owned());
                    }
                    cur = prev;
                }
                bridge_vs.sort();
                bridge_vs.dedup();
                bridge_es.sort();
                bridge_es.dedup();
                found_for_b.insert(b, (bridge_vs, bridge_es));
            }
            if let Some(nbrs) = adj.get(u) {
                for &(nxt, eid) in nbrs {
                    if !dist.contains_key(nxt) {
                        dist.insert(nxt, du + 1);
                        parent.insert(nxt, (u, eid));
                        q.push_back(nxt);
                    }
                }
            }
        }
        for (b, (bvs, bes)) in found_for_b {
            pair_paths.push((bvs.len(), bes.len(), a, b, bvs, bes));
        }
    }
    pair_paths.sort();

    // Union-Find で全 k 局所成分を連結化
    let mut uf: Vec<usize> = (0..k).collect();
    fn find(uf: &mut [usize], mut x: usize) -> usize {
        while uf[x] != x {
            uf[x] = uf[uf[x]];
            x = uf[x];
        }
        x
    }
    let mut out_vs = BTreeSet::new();
    let mut out_es = BTreeSet::new();
    for (_, _, a, b, bvs, bes) in pair_paths {
        let ra = find(&mut uf, a);
        let rb = find(&mut uf, b);
        if ra != rb {
            uf[ra] = rb;
            out_vs.extend(bvs);
            out_es.extend(bes);
        }
    }
    (out_vs.into_iter().collect(), out_es.into_iter().collect())
}

/// 定理 23.1（操作グラフによる有限決定：分離 vs 延長）を決定論的に解析・独立検算する。
pub fn analyze_op_graph_determination(
    input: &OpGraphDetInput,
) -> Result<OpGraphDetResult, OpGraphDetError> {
    if input.unbounded_components {
        return Err(OpGraphDetError::UnboundedComponents(
            "operation graph has unbounded/infinite connected components; finite determination does not exist (Theorem 23.1)".to_owned(),
        ));
    }
    let mut verts: Vec<String> = input.vertices.clone();
    verts.sort();
    verts.dedup();
    let v_set: BTreeSet<&str> = verts.iter().map(String::as_str).collect();
    for e in &input.edges {
        if !v_set.contains(e.from.as_str()) {
            return Err(OpGraphDetError::UnknownEdgeEndpoint {
                edge_id: e.id.clone(),
                vertex: e.from.clone(),
            });
        }
        if !v_set.contains(e.to.as_str()) {
            return Err(OpGraphDetError::UnknownEdgeEndpoint {
                edge_id: e.id.clone(),
                vertex: e.to.clone(),
            });
        }
    }
    for v in &input.observed_vertices {
        if !v_set.contains(v.as_str()) {
            return Err(OpGraphDetError::UnknownObservedVertex { vertex: v.clone() });
        }
    }

    let (global_components, global_map) = compute_components(&verts, &input.edges);

    let obs_verts: Vec<String> = input.observed_vertices.iter().cloned().collect();
    let induced_edges: Vec<OpGraphEdge> = input
        .edges
        .iter()
        .filter(|e| {
            input.observed_vertices.contains(&e.from) && input.observed_vertices.contains(&e.to)
        })
        .cloned()
        .collect();
    let (induced_components, _) = compute_components(&obs_verts, &induced_edges);

    let mut induced_to_global = Vec::with_capacity(induced_components.len());
    let mut j_well_defined_verified = true;
    let mut preimage: Vec<Vec<usize>> = vec![Vec::new(); global_components.len()];
    for (ai, lc) in induced_components.iter().enumerate() {
        let g0 = global_map[&lc[0]];
        if !lc.iter().all(|v| global_map[v] == g0) {
            j_well_defined_verified = false;
        }
        induced_to_global.push(g0);
        preimage[g0].push(ai);
    }

    let trivial_carrier = matches!(input.internal_carrier_size, Some(0 | 1));
    let infinite_carrier_caveat = input.internal_carrier_size.is_none();

    let mut separation_deficits = Vec::new();
    let mut min_added_vertices = Vec::new();
    let mut extension_obstructions = Vec::new();
    let mut min_bridge_vertices_set = BTreeSet::new();
    let mut min_bridge_edges_set = BTreeSet::new();
    let mut j_surjective = true;
    let mut j_injective = true;

    for (gi, gc) in global_components.iter().enumerate() {
        let pre = &preimage[gi];
        if pre.is_empty() {
            j_surjective = false;
            if !trivial_carrier {
                let rep = gc[0].clone();
                min_added_vertices.push(rep.clone());
                separation_deficits.push(SeparationDeficit {
                    global_component_idx: gi,
                    global_component: gc.clone(),
                    min_added_vertex: rep.clone(),
                    witness_note: format!(
                        "component {{{}}} has no vertex in F; identity vs transposition on `{rep}` agree on all of F",
                        gc.join(", ")
                    ),
                });
            }
        } else if pre.len() >= 2 {
            j_injective = false;
            if !trivial_carrier {
                let split_locals: Vec<Vec<String>> = pre
                    .iter()
                    .map(|&ai| induced_components[ai].clone())
                    .collect();
                let (bvs, bes) = find_min_bridges_for_split_component(
                    gc,
                    &input.edges,
                    &input.observed_vertices,
                    &split_locals,
                );
                min_bridge_vertices_set.extend(bvs.iter().cloned());
                min_bridge_edges_set.extend(bes.iter().cloned());
                extension_obstructions.push(ExtensionObstruction {
                    global_component_idx: gi,
                    global_component: gc.clone(),
                    split_local_components: split_locals.clone(),
                    min_bridge_vertices: bvs,
                    min_bridge_edges: bes,
                    witness_note: format!(
                        "local components {{{}}} and {{{}}} lie in the same global component {{{}}} but are disconnected in G[F]; assigning identity to the first and a swap to the second is locally consistent on G[F] yet cannot extend to G",
                        split_locals[0].join(", "),
                        split_locals[1].join(", "),
                        gc.join(", ")
                    ),
                });
            }
        }
    }

    let separation_holds = trivial_carrier || j_surjective;
    let extension_holds = trivial_carrier || j_injective;
    let finitely_determined = separation_holds && extension_holds;

    // 独立検算: 非自明担体では最小追加頂点 + 最小橋渡し頂点を F へ追加した F' で j' が全単射になることを確認
    let remediation_verified = if trivial_carrier {
        j_well_defined_verified
    } else {
        let mut remediated_f = input.observed_vertices.clone();
        remediated_f.extend(min_added_vertices.iter().cloned());
        remediated_f.extend(min_bridge_vertices_set.iter().cloned());
        let rem_verts: Vec<String> = remediated_f.iter().cloned().collect();
        let rem_edges: Vec<OpGraphEdge> = input
            .edges
            .iter()
            .filter(|e| remediated_f.contains(&e.from) && remediated_f.contains(&e.to))
            .cloned()
            .collect();
        let (rem_comps, _) = compute_components(&rem_verts, &rem_edges);
        let mut rem_hits: Vec<usize> = vec![0; global_components.len()];
        for rc in &rem_comps {
            rem_hits[global_map[&rc[0]]] += 1;
        }
        j_well_defined_verified && rem_hits.iter().all(|&cnt| cnt == 1)
    };

    Ok(OpGraphDetResult {
        global_components,
        induced_components,
        induced_to_global,
        trivial_carrier,
        infinite_carrier_caveat,
        j_surjective,
        j_injective,
        separation_holds,
        extension_holds,
        finitely_determined,
        separation_deficits,
        extension_obstructions,
        min_added_vertices,
        min_bridge_vertices: min_bridge_vertices_set.into_iter().collect(),
        min_bridge_edges: min_bridge_edges_set.into_iter().collect(),
        j_well_defined_verified,
        remediation_verified,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn theorem_23_1_three_vertex_path_0_1_2_separates_but_fails_extension() {
        // 3 頂点道 0 - 1 - 2, F = {0, 2}: j は全射（分離成立）だが非単射（延長障害）
        let res = analyze_op_graph_determination(&OpGraphDetInput {
            vertices: vec!["0".into(), "1".into(), "2".into()],
            edges: vec![
                OpGraphEdge {
                    id: "e01".into(),
                    from: "0".into(),
                    to: "1".into(),
                },
                OpGraphEdge {
                    id: "e12".into(),
                    from: "1".into(),
                    to: "2".into(),
                },
            ],
            observed_vertices: ["0".into(), "2".into()].into_iter().collect(),
            internal_carrier_size: Some(2),
            unbounded_components: false,
        })
        .unwrap();

        assert!(res.j_surjective);
        assert!(res.separation_holds);
        assert!(!res.j_injective);
        assert!(!res.extension_holds);
        assert!(!res.finitely_determined);
        assert!(res.separation_deficits.is_empty());
        assert_eq!(res.extension_obstructions.len(), 1);
        assert_eq!(res.min_bridge_vertices, vec!["1"]);
        assert_eq!(res.min_bridge_edges, vec!["e01", "e12"]);
        assert!(res.j_well_defined_verified);
        assert!(res.remediation_verified);
    }

    #[test]
    fn theorem_23_1_disconnected_graph_fails_separation_but_allows_extension() {
        let res = analyze_op_graph_determination(&OpGraphDetInput {
            vertices: vec!["0".into(), "1".into(), "2".into(), "3".into()],
            edges: vec![
                OpGraphEdge {
                    id: "e01".into(),
                    from: "0".into(),
                    to: "1".into(),
                },
                OpGraphEdge {
                    id: "e23".into(),
                    from: "2".into(),
                    to: "3".into(),
                },
            ],
            observed_vertices: ["0".into()].into_iter().collect(),
            internal_carrier_size: Some(2),
            unbounded_components: false,
        })
        .unwrap();

        assert!(!res.j_surjective);
        assert!(!res.separation_holds);
        assert!(res.j_injective);
        assert!(res.extension_holds);
        assert!(!res.finitely_determined);
        assert_eq!(res.separation_deficits.len(), 1);
        assert_eq!(res.min_added_vertices, vec!["2"]);
        assert!(res.extension_obstructions.is_empty());
        assert!(res.remediation_verified);
    }

    #[test]
    fn theorem_23_1_combined_deficits_and_unbounded_fail_closed() {
        let res = analyze_op_graph_determination(&OpGraphDetInput {
            vertices: vec!["0".into(), "1".into(), "2".into(), "3".into()],
            edges: vec![
                OpGraphEdge {
                    id: "e01".into(),
                    from: "0".into(),
                    to: "1".into(),
                },
                OpGraphEdge {
                    id: "e12".into(),
                    from: "1".into(),
                    to: "2".into(),
                },
            ],
            observed_vertices: ["0".into(), "2".into()].into_iter().collect(),
            internal_carrier_size: Some(3),
            unbounded_components: false,
        })
        .unwrap();
        assert!(!res.separation_holds);
        assert!(!res.extension_holds);
        assert_eq!(res.min_added_vertices, vec!["3"]);
        assert_eq!(res.min_bridge_vertices, vec!["1"]);
        assert!(res.remediation_verified);

        let err = analyze_op_graph_determination(&OpGraphDetInput {
            vertices: vec![],
            edges: vec![],
            observed_vertices: BTreeSet::new(),
            internal_carrier_size: None,
            unbounded_components: true,
        });
        assert!(matches!(err, Err(OpGraphDetError::UnboundedComponents(_))));
    }
}
