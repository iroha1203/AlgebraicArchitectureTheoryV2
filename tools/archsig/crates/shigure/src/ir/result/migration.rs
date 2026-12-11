//! AAT 付録 E（§E.1–E.5）`shigure_migration_plan` の計算結果 JSON 構造体。

use archsig_common::canonical::{Json, JsonObject};
use std::collections::BTreeMap;

// ---- 1. 名前付き接続の移行幅・一時資源最適化結果 ----

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NamedBridgeStageEntry {
    pub step_index: usize,
    pub moved_vertices: Vec<String>,
    pub cumulative_migrated: Vec<String>,
    pub minimal_bridges: Vec<String>,
    pub bridge_count: usize,
}

impl NamedBridgeStageEntry {
    pub fn to_json(&self) -> Json {
        Json::obj([
            ("step_index", Json::Nat(self.step_index as u64)),
            (
                "moved_vertices",
                Json::Arr(self.moved_vertices.iter().map(Json::str).collect()),
            ),
            (
                "cumulative_migrated",
                Json::Arr(self.cumulative_migrated.iter().map(Json::str).collect()),
            ),
            (
                "minimal_bridges",
                Json::Arr(self.minimal_bridges.iter().map(Json::str).collect()),
            ),
            ("bridge_count", Json::Nat(self.bridge_count as u64)),
        ])
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NamedBridgesResult {
    pub vertex_count: usize,
    pub edge_count: usize,
    pub max_width: Option<u64>,
    pub bridge_budget: Option<u64>,
    pub min_peak_bridges: Option<u64>,
    pub optimal_stages: Vec<NamedBridgeStageEntry>,
    pub feasible_within_budget: Option<bool>,
    pub min_required_width: Option<u64>,
    pub fixed_stages_peak: Option<u64>,
    pub fixed_stage_entries: Vec<NamedBridgeStageEntry>,
    pub reeval_verified: bool,
}

impl NamedBridgesResult {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            ("vertex_count".into(), Json::Nat(self.vertex_count as u64)),
            ("edge_count".into(), Json::Nat(self.edge_count as u64)),
            (
                "optimal_stages".into(),
                Json::Arr(
                    self.optimal_stages
                        .iter()
                        .map(NamedBridgeStageEntry::to_json)
                        .collect(),
                ),
            ),
            (
                "fixed_stage_entries".into(),
                Json::Arr(
                    self.fixed_stage_entries
                        .iter()
                        .map(NamedBridgeStageEntry::to_json)
                        .collect(),
                ),
            ),
            ("reeval_verified".into(), Json::Bool(self.reeval_verified)),
        ]);
        if let Some(w) = self.max_width {
            obj.insert("max_width".into(), Json::Nat(w));
        }
        if let Some(b) = self.bridge_budget {
            obj.insert("bridge_budget".into(), Json::Nat(b));
        }
        if let Some(p) = self.min_peak_bridges {
            obj.insert("min_peak_bridges".into(), Json::Nat(p));
        }
        if let Some(ok) = self.feasible_within_budget {
            obj.insert("feasible_within_budget".into(), Json::Bool(ok));
        }
        if let Some(rw) = self.min_required_width {
            obj.insert("min_required_width".into(), Json::Nat(rw));
        }
        if let Some(fp) = self.fixed_stages_peak {
            obj.insert("fixed_stages_peak".into(), Json::Nat(fp));
        }
        Json::Obj(obj)
    }
}

// ---- 2. 有限状態有向多重グラフ最適化結果（定理 E.5）----

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptimalWordEdgeEntry {
    pub edge_id: String,
    pub from: String,
    pub to: String,
    pub cost: String,
    pub width: u64,
}

impl OptimalWordEdgeEntry {
    pub fn to_json(&self) -> Json {
        Json::obj([
            ("edge_id", Json::str(&self.edge_id)),
            ("from", Json::str(&self.from)),
            ("to", Json::str(&self.to)),
            ("cost", Json::str(&self.cost)),
            ("width", Json::Nat(self.width)),
        ])
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptimalWordGraphResult {
    pub states: Vec<String>,
    pub edges: Vec<OptimalWordEdgeEntry>,
    pub has_zero_cost_cycles: bool,
    pub zero_cost_cycle_edges: Vec<String>,
}

impl OptimalWordGraphResult {
    pub fn to_json(&self) -> Json {
        Json::obj([
            (
                "states",
                Json::Arr(self.states.iter().map(Json::str).collect()),
            ),
            (
                "edges",
                Json::Arr(
                    self.edges
                        .iter()
                        .map(OptimalWordEdgeEntry::to_json)
                        .collect(),
                ),
            ),
            (
                "has_zero_cost_cycles",
                Json::Bool(self.has_zero_cost_cycles),
            ),
            (
                "zero_cost_cycle_edges",
                Json::Arr(self.zero_cost_cycle_edges.iter().map(Json::str).collect()),
            ),
        ])
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StateGraphResult {
    pub state_count: usize,
    pub filtered_edge_count: usize,
    pub reachable: bool,
    pub min_peak_resource: Option<u64>,
    pub min_total_cost: Option<String>,
    pub witness_path_states: Vec<String>,
    pub witness_path_edges: Vec<String>,
    pub distances_from_start: BTreeMap<String, String>,
    pub distances_to_goal: BTreeMap<String, String>,
    pub optimal_word_graph: Option<OptimalWordGraphResult>,
    pub reeval_verified: bool,
}

impl StateGraphResult {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            ("state_count".into(), Json::Nat(self.state_count as u64)),
            (
                "filtered_edge_count".into(),
                Json::Nat(self.filtered_edge_count as u64),
            ),
            ("reachable".into(), Json::Bool(self.reachable)),
            (
                "witness_path_states".into(),
                Json::Arr(self.witness_path_states.iter().map(Json::str).collect()),
            ),
            (
                "witness_path_edges".into(),
                Json::Arr(self.witness_path_edges.iter().map(Json::str).collect()),
            ),
            (
                "distances_from_start".into(),
                Json::Obj(
                    self.distances_from_start
                        .iter()
                        .map(|(k, v)| (k.clone(), Json::str(v)))
                        .collect(),
                ),
            ),
            (
                "distances_to_goal".into(),
                Json::Obj(
                    self.distances_to_goal
                        .iter()
                        .map(|(k, v)| (k.clone(), Json::str(v)))
                        .collect(),
                ),
            ),
            ("reeval_verified".into(), Json::Bool(self.reeval_verified)),
        ]);
        if let Some(rho) = self.min_peak_resource {
            obj.insert("min_peak_resource".into(), Json::Nat(rho));
        }
        if let Some(cost) = &self.min_total_cost {
            obj.insert("min_total_cost".into(), Json::str(cost));
        }
        if let Some(g) = &self.optimal_word_graph {
            obj.insert("optimal_word_graph".into(), g.to_json());
        }
        Json::Obj(obj)
    }
}

// ---- 3. 時間付き局所費用の木分解合成と最適経路 groupoid 結果（定理 E.6）----

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GroupoidMorphismEntry {
    pub source_object_index: usize,
    pub target_object_index: usize,
    pub components: Vec<String>,
    pub inverse_components: Vec<String>,
    pub is_identity: bool,
}

impl GroupoidMorphismEntry {
    pub fn to_json(&self) -> Json {
        Json::obj([
            (
                "source_object_index",
                Json::Nat(self.source_object_index as u64),
            ),
            (
                "target_object_index",
                Json::Nat(self.target_object_index as u64),
            ),
            (
                "components",
                Json::Arr(self.components.iter().map(Json::str).collect()),
            ),
            (
                "inverse_components",
                Json::Arr(self.inverse_components.iter().map(Json::str).collect()),
            ),
            ("is_identity", Json::Bool(self.is_identity)),
        ])
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GroupoidCompositionEntry {
    pub left_index: usize,
    pub right_index: usize,
    pub composite_index: usize,
}

impl GroupoidCompositionEntry {
    pub fn to_json(&self) -> Json {
        Json::obj([
            ("left_index", Json::Nat(self.left_index as u64)),
            ("right_index", Json::Nat(self.right_index as u64)),
            ("composite_index", Json::Nat(self.composite_index as u64)),
        ])
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptimalGroupoidResult {
    pub object_count: usize,
    pub morphism_count: usize,
    pub isomorphism_class_count: usize,
    pub automorphism_counts: Vec<usize>,
    pub morphisms: Vec<GroupoidMorphismEntry>,
    pub compositions: Vec<GroupoidCompositionEntry>,
    pub cost_invariance_verified: Option<bool>,
    pub groupoid_verified: bool,
}

impl OptimalGroupoidResult {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            ("object_count".into(), Json::Nat(self.object_count as u64)),
            (
                "morphism_count".into(),
                Json::Nat(self.morphism_count as u64),
            ),
            (
                "isomorphism_class_count".into(),
                Json::Nat(self.isomorphism_class_count as u64),
            ),
            (
                "automorphism_counts".into(),
                Json::Arr(
                    self.automorphism_counts
                        .iter()
                        .map(|&n| Json::Nat(n as u64))
                        .collect(),
                ),
            ),
            (
                "morphisms".into(),
                Json::Arr(
                    self.morphisms
                        .iter()
                        .map(GroupoidMorphismEntry::to_json)
                        .collect(),
                ),
            ),
            (
                "compositions".into(),
                Json::Arr(
                    self.compositions
                        .iter()
                        .map(GroupoidCompositionEntry::to_json)
                        .collect(),
                ),
            ),
            (
                "groupoid_verified".into(),
                Json::Bool(self.groupoid_verified),
            ),
        ]);
        if let Some(verified) = self.cost_invariance_verified {
            obj.insert("cost_invariance_verified".into(), Json::Bool(verified));
        }
        Json::Obj(obj)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TreeGroupoidResult {
    pub steps: usize,
    pub bag_count: usize,
    pub empty_family: bool,
    pub min_total_cost: Option<String>,
    pub optimal_objects: Vec<BTreeMap<String, String>>,
    pub groupoid: Option<OptimalGroupoidResult>,
    pub reeval_verified: bool,
}

impl TreeGroupoidResult {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            ("steps".into(), Json::Nat(self.steps as u64)),
            ("bag_count".into(), Json::Nat(self.bag_count as u64)),
            ("empty_family".into(), Json::Bool(self.empty_family)),
            (
                "optimal_objects".into(),
                Json::Arr(
                    self.optimal_objects
                        .iter()
                        .map(|m| {
                            Json::Obj(m.iter().map(|(k, v)| (k.clone(), Json::str(v))).collect())
                        })
                        .collect(),
                ),
            ),
            ("reeval_verified".into(), Json::Bool(self.reeval_verified)),
        ]);
        if let Some(c) = &self.min_total_cost {
            obj.insert("min_total_cost".into(), Json::str(c));
        }
        if let Some(g) = &self.groupoid {
            obj.insert("groupoid".into(), g.to_json());
        }
        Json::Obj(obj)
    }
}

// ---- 統合出力詳細 ----

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MigrationPlanOutcomeDetail {
    pub task_name: String,
    pub named_bridges: Option<NamedBridgesResult>,
    pub state_graph: Option<StateGraphResult>,
    pub tree_groupoid: Option<TreeGroupoidResult>,
}

impl MigrationPlanOutcomeDetail {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([("task_name".into(), Json::str(&self.task_name))]);
        if let Some(nb) = &self.named_bridges {
            obj.insert("named_bridges".into(), nb.to_json());
        }
        if let Some(sg) = &self.state_graph {
            obj.insert("state_graph".into(), sg.to_json());
        }
        if let Some(tg) = &self.tree_groupoid {
            obj.insert("tree_groupoid".into(), tg.to_json());
        }
        Json::Obj(obj)
    }
}
