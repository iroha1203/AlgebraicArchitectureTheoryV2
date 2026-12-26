//! AAT 第21章後半（§21.8–21.14）の計算結果 JSON スキーマ
//! （`RepairObsOutcomeDetail`）。

use archsig_common::canonical::{Json, JsonObject};
use std::collections::BTreeMap;

// ---- 1. 適応的問い合わせ決定木 ----

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AdaptiveTreeNode {
    Leaf {
        output: String,
        candidates: Vec<String>,
    },
    Branch {
        query_id: String,
        query_cost: String,
        worst_subtree_cost: String,
        children: BTreeMap<String, AdaptiveTreeNode>,
    },
}

impl AdaptiveTreeNode {
    pub fn to_json(&self) -> Json {
        match self {
            AdaptiveTreeNode::Leaf { output, candidates } => Json::obj([
                ("kind", Json::str("leaf")),
                ("output", Json::str(output)),
                (
                    "candidates",
                    Json::Arr(candidates.iter().map(Json::str).collect()),
                ),
            ]),
            AdaptiveTreeNode::Branch {
                query_id,
                query_cost,
                worst_subtree_cost,
                children,
            } => {
                let mut child_obj = JsonObject::new();
                for (k, v) in children {
                    child_obj.insert(k.clone(), v.to_json());
                }
                Json::obj([
                    ("kind", Json::str("branch")),
                    ("query_id", Json::str(query_id)),
                    ("query_cost", Json::str(query_cost)),
                    ("worst_subtree_cost", Json::str(worst_subtree_cost)),
                    ("children", Json::Obj(child_obj)),
                ])
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EquivalentQueryGroup {
    pub representative: String,
    pub cost: String,
    pub aliases: Vec<String>,
}

impl EquivalentQueryGroup {
    pub fn to_json(&self) -> Json {
        Json::obj([
            ("representative", Json::str(&self.representative)),
            ("cost", Json::str(&self.cost)),
            (
                "aliases",
                Json::Arr(self.aliases.iter().map(Json::str).collect()),
            ),
        ])
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdaptiveTreeResult {
    pub candidate_count: usize,
    pub query_count: usize,
    pub deduplicated_query_count: usize,
    pub equivalent_query_groups: Vec<EquivalentQueryGroup>,
    pub pruned_constant_queries: Vec<String>,
    pub pruned_dp_equivalent_queries: usize,
    pub distinguishable: bool,
    pub indistinguishable_pair: Option<(String, String, String, String)>,
    pub static_optimal_cost: Option<String>,
    pub static_optimal_sets: Vec<Vec<String>>,
    pub adaptive_optimal_cost: Option<String>,
    pub tree: Option<AdaptiveTreeNode>,
    pub tree_verified: bool,
    pub dp_states_visited: usize,
}

impl AdaptiveTreeResult {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            (
                "candidate_count".into(),
                Json::Nat(self.candidate_count as u64),
            ),
            ("query_count".into(), Json::Nat(self.query_count as u64)),
            (
                "deduplicated_query_count".into(),
                Json::Nat(self.deduplicated_query_count as u64),
            ),
            (
                "equivalent_query_groups".into(),
                Json::Arr(
                    self.equivalent_query_groups
                        .iter()
                        .map(EquivalentQueryGroup::to_json)
                        .collect(),
                ),
            ),
            (
                "pruned_constant_queries".into(),
                Json::Arr(self.pruned_constant_queries.iter().map(Json::str).collect()),
            ),
            (
                "pruned_dp_equivalent_queries".into(),
                Json::Nat(self.pruned_dp_equivalent_queries as u64),
            ),
            ("distinguishable".into(), Json::Bool(self.distinguishable)),
            (
                "static_optimal_sets".into(),
                Json::Arr(
                    self.static_optimal_sets
                        .iter()
                        .map(|s| Json::Arr(s.iter().map(Json::str).collect()))
                        .collect(),
                ),
            ),
            ("tree_verified".into(), Json::Bool(self.tree_verified)),
            (
                "dp_states_visited".into(),
                Json::Nat(self.dp_states_visited as u64),
            ),
        ]);
        if let Some((c1, o1, c2, o2)) = &self.indistinguishable_pair {
            obj.insert(
                "indistinguishable_pair".into(),
                Json::obj([
                    ("first_candidate", Json::str(c1)),
                    ("first_output", Json::str(o1)),
                    ("second_candidate", Json::str(c2)),
                    ("second_output", Json::str(o2)),
                ]),
            );
        }
        if let Some(c) = &self.static_optimal_cost {
            obj.insert("static_optimal_cost".into(), Json::str(c));
        }
        if let Some(c) = &self.adaptive_optimal_cost {
            obj.insert("adaptive_optimal_cost".into(), Json::str(c));
        }
        if let Some(tree) = &self.tree {
            obj.insert("tree".into(), tree.to_json());
        }
        Json::Obj(obj)
    }
}

// ---- 2. 凍結範囲の三項保存則 ----

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScopeConservationEntry {
    pub scope_id: String,
    pub allowed_edges: Vec<String>,
    pub frozen_coord_count: usize,
    pub reidentification_reduction_dim: Option<usize>,
    pub h1_ambient_dim: Option<usize>,
    pub h1_scope_dim: Option<usize>,
    pub isomorphism_class_diff_dim: Option<usize>,
    pub m_dec_dim: Option<usize>,
    pub h0_ambient_dim: Option<usize>,
    pub h0_scope_dim: Option<usize>,
    pub field_identity_verified: Option<bool>,
    pub group_exponent: Option<String>,
    pub group_c0_quotient_order: Option<String>,
    pub group_h1_ambient_order: Option<String>,
    pub group_h1_scope_order: Option<String>,
    pub group_h1_ratio_order: Option<String>,
    pub group_dec_obstruction_order: Option<String>,
    pub group_frozen_order: Option<String>,
    pub group_identity_verified: Option<bool>,
}

impl ScopeConservationEntry {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            ("scope_id".into(), Json::str(&self.scope_id)),
            (
                "allowed_edges".into(),
                Json::Arr(self.allowed_edges.iter().map(Json::str).collect()),
            ),
            (
                "frozen_coord_count".into(),
                Json::Nat(self.frozen_coord_count as u64),
            ),
        ]);
        if let Some(v) = self.reidentification_reduction_dim {
            obj.insert("reidentification_reduction_dim".into(), Json::Nat(v as u64));
        }
        if let Some(v) = self.h1_ambient_dim {
            obj.insert("h1_ambient_dim".into(), Json::Nat(v as u64));
        }
        if let Some(v) = self.h1_scope_dim {
            obj.insert("h1_scope_dim".into(), Json::Nat(v as u64));
        }
        if let Some(v) = self.isomorphism_class_diff_dim {
            obj.insert("isomorphism_class_diff_dim".into(), Json::Nat(v as u64));
        }
        if let Some(v) = self.m_dec_dim {
            obj.insert("m_dec_dim".into(), Json::Nat(v as u64));
        }
        if let Some(v) = self.h0_ambient_dim {
            obj.insert("h0_ambient_dim".into(), Json::Nat(v as u64));
        }
        if let Some(v) = self.h0_scope_dim {
            obj.insert("h0_scope_dim".into(), Json::Nat(v as u64));
        }
        if let Some(v) = self.field_identity_verified {
            obj.insert("field_identity_verified".into(), Json::Bool(v));
        }
        if let Some(v) = &self.group_exponent {
            obj.insert("group_exponent".into(), Json::str(v));
        }
        if let Some(v) = &self.group_c0_quotient_order {
            obj.insert("group_c0_quotient_order".into(), Json::str(v));
        }
        if let Some(v) = &self.group_h1_ambient_order {
            obj.insert("group_h1_ambient_order".into(), Json::str(v));
        }
        if let Some(v) = &self.group_h1_scope_order {
            obj.insert("group_h1_scope_order".into(), Json::str(v));
        }
        if let Some(v) = &self.group_h1_ratio_order {
            obj.insert("group_h1_ratio_order".into(), Json::str(v));
        }
        if let Some(v) = &self.group_dec_obstruction_order {
            obj.insert("group_dec_obstruction_order".into(), Json::str(v));
        }
        if let Some(v) = &self.group_frozen_order {
            obj.insert("group_frozen_order".into(), Json::str(v));
        }
        if let Some(v) = self.group_identity_verified {
            obj.insert("group_identity_verified".into(), Json::Bool(v));
        }
        Json::Obj(obj)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConservationResult {
    pub complex_condition_verified: bool,
    pub scopes: Vec<ScopeConservationEntry>,
}

impl ConservationResult {
    pub fn to_json(&self) -> Json {
        Json::obj([
            (
                "complex_condition_verified",
                Json::Bool(self.complex_condition_verified),
            ),
            (
                "scopes",
                Json::Arr(
                    self.scopes
                        .iter()
                        .map(ScopeConservationEntry::to_json)
                        .collect(),
                ),
            ),
        ])
    }
}

// ---- 3. 整数アフィン修復の観測十分性と剰余障害 ----

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntegerRefutationPair {
    pub witness_v_star: Vec<String>,
    pub witness_v_alt: Vec<String>,
    pub direction_n: Vec<String>,
    pub obstruction_kind: String,
    pub shared_observation_values: Vec<(String, String)>,
    pub reeval_verified: bool,
}

impl IntegerRefutationPair {
    pub fn to_json(&self) -> Json {
        Json::obj([
            (
                "witness_v_star",
                Json::Arr(self.witness_v_star.iter().map(Json::str).collect()),
            ),
            (
                "witness_v_alt",
                Json::Arr(self.witness_v_alt.iter().map(Json::str).collect()),
            ),
            (
                "direction_n",
                Json::Arr(self.direction_n.iter().map(Json::str).collect()),
            ),
            ("obstruction_kind", Json::str(&self.obstruction_kind)),
            (
                "shared_observation_values",
                Json::Arr(
                    self.shared_observation_values
                        .iter()
                        .map(|(q, v)| Json::obj([("query", Json::str(q)), ("value", Json::str(v))]))
                        .collect(),
                ),
            ),
            ("reeval_verified", Json::Bool(self.reeval_verified)),
        ])
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntegerSufficiencyResult {
    pub empty_family: bool,
    pub all_unsolvable: bool,
    pub snf_diagonals: Vec<String>,
    pub cokernel_torsion: Vec<String>,
    pub cokernel_free_rank: usize,
    pub free_obstruction_vanishes_on_family: bool,
    pub finite_residue_sufficient_for_decidability: bool,
    pub sufficient_residue_readouts: Vec<String>,
    pub solvable_base_v_star: Option<Vec<String>>,
    pub solvable_base_h_star: Option<Vec<String>>,
    pub decidability_sufficient: bool,
    pub decidability_optimal_cost: Option<String>,
    pub decidability_minimal_sets: Vec<Vec<String>>,
    pub decidability_refutation: Option<IntegerRefutationPair>,
    pub concrete_output_sufficient: bool,
    pub concrete_output_optimal_cost: Option<String>,
    pub concrete_output_minimal_sets: Vec<Vec<String>>,
    pub concrete_output_refutation: Option<IntegerRefutationPair>,
    pub snf_verified: bool,
}

impl IntegerSufficiencyResult {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            ("empty_family".into(), Json::Bool(self.empty_family)),
            ("all_unsolvable".into(), Json::Bool(self.all_unsolvable)),
            (
                "snf_diagonals".into(),
                Json::Arr(self.snf_diagonals.iter().map(Json::str).collect()),
            ),
            (
                "cokernel_torsion".into(),
                Json::Arr(self.cokernel_torsion.iter().map(Json::str).collect()),
            ),
            (
                "cokernel_free_rank".into(),
                Json::Nat(self.cokernel_free_rank as u64),
            ),
            (
                "free_obstruction_vanishes_on_family".into(),
                Json::Bool(self.free_obstruction_vanishes_on_family),
            ),
            (
                "finite_residue_sufficient_for_decidability".into(),
                Json::Bool(self.finite_residue_sufficient_for_decidability),
            ),
            (
                "sufficient_residue_readouts".into(),
                Json::Arr(
                    self.sufficient_residue_readouts
                        .iter()
                        .map(Json::str)
                        .collect(),
                ),
            ),
            (
                "decidability_sufficient".into(),
                Json::Bool(self.decidability_sufficient),
            ),
            (
                "decidability_minimal_sets".into(),
                Json::Arr(
                    self.decidability_minimal_sets
                        .iter()
                        .map(|s| Json::Arr(s.iter().map(Json::str).collect()))
                        .collect(),
                ),
            ),
            (
                "concrete_output_sufficient".into(),
                Json::Bool(self.concrete_output_sufficient),
            ),
            (
                "concrete_output_minimal_sets".into(),
                Json::Arr(
                    self.concrete_output_minimal_sets
                        .iter()
                        .map(|s| Json::Arr(s.iter().map(Json::str).collect()))
                        .collect(),
                ),
            ),
            ("snf_verified".into(), Json::Bool(self.snf_verified)),
        ]);
        if let Some(v) = &self.solvable_base_v_star {
            obj.insert(
                "solvable_base_v_star".into(),
                Json::Arr(v.iter().map(Json::str).collect()),
            );
        }
        if let Some(h) = &self.solvable_base_h_star {
            obj.insert(
                "solvable_base_h_star".into(),
                Json::Arr(h.iter().map(Json::str).collect()),
            );
        }
        if let Some(c) = &self.decidability_optimal_cost {
            obj.insert("decidability_optimal_cost".into(), Json::str(c));
        }
        if let Some(r) = &self.decidability_refutation {
            obj.insert("decidability_refutation".into(), r.to_json());
        }
        if let Some(c) = &self.concrete_output_optimal_cost {
            obj.insert("concrete_output_optimal_cost".into(), Json::str(c));
        }
        if let Some(r) = &self.concrete_output_refutation {
            obj.insert("concrete_output_refutation".into(), r.to_json());
        }
        Json::Obj(obj)
    }
}

// ---- 4. 上書き置換と範囲×観測パレート最適化 ----

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScopeEvaluationEntry {
    pub scope_id: String,
    pub edges: Vec<String>,
    pub scope_cost: String,
    pub solvable_input_count: Option<usize>,
    pub all_unsolvable: bool,
    pub observation_sufficient: bool,
    pub min_observation_cost: Option<String>,
    pub optimal_query_sets: Vec<Vec<String>>,
    pub patch_min_observation_cost: Option<String>,
    pub effective_d_k: Vec<Vec<String>>,
    pub effective_b_k: Vec<String>,
    pub effective_input_b_k: Vec<Vec<String>>,
    pub b_k_rank: Option<usize>,
    pub reeval_verified: bool,
}

impl ScopeEvaluationEntry {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            ("scope_id".into(), Json::str(&self.scope_id)),
            (
                "edges".into(),
                Json::Arr(self.edges.iter().map(Json::str).collect()),
            ),
            ("scope_cost".into(), Json::str(&self.scope_cost)),
            ("all_unsolvable".into(), Json::Bool(self.all_unsolvable)),
            (
                "observation_sufficient".into(),
                Json::Bool(self.observation_sufficient),
            ),
            (
                "optimal_query_sets".into(),
                Json::Arr(
                    self.optimal_query_sets
                        .iter()
                        .map(|s| Json::Arr(s.iter().map(Json::str).collect()))
                        .collect(),
                ),
            ),
            (
                "effective_d_k".into(),
                Json::Arr(
                    self.effective_d_k
                        .iter()
                        .map(|r| Json::Arr(r.iter().map(Json::str).collect()))
                        .collect(),
                ),
            ),
            (
                "effective_b_k".into(),
                Json::Arr(self.effective_b_k.iter().map(Json::str).collect()),
            ),
            (
                "effective_input_b_k".into(),
                Json::Arr(
                    self.effective_input_b_k
                        .iter()
                        .map(|r| Json::Arr(r.iter().map(Json::str).collect()))
                        .collect(),
                ),
            ),
            ("reeval_verified".into(), Json::Bool(self.reeval_verified)),
        ]);
        if let Some(cnt) = self.solvable_input_count {
            obj.insert("solvable_input_count".into(), Json::Nat(cnt as u64));
        }
        if let Some(c) = &self.min_observation_cost {
            obj.insert("min_observation_cost".into(), Json::str(c));
        }
        if let Some(c) = &self.patch_min_observation_cost {
            obj.insert("patch_min_observation_cost".into(), Json::str(c));
        }
        if let Some(r) = self.b_k_rank {
            obj.insert("b_k_rank".into(), Json::Nat(r as u64));
        }
        Json::Obj(obj)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParetoPointEntry {
    pub scope_id: String,
    pub scope_cost: String,
    pub min_observation_cost: String,
    pub optimal_query_set: Vec<String>,
    pub supported_by_positive_weights: bool,
}

impl ParetoPointEntry {
    pub fn to_json(&self) -> Json {
        Json::obj([
            ("scope_id", Json::str(&self.scope_id)),
            ("scope_cost", Json::str(&self.scope_cost)),
            (
                "min_observation_cost",
                Json::str(&self.min_observation_cost),
            ),
            (
                "optimal_query_set",
                Json::Arr(self.optimal_query_set.iter().map(Json::str).collect()),
            ),
            (
                "supported_by_positive_weights",
                Json::Bool(self.supported_by_positive_weights),
            ),
        ])
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WeightedMinimumEntry {
    pub query_id: String,
    pub alpha: String,
    pub beta: String,
    pub scope_id: String,
    pub scope_cost: String,
    pub observation_cost: String,
    pub weighted_objective: String,
}

impl WeightedMinimumEntry {
    pub fn to_json(&self) -> Json {
        Json::obj([
            ("query_id", Json::str(&self.query_id)),
            ("alpha", Json::str(&self.alpha)),
            ("beta", Json::str(&self.beta)),
            ("scope_id", Json::str(&self.scope_id)),
            ("scope_cost", Json::str(&self.scope_cost)),
            ("observation_cost", Json::str(&self.observation_cost)),
            ("weighted_objective", Json::str(&self.weighted_objective)),
        ])
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OverwriteComparisonEntry {
    pub left_scope: String,
    pub right_scope: String,
    pub kernel_included: bool,
    pub left_cost_ge_right: Option<bool>,
}

impl OverwriteComparisonEntry {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            ("left_scope".into(), Json::str(&self.left_scope)),
            ("right_scope".into(), Json::str(&self.right_scope)),
            ("kernel_included".into(), Json::Bool(self.kernel_included)),
        ]);
        if let Some(b) = self.left_cost_ge_right {
            obj.insert("left_cost_ge_right".into(), Json::Bool(b));
        }
        Json::Obj(obj)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OverwriteParetoResult {
    pub mode: String,
    pub linear_invertibility_verified: bool,
    pub face_linear_compatibility_verified: bool,
    pub monotonicity_verified: bool,
    pub scope_evaluations: Vec<ScopeEvaluationEntry>,
    pub pareto_front: Vec<ParetoPointEntry>,
    pub has_sufficient_pair: bool,
    pub weighted_minima: Vec<WeightedMinimumEntry>,
    pub comparisons: Vec<OverwriteComparisonEntry>,
}

impl OverwriteParetoResult {
    pub fn to_json(&self) -> Json {
        Json::obj([
            ("mode", Json::str(&self.mode)),
            (
                "linear_invertibility_verified",
                Json::Bool(self.linear_invertibility_verified),
            ),
            (
                "face_linear_compatibility_verified",
                Json::Bool(self.face_linear_compatibility_verified),
            ),
            (
                "monotonicity_verified",
                Json::Bool(self.monotonicity_verified),
            ),
            (
                "scope_evaluations",
                Json::Arr(
                    self.scope_evaluations
                        .iter()
                        .map(ScopeEvaluationEntry::to_json)
                        .collect(),
                ),
            ),
            (
                "pareto_front",
                Json::Arr(
                    self.pareto_front
                        .iter()
                        .map(ParetoPointEntry::to_json)
                        .collect(),
                ),
            ),
            ("has_sufficient_pair", Json::Bool(self.has_sufficient_pair)),
            (
                "weighted_minima",
                Json::Arr(
                    self.weighted_minima
                        .iter()
                        .map(WeightedMinimumEntry::to_json)
                        .collect(),
                ),
            ),
            (
                "comparisons",
                Json::Arr(
                    self.comparisons
                        .iter()
                        .map(OverwriteComparisonEntry::to_json)
                        .collect(),
                ),
            ),
        ])
    }
}

// ---- 統合結果詳細 ----

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RepairObsOutcomeDetail {
    pub adaptive: Option<AdaptiveTreeResult>,
    pub conservation: Option<ConservationResult>,
    pub integer_sufficiency: Option<IntegerSufficiencyResult>,
    pub overwrite_pareto: Option<OverwriteParetoResult>,
}

impl RepairObsOutcomeDetail {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::new();
        if let Some(a) = &self.adaptive {
            obj.insert("adaptive".into(), a.to_json());
        }
        if let Some(c) = &self.conservation {
            obj.insert("conservation".into(), c.to_json());
        }
        if let Some(i) = &self.integer_sufficiency {
            obj.insert("integer_sufficiency".into(), i.to_json());
        }
        if let Some(p) = &self.overwrite_pareto {
            obj.insert("overwrite_pareto".into(), p.to_json());
        }
        Json::Obj(obj)
    }
}
