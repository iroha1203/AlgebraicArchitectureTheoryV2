//! AAT 第23章 §23.4 `hankel_realization` 計算の出力詳細 JSON 構造。

use crate::ir::result::ReevalCheck;
use archsig_common::canonical::{Json, JsonObject};

fn matrix_to_json(mat: &[Vec<String>]) -> Json {
    Json::Arr(
        mat.iter()
            .map(|r| Json::Arr(r.iter().map(Json::str).collect()))
            .collect(),
    )
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HankelSortMinimalityEntry {
    pub sort: String,
    pub state_dim: usize,
    pub reachability_rank: usize,
    pub reachability_surjective: bool,
    pub reachability_cokernel_torsion: Vec<String>,
    pub observability_rank: usize,
    pub observability_injective: bool,
    pub dual_observability_surjective: bool,
    pub observability_cokernel_torsion: Vec<String>,
}

impl HankelSortMinimalityEntry {
    pub fn to_json(&self) -> Json {
        Json::obj([
            ("sort", Json::str(&self.sort)),
            ("state_dim", Json::Nat(self.state_dim as u64)),
            (
                "reachability_rank",
                Json::Nat(self.reachability_rank as u64),
            ),
            (
                "reachability_surjective",
                Json::Bool(self.reachability_surjective),
            ),
            (
                "reachability_cokernel_torsion",
                Json::Arr(
                    self.reachability_cokernel_torsion
                        .iter()
                        .map(Json::str)
                        .collect(),
                ),
            ),
            (
                "observability_rank",
                Json::Nat(self.observability_rank as u64),
            ),
            (
                "observability_injective",
                Json::Bool(self.observability_injective),
            ),
            (
                "dual_observability_surjective",
                Json::Bool(self.dual_observability_surjective),
            ),
            (
                "observability_cokernel_torsion",
                Json::Arr(
                    self.observability_cokernel_torsion
                        .iter()
                        .map(Json::str)
                        .collect(),
                ),
            ),
        ])
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HankelMinimalityDetail {
    pub all_minimal: bool,
    pub word_bound_d: usize,
    pub per_sort: Vec<HankelSortMinimalityEntry>,
}

impl HankelMinimalityDetail {
    pub fn to_json(&self) -> Json {
        Json::obj([
            ("all_minimal", Json::Bool(self.all_minimal)),
            ("word_bound_d", Json::Nat(self.word_bound_d as u64)),
            (
                "per_sort",
                Json::Arr(self.per_sort.iter().map(|e| e.to_json()).collect()),
            ),
        ])
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReconstructedSortRealization {
    pub sort: String,
    pub hankel_rank: usize,
    pub snf_diagonals: Vec<String>,
    pub input_matrix: Vec<Vec<String>>,
    pub output_matrix: Vec<Vec<String>>,
}

impl ReconstructedSortRealization {
    pub fn to_json(&self) -> Json {
        Json::obj([
            ("sort", Json::str(&self.sort)),
            ("hankel_rank", Json::Nat(self.hankel_rank as u64)),
            (
                "snf_diagonals",
                Json::Arr(self.snf_diagonals.iter().map(Json::str).collect()),
            ),
            ("input_matrix", matrix_to_json(&self.input_matrix)),
            ("output_matrix", matrix_to_json(&self.output_matrix)),
        ])
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReconstructedOpRealization {
    pub op: String,
    pub src: String,
    pub dst: String,
    pub matrix: Vec<Vec<String>>,
}

impl ReconstructedOpRealization {
    pub fn to_json(&self) -> Json {
        Json::obj([
            ("op", Json::str(&self.op)),
            ("src", Json::str(&self.src)),
            ("dst", Json::str(&self.dst)),
            ("matrix", matrix_to_json(&self.matrix)),
        ])
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HankelSynthesisDetail {
    pub condition1_satisfied: bool,
    pub condition2_satisfied: bool,
    pub condition3_satisfied: bool,
    pub condition1_failures: Vec<String>,
    pub condition2_failures: Vec<String>,
    pub condition3_failures: Vec<String>,
    pub reconstructed_sorts: Vec<ReconstructedSortRealization>,
    pub reconstructed_ops: Vec<ReconstructedOpRealization>,
    pub table_entries_checked: usize,
    pub reevaluation: ReevalCheck,
}

impl HankelSynthesisDetail {
    pub fn to_json(&self) -> Json {
        Json::obj([
            (
                "condition1_satisfied",
                Json::Bool(self.condition1_satisfied),
            ),
            (
                "condition2_satisfied",
                Json::Bool(self.condition2_satisfied),
            ),
            (
                "condition3_satisfied",
                Json::Bool(self.condition3_satisfied),
            ),
            (
                "condition1_failures",
                Json::Arr(self.condition1_failures.iter().map(Json::str).collect()),
            ),
            (
                "condition2_failures",
                Json::Arr(self.condition2_failures.iter().map(Json::str).collect()),
            ),
            (
                "condition3_failures",
                Json::Arr(self.condition3_failures.iter().map(Json::str).collect()),
            ),
            (
                "reconstructed_sorts",
                Json::Arr(
                    self.reconstructed_sorts
                        .iter()
                        .map(|s| s.to_json())
                        .collect(),
                ),
            ),
            (
                "reconstructed_ops",
                Json::Arr(self.reconstructed_ops.iter().map(|o| o.to_json()).collect()),
            ),
            (
                "table_entries_checked",
                Json::Nat(self.table_entries_checked as u64),
            ),
            ("reevaluation", self.reevaluation.to_json()),
        ])
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HankelSeparatingWord {
    pub path: Vec<String>,
    pub src: String,
    pub dst: String,
    pub length: usize,
    pub left_value: Vec<Vec<String>>,
    pub right_value: Vec<Vec<String>>,
}

impl HankelSeparatingWord {
    pub fn to_json(&self) -> Json {
        Json::obj([
            ("path", Json::Arr(self.path.iter().map(Json::str).collect())),
            ("src", Json::str(&self.src)),
            ("dst", Json::str(&self.dst)),
            ("length", Json::Nat(self.length as u64)),
            ("left_value", matrix_to_json(&self.left_value)),
            ("right_value", matrix_to_json(&self.right_value)),
        ])
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HankelIsoSortEntry {
    pub sort: String,
    pub phi_matrix: Vec<Vec<String>>,
    pub phi_inv_matrix: Vec<Vec<String>>,
}

impl HankelIsoSortEntry {
    pub fn to_json(&self) -> Json {
        Json::obj([
            ("sort", Json::str(&self.sort)),
            ("phi_matrix", matrix_to_json(&self.phi_matrix)),
            ("phi_inv_matrix", matrix_to_json(&self.phi_inv_matrix)),
        ])
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HankelComparisonDetail {
    pub left_minimal: bool,
    pub right_minimal: bool,
    pub left_minimality: Vec<HankelSortMinimalityEntry>,
    pub right_minimality: Vec<HankelSortMinimalityEntry>,
    pub word_bound_2n_minus_1: usize,
    pub agrees_up_to_length: usize,
    pub isomorphic: bool,
    pub isomorphisms: Vec<HankelIsoSortEntry>,
    pub shortest_separating_word: Option<HankelSeparatingWord>,
    pub reevaluation: ReevalCheck,
}

impl HankelComparisonDetail {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            ("left_minimal".into(), Json::Bool(self.left_minimal)),
            ("right_minimal".into(), Json::Bool(self.right_minimal)),
            (
                "left_minimality".into(),
                Json::Arr(self.left_minimality.iter().map(|e| e.to_json()).collect()),
            ),
            (
                "right_minimality".into(),
                Json::Arr(self.right_minimality.iter().map(|e| e.to_json()).collect()),
            ),
            (
                "word_bound_2n_minus_1".into(),
                Json::Nat(self.word_bound_2n_minus_1 as u64),
            ),
            (
                "agrees_up_to_length".into(),
                Json::Nat(self.agrees_up_to_length as u64),
            ),
            ("isomorphic".into(), Json::Bool(self.isomorphic)),
            (
                "isomorphisms".into(),
                Json::Arr(self.isomorphisms.iter().map(|i| i.to_json()).collect()),
            ),
            ("reevaluation".into(), self.reevaluation.to_json()),
        ]);
        if let Some(sep) = &self.shortest_separating_word {
            obj.insert("shortest_separating_word".into(), sep.to_json());
        }
        Json::Obj(obj)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HankelOutcomeDetail {
    pub minimality: Option<HankelMinimalityDetail>,
    pub synthesis: Option<HankelSynthesisDetail>,
    pub comparison: Option<HankelComparisonDetail>,
}

impl HankelOutcomeDetail {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::new();
        if let Some(m) = &self.minimality {
            obj.insert("minimality".into(), m.to_json());
        }
        if let Some(s) = &self.synthesis {
            obj.insert("synthesis".into(), s.to_json());
        }
        if let Some(c) = &self.comparison {
            obj.insert("comparison".into(), c.to_json());
        }
        Json::Obj(obj)
    }
}
