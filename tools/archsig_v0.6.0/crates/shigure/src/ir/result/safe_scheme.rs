//! AAT 第24章（§24.1–24.6）最大安全状態スキーム計算の出力詳細 JSON 構造。

use crate::ir::result::{EmptyWitness, ReevalCheck};
use archsig_common::canonical::{Json, JsonObject};
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SafeSchemeClosureIdentity {
    pub op_name: String,
    pub from_location: Option<String>,
    pub to_location: Option<String>,
    pub generator_idx: usize,
    pub generator_poly: String,
    pub pulled_back_poly: String,
    pub cofactors: Vec<String>,
    pub basis_generators: Vec<String>,
    pub verified: bool,
}

impl SafeSchemeClosureIdentity {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            ("op_name".into(), Json::str(&self.op_name)),
            ("generator_idx".into(), Json::Nat(self.generator_idx as u64)),
            ("generator_poly".into(), Json::str(&self.generator_poly)),
            ("pulled_back_poly".into(), Json::str(&self.pulled_back_poly)),
            (
                "cofactors".into(),
                Json::Arr(self.cofactors.iter().map(Json::str).collect()),
            ),
            (
                "basis_generators".into(),
                Json::Arr(self.basis_generators.iter().map(Json::str).collect()),
            ),
            ("verified".into(), Json::Bool(self.verified)),
        ]);
        if let Some(loc) = &self.from_location {
            obj.insert("from_location".into(), Json::str(loc));
        }
        if let Some(loc) = &self.to_location {
            obj.insert("to_location".into(), Json::str(loc));
        }
        Json::Obj(obj)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SafeSchemeStateResult {
    pub id: String,
    pub initial_control_location: Option<String>,
    pub safe_for_all_words: bool,
    pub initial_laws_satisfied: bool,
    pub counterexample_word: Option<Vec<String>>,
    pub counterexample_args: Option<Vec<BTreeMap<String, String>>>,
    pub violating_law: Option<String>,
    pub reached_control_location: Option<String>,
    pub reached_state: Option<BTreeMap<String, String>>,
    pub residual_value: Option<String>,
    pub verified: bool,
}

impl SafeSchemeStateResult {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            ("id".into(), Json::str(&self.id)),
            (
                "safe_for_all_words".into(),
                Json::Bool(self.safe_for_all_words),
            ),
            (
                "initial_laws_satisfied".into(),
                Json::Bool(self.initial_laws_satisfied),
            ),
            ("verified".into(), Json::Bool(self.verified)),
        ]);
        if let Some(loc) = &self.initial_control_location {
            obj.insert("initial_control_location".into(), Json::str(loc));
        }
        if let Some(word) = &self.counterexample_word {
            obj.insert(
                "counterexample_word".into(),
                Json::Arr(word.iter().map(Json::str).collect()),
            );
        }
        if let Some(args_seq) = &self.counterexample_args {
            let arr = args_seq
                .iter()
                .map(|step_args| {
                    let mut m = JsonObject::new();
                    for (k, v) in step_args {
                        m.insert(k.clone(), Json::str(v));
                    }
                    Json::Obj(m)
                })
                .collect();
            obj.insert("counterexample_args".into(), Json::Arr(arr));
        }
        if let Some(law) = &self.violating_law {
            obj.insert("violating_law".into(), Json::str(law));
        }
        if let Some(loc) = &self.reached_control_location {
            obj.insert("reached_control_location".into(), Json::str(loc));
        }
        if let Some(reached) = &self.reached_state {
            let mut r_obj = JsonObject::new();
            for (k, v) in reached {
                r_obj.insert(k.clone(), Json::str(v));
            }
            obj.insert("reached_state".into(), Json::Obj(r_obj));
        }
        if let Some(res) = &self.residual_value {
            obj.insert("residual_value".into(), Json::str(res));
        }
        Json::Obj(obj)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SafeSchemeDualStateResult {
    pub id: String,
    pub initial_control_location: Option<String>,
    pub safe_for_all_words: bool,
    pub initial_laws_satisfied: bool,
    pub counterexample_word: Option<Vec<String>>,
    pub counterexample_args: Option<Vec<BTreeMap<String, String>>>,
    pub violating_law: Option<String>,
    pub reached_control_location: Option<String>,
    pub reached_state: Option<BTreeMap<String, (String, String)>>,
    pub residual_const: Option<String>,
    pub residual_eps: Option<String>,
    pub verified: bool,
}

impl SafeSchemeDualStateResult {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            ("id".into(), Json::str(&self.id)),
            (
                "safe_for_all_words".into(),
                Json::Bool(self.safe_for_all_words),
            ),
            (
                "initial_laws_satisfied".into(),
                Json::Bool(self.initial_laws_satisfied),
            ),
            ("verified".into(), Json::Bool(self.verified)),
        ]);
        if let Some(loc) = &self.initial_control_location {
            obj.insert("initial_control_location".into(), Json::str(loc));
        }
        if let Some(word) = &self.counterexample_word {
            obj.insert(
                "counterexample_word".into(),
                Json::Arr(word.iter().map(Json::str).collect()),
            );
        }
        if let Some(args_seq) = &self.counterexample_args {
            let arr = args_seq
                .iter()
                .map(|step_args| {
                    let mut m = JsonObject::new();
                    for (k, v) in step_args {
                        m.insert(k.clone(), Json::str(v));
                    }
                    Json::Obj(m)
                })
                .collect();
            obj.insert("counterexample_args".into(), Json::Arr(arr));
        }
        if let Some(law) = &self.violating_law {
            obj.insert("violating_law".into(), Json::str(law));
        }
        if let Some(loc) = &self.reached_control_location {
            obj.insert("reached_control_location".into(), Json::str(loc));
        }
        if let Some(reached) = &self.reached_state {
            let mut r_obj = JsonObject::new();
            for (k, (c, e)) in reached {
                r_obj.insert(k.clone(), Json::Arr(vec![Json::str(c), Json::str(e)]));
            }
            obj.insert("reached_state".into(), Json::Obj(r_obj));
        }
        if let Some(rc) = &self.residual_const {
            obj.insert("residual_const".into(), Json::str(rc));
        }
        if let Some(re) = &self.residual_eps {
            obj.insert("residual_eps".into(), Json::str(re));
        }
        Json::Obj(obj)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SafeSchemeOutcomeDetail {
    pub stabilizing_word_length: usize,
    pub ideal_generators: Vec<String>,
    pub groebner_basis: Vec<String>,
    pub non_reduced_preserved: bool,
    pub scheme_is_empty: bool,
    pub empty_witness: Option<EmptyWitness>,
    pub closure_identities: Vec<SafeSchemeClosureIdentity>,
    pub initial_state_results: Vec<SafeSchemeStateResult>,
    pub dual_state_results: Vec<SafeSchemeDualStateResult>,
    pub reevaluation: ReevalCheck,
    pub control_location_count: Option<usize>,
    pub control_transition_count: Option<usize>,
    pub control_location_ideals: BTreeMap<String, Vec<String>>,
}

impl SafeSchemeOutcomeDetail {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            (
                "stabilizing_word_length".into(),
                Json::Nat(self.stabilizing_word_length as u64),
            ),
            (
                "ideal_generators".into(),
                Json::Arr(self.ideal_generators.iter().map(Json::str).collect()),
            ),
            (
                "groebner_basis".into(),
                Json::Arr(self.groebner_basis.iter().map(Json::str).collect()),
            ),
            (
                "non_reduced_preserved".into(),
                Json::Bool(self.non_reduced_preserved),
            ),
            ("scheme_is_empty".into(), Json::Bool(self.scheme_is_empty)),
            (
                "closure_identities".into(),
                Json::Arr(
                    self.closure_identities
                        .iter()
                        .map(SafeSchemeClosureIdentity::to_json)
                        .collect(),
                ),
            ),
            (
                "initial_state_results".into(),
                Json::Arr(
                    self.initial_state_results
                        .iter()
                        .map(SafeSchemeStateResult::to_json)
                        .collect(),
                ),
            ),
            (
                "dual_state_results".into(),
                Json::Arr(
                    self.dual_state_results
                        .iter()
                        .map(SafeSchemeDualStateResult::to_json)
                        .collect(),
                ),
            ),
            ("reevaluation".into(), self.reevaluation.to_json()),
        ]);
        if let Some(w) = &self.empty_witness {
            obj.insert("empty_witness".into(), w.to_json());
        }
        if let Some(cnt) = self.control_location_count {
            obj.insert("control_location_count".into(), Json::Nat(cnt as u64));
        }
        if let Some(cnt) = self.control_transition_count {
            obj.insert("control_transition_count".into(), Json::Nat(cnt as u64));
        }
        if !self.control_location_ideals.is_empty() {
            let mut loc_obj = JsonObject::new();
            for (loc_id, gens) in &self.control_location_ideals {
                loc_obj.insert(
                    loc_id.clone(),
                    Json::Arr(gens.iter().map(Json::str).collect()),
                );
            }
            obj.insert("control_location_ideals".into(), Json::Obj(loc_obj));
        }
        Json::Obj(obj)
    }
}
