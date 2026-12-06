//! AAT 第11章 §11.12 `open_repair` 計算の出力詳細 JSON 構造。

use crate::ir::result::ReevalCheck;
use archsig_common::canonical::{Json, JsonObject};
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClosedImpossibilityDetail {
    pub impossibility_confirmed: bool,
    pub permission_inclusion_satisfied: bool,
    pub non_fixed_face_count: usize,
    pub allowed_edge_count: usize,
    pub dual_functional: Option<BTreeMap<String, Vec<String>>>,
    pub dual_pairing: Option<String>,
    pub local_repair: Option<BTreeMap<String, Vec<String>>>,
    pub ambient_pullback_verified: Option<bool>,
    pub reevaluation: ReevalCheck,
}

impl ClosedImpossibilityDetail {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            (
                "impossibility_confirmed".into(),
                Json::Bool(self.impossibility_confirmed),
            ),
            (
                "permission_inclusion_satisfied".into(),
                Json::Bool(self.permission_inclusion_satisfied),
            ),
            (
                "non_fixed_face_count".into(),
                Json::Nat(self.non_fixed_face_count as u64),
            ),
            (
                "allowed_edge_count".into(),
                Json::Nat(self.allowed_edge_count as u64),
            ),
            ("reevaluation".into(), self.reevaluation.to_json()),
        ]);
        if let Some(df) = &self.dual_functional {
            let map = df
                .iter()
                .map(|(k, v)| (k.clone(), Json::Arr(v.iter().map(Json::str).collect())))
                .collect();
            obj.insert("dual_functional".into(), Json::Obj(map));
        }
        if let Some(dp) = &self.dual_pairing {
            obj.insert("dual_pairing".into(), Json::str(dp));
        }
        if let Some(rep) = &self.local_repair {
            let map = rep
                .iter()
                .map(|(k, v)| (k.clone(), Json::Arr(v.iter().map(Json::str).collect())))
                .collect();
            obj.insert("local_repair".into(), Json::Obj(map));
        }
        if let Some(amb) = self.ambient_pullback_verified {
            obj.insert("ambient_pullback_verified".into(), Json::Bool(amb));
        }
        Json::Obj(obj)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PinningCounterexample {
    pub side_realizable: String,
    pub point: BTreeMap<String, String>,
}

impl PinningCounterexample {
    pub fn to_json(&self) -> Json {
        let pt = self
            .point
            .iter()
            .map(|(k, v)| (k.clone(), Json::str(v)))
            .collect();
        Json::obj([
            ("side_realizable", Json::str(&self.side_realizable)),
            ("point", Json::Obj(pt)),
        ])
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScopeSharedRelationEntry {
    pub scope: String,
    pub shared_relation_equal: bool,
    pub before_empty: bool,
    pub after_empty: bool,
    pub before_shared_dim: Option<usize>,
    pub after_shared_dim: Option<usize>,
    pub pinning_counterexample: Option<PinningCounterexample>,
}

impl ScopeSharedRelationEntry {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            ("scope".into(), Json::str(&self.scope)),
            (
                "shared_relation_equal".into(),
                Json::Bool(self.shared_relation_equal),
            ),
            ("before_empty".into(), Json::Bool(self.before_empty)),
            ("after_empty".into(), Json::Bool(self.after_empty)),
        ]);
        if let Some(d) = self.before_shared_dim {
            obj.insert("before_shared_dim".into(), Json::Nat(d as u64));
        }
        if let Some(d) = self.after_shared_dim {
            obj.insert("after_shared_dim".into(), Json::Nat(d as u64));
        }
        if let Some(ce) = &self.pinning_counterexample {
            obj.insert("pinning_counterexample".into(), ce.to_json());
        }
        Json::Obj(obj)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundaryCounterexample {
    pub leaked_external_vars: Vec<String>,
    pub violating_laws: Vec<String>,
    pub detail: String,
}

impl BoundaryCounterexample {
    pub fn to_json(&self) -> Json {
        Json::obj([
            (
                "leaked_external_vars",
                Json::Arr(self.leaked_external_vars.iter().map(Json::str).collect()),
            ),
            (
                "violating_laws",
                Json::Arr(self.violating_laws.iter().map(Json::str).collect()),
            ),
            ("detail", Json::str(&self.detail)),
        ])
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InternalReplaceDetail {
    pub closed_cover_valid: bool,
    pub boundary_counterexample: Option<BoundaryCounterexample>,
    pub all_shared_relations_equal: bool,
    pub scope_results: Vec<ScopeSharedRelationEntry>,
    pub subdivision_verified: Option<bool>,
    pub strict_iso_verified: Option<bool>,
    pub groupoid_equivalent: Option<bool>,
    pub witness_detail: Option<String>,
    pub reevaluation: ReevalCheck,
}

impl InternalReplaceDetail {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            (
                "closed_cover_valid".into(),
                Json::Bool(self.closed_cover_valid),
            ),
            (
                "all_shared_relations_equal".into(),
                Json::Bool(self.all_shared_relations_equal),
            ),
            (
                "scope_results".into(),
                Json::Arr(
                    self.scope_results
                        .iter()
                        .map(ScopeSharedRelationEntry::to_json)
                        .collect(),
                ),
            ),
            ("reevaluation".into(), self.reevaluation.to_json()),
        ]);
        if let Some(bc) = &self.boundary_counterexample {
            obj.insert("boundary_counterexample".into(), bc.to_json());
        }
        if let Some(sv) = self.subdivision_verified {
            obj.insert("subdivision_verified".into(), Json::Bool(sv));
        }
        if let Some(siv) = self.strict_iso_verified {
            obj.insert("strict_iso_verified".into(), Json::Bool(siv));
        }
        if let Some(ge) = self.groupoid_equivalent {
            obj.insert("groupoid_equivalent".into(), Json::Bool(ge));
        }
        if let Some(wd) = &self.witness_detail {
            obj.insert("witness_detail".into(), Json::str(wd));
        }
        Json::Obj(obj)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpenRepairOutcomeDetail {
    pub closed_impossibility: Option<ClosedImpossibilityDetail>,
    pub internal_replace: Option<InternalReplaceDetail>,
}

impl OpenRepairOutcomeDetail {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::new();
        if let Some(ci) = &self.closed_impossibility {
            obj.insert("closed_impossibility".into(), ci.to_json());
        }
        if let Some(ir) = &self.internal_replace {
            obj.insert("internal_replace".into(), ir.to_json());
        }
        Json::Obj(obj)
    }
}
