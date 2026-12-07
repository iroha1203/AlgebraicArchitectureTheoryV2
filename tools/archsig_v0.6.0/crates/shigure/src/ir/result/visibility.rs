//! AAT 第20章後半（§20.9–20.11）の計算結果 JSON スキーマ
//! （`VisibilityOutcomeDetail`）。

use crate::ir::result::ReevalCheck;
use archsig_common::canonical::{Json, JsonObject};
use std::collections::BTreeMap;

/// 局所可視性成立時の実像上の因子化情報（定理 20.19・例 20.20）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ImageFactorizationSummary {
    /// 体または整数上の周囲延長が存在するときの線形写像行列表現 `M`。
    pub ambient_linear: Option<Vec<Vec<String>>>,
    /// アフィン因子化の定数切片ベクトル `b_i`。
    pub offset: Vec<String>,
    /// 実像 `im(R_i A_i)` 上の因子化式（整数域で周囲格子へ延長不能な場合を含む）。
    pub formula_rows: Vec<String>,
    /// 有限表モードにおける公開読取り出力タプルから評価値タプルへの一意写像。
    pub table_map: Option<Vec<(Vec<String>, Vec<String>)>>,
    pub verified: bool,
}

impl ImageFactorizationSummary {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            (
                "offset".into(),
                Json::Arr(self.offset.iter().map(Json::str).collect()),
            ),
            (
                "formula_rows".into(),
                Json::Arr(self.formula_rows.iter().map(Json::str).collect()),
            ),
            ("verified".into(), Json::Bool(self.verified)),
        ]);
        if let Some(mat) = &self.ambient_linear {
            obj.insert(
                "ambient_linear".into(),
                Json::Arr(
                    mat.iter()
                        .map(|r| Json::Arr(r.iter().map(Json::str).collect()))
                        .collect(),
                ),
            );
        }
        if let Some(tmap) = &self.table_map {
            obj.insert(
                "table_map".into(),
                Json::Arr(
                    tmap.iter()
                        .map(|(k, v)| {
                            Json::obj([
                                ("readout", Json::Arr(k.iter().map(Json::str).collect())),
                                ("eval", Json::Arr(v.iter().map(Json::str).collect())),
                            ])
                        })
                        .collect(),
                ),
            );
        }
        Json::Obj(obj)
    }
}

/// 局所可視性不成立の具体反例ペア（同じ公開値で評価値が異なる 2 候補）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VisibilityCounterexample {
    pub patch_id: String,
    pub first_label: String,
    pub first_point: Vec<String>,
    pub second_label: String,
    pub second_point: Vec<String>,
    pub shared_readout_values: Vec<String>,
    pub first_eval: Vec<String>,
    pub second_eval: Vec<String>,
    pub verified: bool,
}

impl VisibilityCounterexample {
    pub fn to_json(&self) -> Json {
        Json::obj([
            ("patch_id", Json::str(&self.patch_id)),
            ("first_label", Json::str(&self.first_label)),
            (
                "first_point",
                Json::Arr(self.first_point.iter().map(Json::str).collect()),
            ),
            ("second_label", Json::str(&self.second_label)),
            (
                "second_point",
                Json::Arr(self.second_point.iter().map(Json::str).collect()),
            ),
            (
                "shared_readout_values",
                Json::Arr(self.shared_readout_values.iter().map(Json::str).collect()),
            ),
            (
                "first_eval",
                Json::Arr(self.first_eval.iter().map(Json::str).collect()),
            ),
            (
                "second_eval",
                Json::Arr(self.second_eval.iter().map(Json::str).collect()),
            ),
            ("verified", Json::Bool(self.verified)),
        ])
    }
}

/// パッチごとの局所可視性判定結果（設定 20.18・定理 20.19・例 20.20）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PatchVisibilityResult {
    pub patch_id: String,
    pub locally_visible: bool,
    pub ambient_z_extension_exists: Option<bool>,
    pub image_factorization: Option<ImageFactorizationSummary>,
    pub visibility_counterexample: Option<VisibilityCounterexample>,
    pub local_solution_empty: bool,
}

impl PatchVisibilityResult {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            ("patch_id".into(), Json::str(&self.patch_id)),
            ("locally_visible".into(), Json::Bool(self.locally_visible)),
            (
                "local_solution_empty".into(),
                Json::Bool(self.local_solution_empty),
            ),
        ]);
        if let Some(ext) = self.ambient_z_extension_exists {
            obj.insert("ambient_z_extension_exists".into(), Json::Bool(ext));
        }
        if let Some(fac) = &self.image_factorization {
            obj.insert("image_factorization".into(), fac.to_json());
        }
        if let Some(cx) = &self.visibility_counterexample {
            obj.insert("visibility_counterexample".into(), cx.to_json());
        }
        Json::Obj(obj)
    }
}

/// 公開共有照合を通過するが重なり座標で実値が不一致な偽一致反例（定理 20.22・例 20.23）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FalseMatchCounterexample {
    pub local_selections: BTreeMap<String, Vec<String>>,
    pub row_ids: Option<BTreeMap<String, String>>,
    pub mismatched_coord: String,
    pub left_patch: String,
    pub left_value: String,
    pub right_patch: String,
    pub right_value: String,
    pub verified: bool,
}

impl FalseMatchCounterexample {
    pub fn to_json(&self) -> Json {
        let selections: JsonObject = self
            .local_selections
            .iter()
            .map(|(k, v)| (k.clone(), Json::Arr(v.iter().map(Json::str).collect())))
            .collect();
        let mut obj = JsonObject::from([
            ("local_selections".into(), Json::Obj(selections)),
            ("mismatched_coord".into(), Json::str(&self.mismatched_coord)),
            ("left_patch".into(), Json::str(&self.left_patch)),
            ("left_value".into(), Json::str(&self.left_value)),
            ("right_patch".into(), Json::str(&self.right_patch)),
            ("right_value".into(), Json::str(&self.right_value)),
            ("verified".into(), Json::Bool(self.verified)),
        ]);
        if let Some(rids) = &self.row_ids {
            let rmap: JsonObject = rids
                .iter()
                .map(|(k, v)| (k.clone(), Json::str(v)))
                .collect();
            obj.insert("row_ids".into(), Json::Obj(rmap));
        }
        Json::Obj(obj)
    }
}

/// 全追加候補でも解消不能な不成立反例（例 20.27）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UnresolvedVisibilityCounterexample {
    Visibility(VisibilityCounterexample),
    FalseMatch(FalseMatchCounterexample),
}

impl UnresolvedVisibilityCounterexample {
    pub fn to_json(&self) -> Json {
        match self {
            UnresolvedVisibilityCounterexample::Visibility(cx) => {
                Json::obj([("kind", Json::str("visibility")), ("detail", cx.to_json())])
            }
            UnresolvedVisibilityCounterexample::FalseMatch(cx) => {
                Json::obj([("kind", Json::str("false_match")), ("detail", cx.to_json())])
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WeightedCompletionEntry {
    pub candidates: Vec<String>,
    pub total_cost: String,
}

impl WeightedCompletionEntry {
    pub fn to_json(&self) -> Json {
        Json::obj([
            (
                "candidates",
                Json::Arr(self.candidates.iter().map(Json::str).collect()),
            ),
            ("total_cost", Json::str(&self.total_cost)),
        ])
    }
}

/// 第20章後半 `shigure_visibility` の統合出力詳細。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VisibilityOutcomeDetail {
    pub mode: String,
    pub initial_locally_visible: bool,
    pub initial_shared_faithful: bool,
    pub patches: Vec<PatchVisibilityResult>,
    pub empty_local_solution_patches: Vec<String>,
    pub false_match_counterexample: Option<FalseMatchCounterexample>,
    pub completion_exists: bool,
    pub minimal_completions: Vec<Vec<String>>,
    pub min_cost_completions: Vec<WeightedCompletionEntry>,
    pub unresolved_counterexample: Option<UnresolvedVisibilityCounterexample>,
    pub reevaluation: ReevalCheck,
}

impl VisibilityOutcomeDetail {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            ("mode".into(), Json::str(&self.mode)),
            (
                "initial_locally_visible".into(),
                Json::Bool(self.initial_locally_visible),
            ),
            (
                "initial_shared_faithful".into(),
                Json::Bool(self.initial_shared_faithful),
            ),
            (
                "patches".into(),
                Json::Arr(
                    self.patches
                        .iter()
                        .map(PatchVisibilityResult::to_json)
                        .collect(),
                ),
            ),
            (
                "empty_local_solution_patches".into(),
                Json::Arr(
                    self.empty_local_solution_patches
                        .iter()
                        .map(Json::str)
                        .collect(),
                ),
            ),
            (
                "completion_exists".into(),
                Json::Bool(self.completion_exists),
            ),
            (
                "minimal_completions".into(),
                Json::Arr(
                    self.minimal_completions
                        .iter()
                        .map(|s| Json::Arr(s.iter().map(Json::str).collect()))
                        .collect(),
                ),
            ),
            (
                "min_cost_completions".into(),
                Json::Arr(
                    self.min_cost_completions
                        .iter()
                        .map(WeightedCompletionEntry::to_json)
                        .collect(),
                ),
            ),
            ("reevaluation".into(), self.reevaluation.to_json()),
        ]);
        if let Some(cx) = &self.false_match_counterexample {
            obj.insert("false_match_counterexample".into(), cx.to_json());
        }
        if let Some(ucx) = &self.unresolved_counterexample {
            obj.insert("unresolved_counterexample".into(), ucx.to_json());
        }
        Json::Obj(obj)
    }
}
