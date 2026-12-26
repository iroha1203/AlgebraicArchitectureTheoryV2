//! AAT 第12章 §12.8–12.10 `multi_lift` 計算の出力詳細 JSON 構造。

use crate::ir::result::ReevalCheck;
use archsig_common::canonical::{Json, JsonObject};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SingleParamOrder2Entry {
    pub dir_id: String,
    pub order2_liftable: bool,
    pub quadratic_residual: Vec<String>,
    pub correction_w: Option<Vec<String>>,
    pub verified: bool,
}

impl SingleParamOrder2Entry {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            ("dir_id".into(), Json::str(&self.dir_id)),
            ("order2_liftable".into(), Json::Bool(self.order2_liftable)),
            (
                "quadratic_residual".into(),
                Json::Arr(self.quadratic_residual.iter().map(Json::str).collect()),
            ),
            ("verified".into(), Json::Bool(self.verified)),
        ]);
        if let Some(w) = &self.correction_w {
            obj.insert(
                "correction_w".into(),
                Json::Arr(w.iter().map(Json::str).collect()),
            );
        }
        Json::Obj(obj)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PairLiftEntry {
    pub first: String,
    pub second: String,
    pub mixed_obstruction_zero: bool,
    pub b_vector: Vec<String>,
    pub pair_correction: Option<Vec<String>>,
    pub cokernel_certificate: Option<Vec<String>>,
    pub verified: bool,
}

impl PairLiftEntry {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            ("first".into(), Json::str(&self.first)),
            ("second".into(), Json::str(&self.second)),
            (
                "mixed_obstruction_zero".into(),
                Json::Bool(self.mixed_obstruction_zero),
            ),
            (
                "b_vector".into(),
                Json::Arr(self.b_vector.iter().map(Json::str).collect()),
            ),
            ("verified".into(), Json::Bool(self.verified)),
        ]);
        if let Some(w) = &self.pair_correction {
            obj.insert(
                "pair_correction".into(),
                Json::Arr(w.iter().map(Json::str).collect()),
            );
        }
        if let Some(cert) = &self.cokernel_certificate {
            obj.insert(
                "cokernel_certificate".into(),
                Json::Arr(cert.iter().map(Json::str).collect()),
            );
        }
        Json::Obj(obj)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TripleLiftEntry {
    pub first: String,
    pub second: String,
    pub third: String,
    pub all_pairs_liftable: bool,
    pub triple_lift_exists: bool,
    pub r_w_vector: Vec<String>,
    pub indeterminacy_dim: usize,
    pub quotient_obstruction_dim: usize,
    pub direct_fixed_pair_liftable: bool,
    pub adjusted_w_12: Option<Vec<String>>,
    pub adjusted_w_13: Option<Vec<String>>,
    pub adjusted_w_23: Option<Vec<String>>,
    pub cubic_correction_z: Option<Vec<String>>,
    pub quotient_certificate: Option<Vec<String>>,
    pub r3_verified: bool,
}

impl TripleLiftEntry {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            ("first".into(), Json::str(&self.first)),
            ("second".into(), Json::str(&self.second)),
            ("third".into(), Json::str(&self.third)),
            (
                "all_pairs_liftable".into(),
                Json::Bool(self.all_pairs_liftable),
            ),
            (
                "triple_lift_exists".into(),
                Json::Bool(self.triple_lift_exists),
            ),
            (
                "r_w_vector".into(),
                Json::Arr(self.r_w_vector.iter().map(Json::str).collect()),
            ),
            (
                "indeterminacy_dim".into(),
                Json::Nat(self.indeterminacy_dim as u64),
            ),
            (
                "quotient_obstruction_dim".into(),
                Json::Nat(self.quotient_obstruction_dim as u64),
            ),
            (
                "direct_fixed_pair_liftable".into(),
                Json::Bool(self.direct_fixed_pair_liftable),
            ),
            ("r3_verified".into(), Json::Bool(self.r3_verified)),
        ]);
        if let Some(w) = &self.adjusted_w_12 {
            obj.insert(
                "adjusted_w_12".into(),
                Json::Arr(w.iter().map(Json::str).collect()),
            );
        }
        if let Some(w) = &self.adjusted_w_13 {
            obj.insert(
                "adjusted_w_13".into(),
                Json::Arr(w.iter().map(Json::str).collect()),
            );
        }
        if let Some(w) = &self.adjusted_w_23 {
            obj.insert(
                "adjusted_w_23".into(),
                Json::Arr(w.iter().map(Json::str).collect()),
            );
        }
        if let Some(z) = &self.cubic_correction_z {
            obj.insert(
                "cubic_correction_z".into(),
                Json::Arr(z.iter().map(Json::str).collect()),
            );
        }
        if let Some(c) = &self.quotient_certificate {
            obj.insert(
                "quotient_certificate".into(),
                Json::Arr(c.iter().map(Json::str).collect()),
            );
        }
        Json::Obj(obj)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TripleLiftDetail {
    pub base_point_valid: bool,
    pub base_point_residuals: Vec<String>,
    pub tangent_dim: usize,
    pub cotangent_dual_dim: usize,
    pub obstruction_space_dim: usize,
    pub all_directions_tangent: bool,
    pub non_tangent_directions: Vec<String>,
    pub single_param_order2: Vec<SingleParamOrder2Entry>,
    pub pair_results: Vec<PairLiftEntry>,
    pub triple_results: Vec<TripleLiftEntry>,
    pub reevaluation: ReevalCheck,
}

impl TripleLiftDetail {
    pub fn to_json(&self) -> Json {
        Json::obj([
            ("base_point_valid", Json::Bool(self.base_point_valid)),
            (
                "base_point_residuals",
                Json::Arr(self.base_point_residuals.iter().map(Json::str).collect()),
            ),
            ("tangent_dim", Json::Nat(self.tangent_dim as u64)),
            (
                "cotangent_dual_dim",
                Json::Nat(self.cotangent_dual_dim as u64),
            ),
            (
                "obstruction_space_dim",
                Json::Nat(self.obstruction_space_dim as u64),
            ),
            (
                "all_directions_tangent",
                Json::Bool(self.all_directions_tangent),
            ),
            (
                "non_tangent_directions",
                Json::Arr(self.non_tangent_directions.iter().map(Json::str).collect()),
            ),
            (
                "single_param_order2",
                Json::Arr(
                    self.single_param_order2
                        .iter()
                        .map(|e| e.to_json())
                        .collect(),
                ),
            ),
            (
                "pair_results",
                Json::Arr(self.pair_results.iter().map(|e| e.to_json()).collect()),
            ),
            (
                "triple_results",
                Json::Arr(self.triple_results.iter().map(|e| e.to_json()).collect()),
            ),
            ("reevaluation", self.reevaluation.to_json()),
        ])
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OverlapCocycleEntry {
    pub i: String,
    pub j: String,
    pub k: String,
    pub value: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OverlapCorrectionEntry {
    pub pair_assignments: Vec<(String, String, String)>,
    pub verified: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NonAbelianOverlapDetail {
    pub group_order: usize,
    pub group_is_abelian: bool,
    pub effective_descent_assumed: bool,
    pub compatibility_verified: bool,
    pub compatibility_violations: Vec<String>,
    pub cocycle_values: Vec<OverlapCocycleEntry>,
    pub gluing_correction_exists: bool,
    pub solution_count: usize,
    pub sample_corrections: Vec<OverlapCorrectionEntry>,
    pub groupoid_equivalence_classes: Option<usize>,
    pub abelian_cech_coincides: Option<bool>,
    pub reevaluation: ReevalCheck,
}

impl NonAbelianOverlapDetail {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            ("group_order".to_owned(), Json::Nat(self.group_order as u64)),
            ("group_is_abelian".into(), Json::Bool(self.group_is_abelian)),
            (
                "effective_descent_assumed".into(),
                Json::Bool(self.effective_descent_assumed),
            ),
            (
                "compatibility_verified".into(),
                Json::Bool(self.compatibility_verified),
            ),
            (
                "compatibility_violations".into(),
                Json::Arr(
                    self.compatibility_violations
                        .iter()
                        .map(Json::str)
                        .collect(),
                ),
            ),
            (
                "cocycle_values".into(),
                Json::Arr(
                    self.cocycle_values
                        .iter()
                        .map(|c| {
                            Json::obj([
                                ("i", Json::str(&c.i)),
                                ("j", Json::str(&c.j)),
                                ("k", Json::str(&c.k)),
                                ("value", Json::str(&c.value)),
                            ])
                        })
                        .collect(),
                ),
            ),
            (
                "gluing_correction_exists".into(),
                Json::Bool(self.gluing_correction_exists),
            ),
            (
                "solution_count".into(),
                Json::Nat(self.solution_count as u64),
            ),
            (
                "sample_corrections".into(),
                Json::Arr(
                    self.sample_corrections
                        .iter()
                        .map(|s| {
                            Json::obj([
                                (
                                    "pair_assignments",
                                    Json::Arr(
                                        s.pair_assignments
                                            .iter()
                                            .map(|(i, j, el)| {
                                                Json::obj([
                                                    ("i", Json::str(i)),
                                                    ("j", Json::str(j)),
                                                    ("elem", Json::str(el)),
                                                ])
                                            })
                                            .collect(),
                                    ),
                                ),
                                ("verified", Json::Bool(s.verified)),
                            ])
                        })
                        .collect(),
                ),
            ),
            ("reevaluation".to_owned(), self.reevaluation.to_json()),
        ]);
        if let Some(classes) = self.groupoid_equivalence_classes {
            obj.insert(
                "groupoid_equivalence_classes".into(),
                Json::Nat(classes as u64),
            );
        }
        if let Some(coincides) = self.abelian_cech_coincides {
            obj.insert("abelian_cech_coincides".into(), Json::Bool(coincides));
        }
        Json::Obj(obj)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReqLiftResultEntry {
    pub req_id: String,
    pub jt_tau_vector: Vec<String>,
    pub liftable: bool,
    pub solution_u: Option<Vec<String>>,
    pub cokernel_certificate: Option<Vec<String>>,
    pub verified: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FittingMinorEntry {
    pub eq_indices: Vec<usize>,
    pub pivot_vars: Vec<String>,
    pub free_vars: Vec<String>,
    pub determinant: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TheoryComparisonEntry {
    pub name: String,
    pub old_tangent_dim: usize,
    pub new_tangent_dim: usize,
    pub tangent_map_surjective: bool,
    pub lost_tangent_directions: Vec<Vec<String>>,
    pub old_obstruction_dim: usize,
    pub new_obstruction_dim: usize,
    pub first_order_invariants_match: bool,
    pub ideals_globally_equal: bool,
    pub presentation_equivalent: Option<bool>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FutureReqCandidateEntry {
    pub id: String,
    pub base_point_valid: bool,
    pub base_point_residuals: Vec<String>,
    pub rank_jz: usize,
    pub torsor_dim: usize,
    pub coker_jz_dim: usize,
    pub ker_jz_basis: Vec<Vec<String>>,
    /// $\ker(J_z^T)$ の基底（次元 `coker_jz_dim`、命題 4.9 の余核障害基底）。
    pub coker_basis: Vec<Vec<String>>,
    /// $\operatorname{im}(J_z)$ の基底（次元 `rank_jz`、命題 4.9 の可動方向の像）。
    pub movable_image_basis: Vec<Vec<String>>,
    /// $\{\tau \in K^{n_{\mathrm{req}}} : J_t \tau \in \operatorname{im}(J_z)\}$ の基底。
    pub liftable_req_dir_basis: Vec<Vec<String>>,
    /// 基底点における $J_t$ 行列（`r x n_req`、再判定用）。
    pub j_t: Vec<Vec<String>>,
    /// 基底点における $J_z$ 行列（`r x n_int`、部分範囲再判定・持ち上げ解復元用）。
    pub j_z: Vec<Vec<String>>,
    pub requirement_lifts: Vec<ReqLiftResultEntry>,
    pub relative_dim_s: usize,
    pub total_minors_checked: usize,
    pub smooth_chart_exists: bool,
    pub nonzero_minors: Vec<FittingMinorEntry>,
    pub theory_comparisons: Vec<TheoryComparisonEntry>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FutureReqDetail {
    pub req_vars: Vec<String>,
    pub internal_vars: Vec<String>,
    pub is_linear: bool,
    pub base_ring_contrast: Option<String>,
    pub smooth_chart_applicability_note: String,
    pub candidates: Vec<FutureReqCandidateEntry>,
    pub reevaluation: ReevalCheck,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MultiLiftOutcomeDetail {
    pub triple_lift: Option<TripleLiftDetail>,
    pub nonabelian_overlap: Option<NonAbelianOverlapDetail>,
    pub future_req: Option<FutureReqDetail>,
}

impl FutureReqDetail {
    pub fn to_json(&self) -> Json {
        let cands = self
            .candidates
            .iter()
            .map(|c| {
                let req_lifts = c
                    .requirement_lifts
                    .iter()
                    .map(|rl| {
                        let mut ro = JsonObject::from([
                            ("req_id".into(), Json::str(&rl.req_id)),
                            (
                                "jt_tau_vector".into(),
                                Json::Arr(rl.jt_tau_vector.iter().map(Json::str).collect()),
                            ),
                            ("liftable".into(), Json::Bool(rl.liftable)),
                            ("verified".into(), Json::Bool(rl.verified)),
                        ]);
                        if let Some(u) = &rl.solution_u {
                            ro.insert(
                                "solution_u".into(),
                                Json::Arr(u.iter().map(Json::str).collect()),
                            );
                        }
                        if let Some(cert) = &rl.cokernel_certificate {
                            ro.insert(
                                "cokernel_certificate".into(),
                                Json::Arr(cert.iter().map(Json::str).collect()),
                            );
                        }
                        Json::Obj(ro)
                    })
                    .collect();
                let minors = c
                    .nonzero_minors
                    .iter()
                    .map(|m| {
                        Json::obj([
                            (
                                "eq_indices",
                                Json::Arr(
                                    m.eq_indices
                                        .iter()
                                        .map(|&idx| Json::Nat(idx as u64))
                                        .collect(),
                                ),
                            ),
                            (
                                "pivot_vars",
                                Json::Arr(m.pivot_vars.iter().map(Json::str).collect()),
                            ),
                            (
                                "free_vars",
                                Json::Arr(m.free_vars.iter().map(Json::str).collect()),
                            ),
                            ("determinant", Json::str(&m.determinant)),
                        ])
                    })
                    .collect();
                let comps = c
                    .theory_comparisons
                    .iter()
                    .map(|tc| {
                        let mut obj = JsonObject::from([
                            ("name".into(), Json::str(&tc.name)),
                            (
                                "old_tangent_dim".into(),
                                Json::Nat(tc.old_tangent_dim as u64),
                            ),
                            (
                                "new_tangent_dim".into(),
                                Json::Nat(tc.new_tangent_dim as u64),
                            ),
                            (
                                "tangent_map_surjective".into(),
                                Json::Bool(tc.tangent_map_surjective),
                            ),
                            (
                                "lost_tangent_directions".into(),
                                Json::Arr(
                                    tc.lost_tangent_directions
                                        .iter()
                                        .map(|v| Json::Arr(v.iter().map(Json::str).collect()))
                                        .collect(),
                                ),
                            ),
                            (
                                "old_obstruction_dim".into(),
                                Json::Nat(tc.old_obstruction_dim as u64),
                            ),
                            (
                                "new_obstruction_dim".into(),
                                Json::Nat(tc.new_obstruction_dim as u64),
                            ),
                            (
                                "first_order_invariants_match".into(),
                                Json::Bool(tc.first_order_invariants_match),
                            ),
                            (
                                "ideals_globally_equal".into(),
                                Json::Bool(tc.ideals_globally_equal),
                            ),
                        ]);
                        if let Some(eq) = tc.presentation_equivalent {
                            obj.insert("presentation_equivalent".into(), Json::Bool(eq));
                        }
                        Json::Obj(obj)
                    })
                    .collect();
                let mat_json = |m: &[Vec<String>]| -> Json {
                    Json::Arr(
                        m.iter()
                            .map(|v| Json::Arr(v.iter().map(Json::str).collect()))
                            .collect(),
                    )
                };
                Json::obj([
                    ("id", Json::str(&c.id)),
                    ("base_point_valid", Json::Bool(c.base_point_valid)),
                    (
                        "base_point_residuals",
                        Json::Arr(c.base_point_residuals.iter().map(Json::str).collect()),
                    ),
                    ("rank_jz", Json::Nat(c.rank_jz as u64)),
                    ("torsor_dim", Json::Nat(c.torsor_dim as u64)),
                    ("coker_jz_dim", Json::Nat(c.coker_jz_dim as u64)),
                    ("ker_jz_basis", mat_json(&c.ker_jz_basis)),
                    ("coker_basis", mat_json(&c.coker_basis)),
                    ("movable_image_basis", mat_json(&c.movable_image_basis)),
                    (
                        "liftable_req_dir_basis",
                        mat_json(&c.liftable_req_dir_basis),
                    ),
                    ("j_t", mat_json(&c.j_t)),
                    ("j_z", mat_json(&c.j_z)),
                    ("requirement_lifts", Json::Arr(req_lifts)),
                    ("relative_dim_s", Json::Nat(c.relative_dim_s as u64)),
                    (
                        "total_minors_checked",
                        Json::Nat(c.total_minors_checked as u64),
                    ),
                    ("smooth_chart_exists", Json::Bool(c.smooth_chart_exists)),
                    ("nonzero_minors", Json::Arr(minors)),
                    ("theory_comparisons", Json::Arr(comps)),
                ])
            })
            .collect();
        let mut obj = JsonObject::from([
            (
                "req_vars".into(),
                Json::Arr(self.req_vars.iter().map(Json::str).collect()),
            ),
            (
                "internal_vars".into(),
                Json::Arr(self.internal_vars.iter().map(Json::str).collect()),
            ),
            ("is_linear".into(), Json::Bool(self.is_linear)),
            (
                "smooth_chart_applicability_note".into(),
                Json::str(&self.smooth_chart_applicability_note),
            ),
            ("candidates".into(), Json::Arr(cands)),
            ("reevaluation".into(), self.reevaluation.to_json()),
        ]);
        if let Some(contrast) = &self.base_ring_contrast {
            obj.insert("base_ring_contrast".into(), Json::str(contrast));
        }
        Json::Obj(obj)
    }
}

impl MultiLiftOutcomeDetail {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::new();
        if let Some(tl) = &self.triple_lift {
            obj.insert("triple_lift".into(), tl.to_json());
        }
        if let Some(ov) = &self.nonabelian_overlap {
            obj.insert("nonabelian_overlap".into(), ov.to_json());
        }
        if let Some(fr) = &self.future_req {
            obj.insert("future_req".into(), fr.to_json());
        }
        Json::Obj(obj)
    }
}
