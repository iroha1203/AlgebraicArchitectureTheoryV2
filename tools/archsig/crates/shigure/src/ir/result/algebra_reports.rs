//! `algebra` 層レポート型の JSON 直列化（責務分離のため `algebra/` から `ir/result/` へ集約）。

use crate::algebra::derived_tor1::DerivedTor1Report;
use crate::algebra::holonomy_h2::{GroupSectionStatus, HolonomyH2Report};
use crate::algebra::modular_domain_tor::ModularDomainReport;
use crate::algebra::quotient_norm::{NormalizationSectionReport, TotalizedQuotientReport};
use crate::algebra::spectral_monodromy::{MonodromySelectionReport, SpectralComparisonReport};
use crate::algebra::tower_lim1::{TowerLim1Report, TowerLim1Status};
use archsig_common::canonical::{Json, JsonObject};

impl DerivedTor1Report {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::new();
        obj.insert(
            "vars".into(),
            Json::Arr(self.vars.iter().map(Json::str).collect()),
        );
        obj.insert("tor1_nonzero".into(), Json::Bool(self.tor1_nonzero));
        obj.insert(
            "common_solution_exists".into(),
            Json::Bool(self.common_solution_exists),
        );
        obj.insert(
            "intersection_gb_len".into(),
            Json::Nat(self.intersection_gb_len as u64),
        );
        obj.insert(
            "product_gb_len".into(),
            Json::Nat(self.product_gb_len as u64),
        );
        obj.insert(
            "tor1_witness_polys".into(),
            Json::Arr(self.tor1_witness_polys.iter().map(Json::str).collect()),
        );
        obj.insert("verified".into(), Json::Bool(self.verified));
        obj.insert(
            "math_clauses".into(),
            Json::Arr(
                self.math_clauses
                    .iter()
                    .map(|c| Json::str(c.stable_id()))
                    .collect(),
            ),
        );
        Json::Obj(obj)
    }
}

impl TotalizedQuotientReport {
    pub fn to_json(&self, states: &[String]) -> Json {
        let fmt_cls = |cls: &[Vec<usize>]| -> Json {
            Json::Arr(
                cls.iter()
                    .map(|g| Json::Arr(g.iter().map(|&i| Json::str(&states[i])).collect()))
                    .collect(),
            )
        };
        let mut obj = JsonObject::from([
            ("state_count".into(), Json::Nat(self.state_count as u64)),
            ("has_partial_ops".into(), Json::Bool(self.has_partial_ops)),
            (
                "req_congruence_classes".into(),
                fmt_cls(&self.req_congruence_classes),
            ),
            ("obs_equiv_classes".into(), fmt_cls(&self.obs_equiv_classes)),
            (
                "interval_nonempty".into(),
                Json::Bool(self.interval_nonempty),
            ),
            (
                "domain_preserved_and_reflected".into(),
                Json::Bool(self.domain_preserved_and_reflected),
            ),
            (
                "quotient_verified".into(),
                Json::Bool(self.quotient_verified),
            ),
            (
                "clauses".into(),
                Json::Arr(
                    self.math_clauses
                        .iter()
                        .map(|c| Json::str(c.stable_id()))
                        .collect(),
                ),
            ),
        ]);
        if let Some(cx) = &self.conflict {
            obj.insert(
                "conflict".into(),
                Json::obj([
                    ("lhs_state", Json::str(&cx.lhs_state)),
                    ("rhs_state", Json::str(&cx.rhs_state)),
                    ("reason", Json::str(cx.reason.as_str())),
                    ("word", Json::Arr(cx.word.iter().map(Json::str).collect())),
                    ("lhs_defined", Json::Bool(cx.lhs_defined)),
                    ("rhs_defined", Json::Bool(cx.rhs_defined)),
                    ("lhs_obs", cx.lhs_obs.as_ref().map_or(Json::Null, Json::str)),
                    ("rhs_obs", cx.rhs_obs.as_ref().map_or(Json::Null, Json::str)),
                ]),
            );
        }
        Json::Obj(obj)
    }
}

impl NormalizationSectionReport {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            (
                "quotient_classes".into(),
                Json::Arr(
                    self.quotient_classes
                        .iter()
                        .map(|g| Json::Arr(g.iter().map(Json::str).collect()))
                        .collect(),
                ),
            ),
            ("section_exists".into(), Json::Bool(self.section_exists)),
            (
                "representatives".into(),
                Json::Arr(self.representatives.iter().map(Json::str).collect()),
            ),
            (
                "idempotent_map".into(),
                Json::Arr(
                    self.idempotent_map
                        .iter()
                        .map(|&i| Json::Nat(i as u64))
                        .collect(),
                ),
            ),
            (
                "endpoint_obs_kernel_size".into(),
                Json::Nat(self.endpoint_obs_kernel_size as u64),
            ),
            ("verified".into(), Json::Bool(self.verified)),
            (
                "clauses".into(),
                Json::Arr(
                    self.math_clauses
                        .iter()
                        .map(|c| Json::str(c.stable_id()))
                        .collect(),
                ),
            ),
        ]);
        if let Some(ob) = &self.section_obstruction {
            obj.insert(
                "section_obstruction".into(),
                Json::obj([
                    ("class_index", Json::Nat(ob.class_index as u64)),
                    (
                        "candidate_states",
                        Json::Arr(ob.candidate_states.iter().map(Json::str).collect()),
                    ),
                    ("op_name", Json::str(&ob.op_name)),
                    ("detail", Json::str(&ob.detail)),
                ]),
            );
        }
        if let Some(il) = &self.info_loss_witness {
            obj.insert(
                "info_loss_witness".into(),
                Json::obj([
                    ("fiber_class_index", Json::Nat(il.fiber_class_index as u64)),
                    ("fixed_rep", Json::str(&il.fixed_rep)),
                    (
                        "swapped_pair",
                        Json::Arr(vec![
                            Json::str(&il.swapped_pair.0),
                            Json::str(&il.swapped_pair.1),
                        ]),
                    ),
                    ("detail", Json::str(&il.detail)),
                ]),
            );
        }
        if let Some(nh) = self.naturality_holds {
            obj.insert("naturality_holds".into(), Json::Bool(nh));
        }
        if let Some(nw) = &self.naturality_witness {
            obj.insert(
                "naturality_witness".into(),
                Json::obj([
                    ("witness_state", Json::str(&nw.witness_state)),
                    ("h_of_n", Json::str(&nw.h_of_n)),
                    ("n_of_h", Json::str(&nw.n_of_h)),
                ]),
            );
        }
        Json::Obj(obj)
    }
}

impl ModularDomainReport {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::new();
        obj.insert("target_domain".into(), self.target_domain.wire());
        obj.insert("flat_change".into(), Json::Bool(self.flat_change));
        obj.insert(
            "intersection_growth_dim".into(),
            Json::Nat(self.intersection_growth_dim as u64),
        );
        obj.insert(
            "tor1_coker_dim".into(),
            Json::Nat(self.tor1_coker_dim as u64),
        );
        obj.insert(
            "leaked_witness_vectors".into(),
            Json::Arr(
                self.leaked_witness_vectors
                    .iter()
                    .map(|v| Json::Arr(v.iter().map(|x| Json::str(x.to_string())).collect()))
                    .collect(),
            ),
        );
        obj.insert(
            "value_map_checked".into(),
            Json::Bool(self.value_map_checked),
        );
        obj.insert(
            "value_map_descends".into(),
            Json::Bool(self.value_map_descends),
        );
        if let Some(vf) = &self.value_descent_failure {
            obj.insert(
                "value_descent_failure".into(),
                Json::obj([
                    (
                        "u_generator_coeffs",
                        Json::Arr(
                            vf.u_generator_coeffs
                                .iter()
                                .map(|x| Json::str(x.to_string()))
                                .collect(),
                        ),
                    ),
                    (
                        "f_image_mod_p",
                        Json::Arr(
                            vf.f_image_mod_p
                                .iter()
                                .map(|x| Json::str(x.to_string()))
                                .collect(),
                        ),
                    ),
                    ("detail", Json::str(&vf.detail)),
                ]),
            );
        }
        obj.insert("verified".into(), Json::Bool(self.verified));
        obj.insert(
            "math_clauses".into(),
            Json::Arr(
                self.math_clauses
                    .iter()
                    .map(|c| Json::str(c.stable_id()))
                    .collect(),
            ),
        );
        Json::Obj(obj)
    }
}

impl SpectralComparisonReport {
    pub fn to_json(&self) -> Json {
        Json::obj([
            ("coarse_char_poly", Json::str(&self.coarse_char_poly)),
            ("fine_char_poly", Json::str(&self.fine_char_poly)),
            ("coarse_sqfree_poly", Json::str(&self.coarse_sqfree_poly)),
            ("fine_sqfree_poly", Json::str(&self.fine_sqfree_poly)),
            ("spectra_matched", Json::Bool(self.spectra_matched)),
            ("sqfree_matched", Json::Bool(self.sqfree_matched)),
            ("verified", Json::Bool(self.verified)),
            (
                "math_clauses",
                Json::Arr(
                    self.math_clauses
                        .iter()
                        .map(|c| Json::str(c.stable_id()))
                        .collect(),
                ),
            ),
        ])
    }
}

impl MonodromySelectionReport {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::new();
        obj.insert("param_name".into(), Json::str(&self.param_name));
        obj.insert("char_poly".into(), Json::str(&self.char_poly));
        obj.insert("separable_poly".into(), Json::str(&self.separable_poly));
        obj.insert(
            "discriminant_poly".into(),
            Json::str(&self.discriminant_poly),
        );
        obj.insert(
            "separable_degree_z".into(),
            Json::Nat(self.separable_degree_z as u64),
        );
        obj.insert(
            "global_sections".into(),
            Json::Arr(self.global_sections.iter().map(Json::str).collect()),
        );
        obj.insert(
            "global_mode_selectable".into(),
            Json::Bool(self.global_mode_selectable),
        );
        obj.insert("all_roots_split".into(), Json::Bool(self.all_roots_split));
        obj.insert(
            "two_invertible_in_diag_ring".into(),
            Json::Bool(self.two_invertible_in_diag_ring),
        );
        obj.insert("verified".into(), Json::Bool(self.verified));
        obj.insert(
            "math_clauses".into(),
            Json::Arr(
                self.math_clauses
                    .iter()
                    .map(|c| Json::str(c.stable_id()))
                    .collect(),
            ),
        );
        Json::Obj(obj)
    }
}

impl TowerLim1Report {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            ("domain".into(), self.domain.wire()),
            ("stage_dim".into(), Json::Nat(self.stage_dim as u64)),
            ("period".into(), Json::Nat(self.period as u64)),
            (
                "degreewise_surjective".into(),
                Json::Bool(self.degreewise_surjective),
            ),
            (
                "finite_stages_checked".into(),
                Json::Nat(self.finite_stages_checked as u64),
            ),
            (
                "finite_stages_solvable".into(),
                Json::Bool(self.finite_stages_solvable),
            ),
            (
                "finite_stage_witnesses_verified".into(),
                Json::Bool(self.finite_stage_witnesses_verified),
            ),
            (
                "mittag_leffler_holds".into(),
                Json::Bool(self.mittag_leffler_holds),
            ),
            (
                "clauses".into(),
                Json::Arr(
                    self.math_clauses
                        .iter()
                        .map(|c| Json::str(c.stable_id()))
                        .collect(),
                ),
            ),
        ]);
        match &self.lim1_status {
            TowerLim1Status::VanishesGlobalExists {
                periodic_solution,
                finite_determination_stage,
                unique_global_extension,
                non_uniqueness_witness,
                verified,
            } => {
                obj.insert("status".into(), Json::str("vanishes_global_exists"));
                obj.insert(
                    "periodic_solution".into(),
                    Json::Arr(
                        periodic_solution
                            .iter()
                            .map(|v| Json::Arr(v.iter().map(Json::str).collect()))
                            .collect(),
                    ),
                );
                obj.insert(
                    "finite_determination_stage".into(),
                    finite_determination_stage.map_or(Json::Null, |n| Json::Nat(n as u64)),
                );
                obj.insert(
                    "unique_global_extension".into(),
                    Json::Bool(*unique_global_extension),
                );
                if let Some((a, b)) = non_uniqueness_witness {
                    obj.insert(
                        "non_uniqueness_witness".into(),
                        Json::obj([
                            ("branch_zero", Json::Arr(a.iter().map(Json::str).collect())),
                            ("branch_alt", Json::Arr(b.iter().map(Json::str).collect())),
                        ]),
                    );
                }
                obj.insert("verified".into(), Json::Bool(*verified));
            }
            TowerLim1Status::ObstructionDetected {
                prime,
                cech_torsion_order,
                residue_class,
                cech_cover,
                projection_vector,
                scaling_factor,
                verified,
            } => {
                obj.insert("status".into(), Json::str("lim1_obstruction_detected"));
                obj.insert("prime".into(), Json::Nat(*prime));
                obj.insert("cech_torsion_order".into(), Json::Nat(*cech_torsion_order));
                obj.insert("residue_class".into(), Json::str(residue_class));
                obj.insert(
                    "cech_cover".into(),
                    Json::Arr(vec![Json::str(&cech_cover.0), Json::str(&cech_cover.1)]),
                );
                obj.insert(
                    "projection_vector".into(),
                    Json::Arr(projection_vector.iter().map(Json::str).collect()),
                );
                obj.insert("scaling_factor".into(), Json::str(scaling_factor));
                obj.insert("verified".into(), Json::Bool(*verified));
            }
            TowerLim1Status::Undetermined { detail } => {
                obj.insert("status".into(), Json::str("undetermined"));
                obj.insert("detail".into(), Json::str(detail));
            }
        }
        Json::Obj(obj)
    }
}

impl HolonomyH2Report {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            (
                "visible_group_order".into(),
                Json::Nat(self.visible_group_order as u64),
            ),
            (
                "vertical_group_order".into(),
                Json::Nat(self.vertical_group_order as u64),
            ),
            (
                "vertical_group_abelian".into(),
                Json::Bool(self.vertical_group_abelian),
            ),
            (
                "all_elements_liftable".into(),
                Json::Bool(self.all_elements_liftable),
            ),
            (
                "components".into(),
                Json::Arr(
                    self.component_summaries
                        .iter()
                        .map(|c| {
                            Json::obj([
                                ("component_index", Json::Nat(c.component_index as u64)),
                                ("root_vertex", Json::str(&c.root_vertex)),
                                (
                                    "vertices",
                                    Json::Arr(c.vertices.iter().map(Json::str).collect()),
                                ),
                                ("holonomy_order", Json::Nat(c.holonomy_order as u64)),
                                ("centralizer_order", Json::Nat(c.centralizer_order as u64)),
                            ])
                        })
                        .collect(),
                ),
            ),
            ("verified".into(), Json::Bool(self.verified)),
            (
                "clauses".into(),
                Json::Arr(
                    self.math_clauses
                        .iter()
                        .map(|c| Json::str(c.stable_id()))
                        .collect(),
                ),
            ),
        ]);
        match &self.section_status {
            GroupSectionStatus::SplitExists {
                h0_order,
                h1_order,
                cocycle_method,
                ..
            } => {
                obj.insert("status".into(), Json::str("split_exists"));
                obj.insert("cocycle_method".into(), Json::str(cocycle_method));
                if let Some(h0) = h0_order {
                    obj.insert("h0_order".into(), Json::Nat(*h0 as u64));
                }
                if let Some(h1) = h1_order {
                    obj.insert("h1_order".into(), Json::Nat(*h1 as u64));
                }
            }
            GroupSectionStatus::IndividualLiftFailed {
                failing_element,
                component_index,
                detail,
            } => {
                obj.insert("status".into(), Json::str("individual_lift_failed"));
                obj.insert("failing_element".into(), Json::str(failing_element));
                obj.insert("component_index".into(), Json::Nat(*component_index as u64));
                obj.insert("detail".into(), Json::str(detail));
            }
            GroupSectionStatus::H2Obstruction {
                failing_pair,
                failing_word,
                cocycle_value_id,
                cocycle_method,
                detail,
            } => {
                obj.insert("status".into(), Json::str("h2_obstruction"));
                obj.insert(
                    "failing_pair".into(),
                    Json::Arr(vec![Json::str(&failing_pair.0), Json::str(&failing_pair.1)]),
                );
                obj.insert(
                    "failing_word".into(),
                    Json::Arr(failing_word.iter().map(Json::str).collect()),
                );
                obj.insert("cocycle_value_id".into(), Json::str(cocycle_value_id));
                obj.insert("cocycle_method".into(), Json::str(cocycle_method));
                obj.insert("detail".into(), Json::str(detail));
            }
            GroupSectionStatus::Undetermined { detail } => {
                obj.insert("status".into(), Json::str("undetermined"));
                obj.insert("detail".into(), Json::str(detail));
            }
        }
        Json::Obj(obj)
    }
}
