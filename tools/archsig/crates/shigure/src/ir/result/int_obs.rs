//! AAT 第16章 §16.12・付録 C §C.5–C.7 `integer_obstruction` 計算の出力詳細 JSON 構造。

use archsig_common::canonical::{Json, JsonObject};

fn matrix_to_json(mat: &[Vec<String>]) -> Json {
    Json::Arr(
        mat.iter()
            .map(|r| Json::Arr(r.iter().map(Json::str).collect()))
            .collect(),
    )
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrimePowerCheckEntry {
    pub prime: String,
    pub exponent: u32,
    pub modulus: String,
    pub solvable: bool,
    pub solution_mod_p_alpha: Option<Vec<String>>,
    pub residue_verified: bool,
}

impl PrimePowerCheckEntry {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            ("prime".into(), Json::str(&self.prime)),
            ("exponent".into(), Json::Nat(self.exponent as u64)),
            ("modulus".into(), Json::str(&self.modulus)),
            ("solvable".into(), Json::Bool(self.solvable)),
            ("residue_verified".into(), Json::Bool(self.residue_verified)),
        ]);
        if let Some(sol) = &self.solution_mod_p_alpha {
            obj.insert(
                "solution_mod_p_alpha".into(),
                Json::Arr(sol.iter().map(Json::str).collect()),
            );
        }
        Json::Obj(obj)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntObsRepairCheckDetail {
    pub degree: usize,
    pub rank: usize,
    pub g_n: String,
    pub characteristic_poly: Vec<String>,
    pub q_poly: Vec<String>,
    pub harmonic_projection: Vec<String>,
    pub harmonic_norm_sq: String,
    pub rational_repair: Option<Vec<String>>,
    pub prime_power_checks: Vec<PrimePowerCheckEntry>,
    pub crt_solution: Option<Vec<String>>,
    pub integer_repair: Option<Vec<String>>,
    pub snf_solvable: bool,
    pub crt_agrees_with_snf: bool,
    pub reeval_verified: bool,
}

impl IntObsRepairCheckDetail {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            ("degree".into(), Json::Nat(self.degree as u64)),
            ("rank".into(), Json::Nat(self.rank as u64)),
            ("g_n".into(), Json::str(&self.g_n)),
            (
                "characteristic_poly".into(),
                Json::Arr(self.characteristic_poly.iter().map(Json::str).collect()),
            ),
            (
                "q_poly".into(),
                Json::Arr(self.q_poly.iter().map(Json::str).collect()),
            ),
            (
                "harmonic_projection".into(),
                Json::Arr(self.harmonic_projection.iter().map(Json::str).collect()),
            ),
            ("harmonic_norm_sq".into(), Json::str(&self.harmonic_norm_sq)),
            (
                "prime_power_checks".into(),
                Json::Arr(
                    self.prime_power_checks
                        .iter()
                        .map(PrimePowerCheckEntry::to_json)
                        .collect(),
                ),
            ),
            ("snf_solvable".into(), Json::Bool(self.snf_solvable)),
            (
                "crt_agrees_with_snf".into(),
                Json::Bool(self.crt_agrees_with_snf),
            ),
            ("reeval_verified".into(), Json::Bool(self.reeval_verified)),
        ]);
        if let Some(rr) = &self.rational_repair {
            obj.insert(
                "rational_repair".into(),
                Json::Arr(rr.iter().map(Json::str).collect()),
            );
        }
        if let Some(crt) = &self.crt_solution {
            obj.insert(
                "crt_solution".into(),
                Json::Arr(crt.iter().map(Json::str).collect()),
            );
        }
        if let Some(ir) = &self.integer_repair {
            obj.insert(
                "integer_repair".into(),
                Json::Arr(ir.iter().map(Json::str).collect()),
            );
        }
        Json::Obj(obj)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NonReflectionWitness {
    pub cocycle_z: Vec<String>,
    pub coboundary_b: Vec<String>,
    pub c_cocycle_verified: bool,
    pub cone_relation_verified: bool,
    pub not_coboundary_verified: bool,
}

impl NonReflectionWitness {
    pub fn to_json(&self) -> Json {
        Json::obj([
            (
                "cocycle_z",
                Json::Arr(self.cocycle_z.iter().map(Json::str).collect()),
            ),
            (
                "coboundary_b",
                Json::Arr(self.coboundary_b.iter().map(Json::str).collect()),
            ),
            ("c_cocycle_verified", Json::Bool(self.c_cocycle_verified)),
            (
                "cone_relation_verified",
                Json::Bool(self.cone_relation_verified),
            ),
            (
                "not_coboundary_verified",
                Json::Bool(self.not_coboundary_verified),
            ),
        ])
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntObsZeroReflectionDetail {
    pub degree: usize,
    pub map_matrix: Vec<Vec<String>>,
    pub cone_matrix: Vec<Vec<String>>,
    pub cone_kernel_basis: Vec<Vec<String>>,
    pub zero_reflecting: bool,
    pub non_reflection_witness: Option<NonReflectionWitness>,
    pub reeval_verified: bool,
}

impl IntObsZeroReflectionDetail {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            ("degree".into(), Json::Nat(self.degree as u64)),
            ("map_matrix".into(), matrix_to_json(&self.map_matrix)),
            ("cone_matrix".into(), matrix_to_json(&self.cone_matrix)),
            (
                "cone_kernel_basis".into(),
                matrix_to_json(&self.cone_kernel_basis),
            ),
            ("zero_reflecting".into(), Json::Bool(self.zero_reflecting)),
            ("reeval_verified".into(), Json::Bool(self.reeval_verified)),
        ]);
        if let Some(w) = &self.non_reflection_witness {
            obj.insert("non_reflection_witness".into(), w.to_json());
        }
        Json::Obj(obj)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LaplacianDegreeInvariant {
    pub degree: usize,
    pub dim: usize,
    pub rank_out: usize,
    pub eta_k: String,
    pub laplacian_det_prime: String,
    pub product_formula_verified: bool,
    pub torsion_invariants: Vec<String>,
    pub torsion_order: String,
    pub harmonic_regulator_sq: Option<String>,
    pub g_k_divisibility_verified: Option<bool>,
}

impl LaplacianDegreeInvariant {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            ("degree".into(), Json::Nat(self.degree as u64)),
            ("dim".into(), Json::Nat(self.dim as u64)),
            ("rank_out".into(), Json::Nat(self.rank_out as u64)),
            ("eta_k".into(), Json::str(&self.eta_k)),
            (
                "laplacian_det_prime".into(),
                Json::str(&self.laplacian_det_prime),
            ),
            (
                "product_formula_verified".into(),
                Json::Bool(self.product_formula_verified),
            ),
            (
                "torsion_invariants".into(),
                Json::Arr(self.torsion_invariants.iter().map(Json::str).collect()),
            ),
            ("torsion_order".into(), Json::str(&self.torsion_order)),
        ]);
        if let Some(reg) = &self.harmonic_regulator_sq {
            obj.insert("harmonic_regulator_sq".into(), Json::str(reg));
        }
        if let Some(div) = self.g_k_divisibility_verified {
            obj.insert("g_k_divisibility_verified".into(), Json::Bool(div));
        }
        Json::Obj(obj)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntObsPeriodBoundDetail {
    pub degree: usize,
    pub betti_number: usize,
    pub torsion_invariants: Vec<String>,
    pub torsion_order: String,
    pub cycle_basis: Vec<Vec<String>>,
    pub max_cycle_norm_sq: String,
    pub period_lower_bound_sq: Option<String>,
    pub harmonic_norm_sq: Option<String>,
    pub cocycle_pairings: Vec<String>,
    pub lower_bound_satisfied: Option<bool>,
    pub alternating_product_lhs: String,
    pub alternating_product_rhs: String,
    pub alternating_product_verified: bool,
    pub degree_invariants: Vec<LaplacianDegreeInvariant>,
    pub reeval_verified: bool,
}

impl IntObsPeriodBoundDetail {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            ("degree".into(), Json::Nat(self.degree as u64)),
            ("betti_number".into(), Json::Nat(self.betti_number as u64)),
            (
                "torsion_invariants".into(),
                Json::Arr(self.torsion_invariants.iter().map(Json::str).collect()),
            ),
            ("torsion_order".into(), Json::str(&self.torsion_order)),
            ("cycle_basis".into(), matrix_to_json(&self.cycle_basis)),
            (
                "max_cycle_norm_sq".into(),
                Json::str(&self.max_cycle_norm_sq),
            ),
            (
                "cocycle_pairings".into(),
                Json::Arr(self.cocycle_pairings.iter().map(Json::str).collect()),
            ),
            (
                "alternating_product_lhs".into(),
                Json::str(&self.alternating_product_lhs),
            ),
            (
                "alternating_product_rhs".into(),
                Json::str(&self.alternating_product_rhs),
            ),
            (
                "alternating_product_verified".into(),
                Json::Bool(self.alternating_product_verified),
            ),
            (
                "degree_invariants".into(),
                Json::Arr(
                    self.degree_invariants
                        .iter()
                        .map(LaplacianDegreeInvariant::to_json)
                        .collect(),
                ),
            ),
            ("reeval_verified".into(), Json::Bool(self.reeval_verified)),
        ]);
        if let Some(lb) = &self.period_lower_bound_sq {
            obj.insert("period_lower_bound_sq".into(), Json::str(lb));
        }
        if let Some(hn) = &self.harmonic_norm_sq {
            obj.insert("harmonic_norm_sq".into(), Json::str(hn));
        }
        if let Some(sat) = self.lower_bound_satisfied {
            obj.insert("lower_bound_satisfied".into(), Json::Bool(sat));
        }
        Json::Obj(obj)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntObsOutcomeDetail {
    pub task_name: String,
    pub repair_check: Option<IntObsRepairCheckDetail>,
    pub zero_reflection: Option<IntObsZeroReflectionDetail>,
    pub period_bound: Option<IntObsPeriodBoundDetail>,
    pub all_reeval_verified: bool,
}

impl IntObsOutcomeDetail {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            ("task_name".into(), Json::str(&self.task_name)),
            (
                "all_reeval_verified".into(),
                Json::Bool(self.all_reeval_verified),
            ),
        ]);
        if let Some(rc) = &self.repair_check {
            obj.insert("repair_check".into(), rc.to_json());
        }
        if let Some(zr) = &self.zero_reflection {
            obj.insert("zero_reflection".into(), zr.to_json());
        }
        if let Some(pb) = &self.period_bound {
            obj.insert("period_bound".into(), pb.to_json());
        }
        Json::Obj(obj)
    }
}
