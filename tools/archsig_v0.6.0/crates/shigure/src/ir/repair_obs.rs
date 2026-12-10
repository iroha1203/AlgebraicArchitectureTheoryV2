//! AAT 第21章後半（§21.8–21.14）の検証済み IR
//! （`RepairObsTaskSpec` / `CheckedRepairObsTask`）。

use crate::algebra::scalar::Rat;
use crate::ir::observation::CheckedObservationTask;
use crate::ir::provenance::{Provenance, SourceRef};
use crate::ir::term::{CoeffDomain, ScalarLit};
use crate::ir::validate::{
    ValidationError, require_non_empty, validate_scalar_lit, validate_source_ref,
};
use num_bigint::BigInt;
use num_traits::Signed;
use std::collections::{BTreeMap, BTreeSet};

// ---- 1. 適応的問い合わせ決定木（定理 21.20 / 命題 21.16）----

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdaptiveQuerySpec {
    pub id: String,
    pub cost: Option<Rat>,
    pub origin: SourceRef,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdaptiveCandidateSpec {
    pub id: String,
    pub output: String,
    pub responses: BTreeMap<String, String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AdaptiveSpec {
    Direct {
        queries: Vec<AdaptiveQuerySpec>,
        candidates: Vec<AdaptiveCandidateSpec>,
    },
    FromObservations(Box<CheckedObservationTask>),
}

// ---- 2. 凍結範囲の三項保存則（定理 21.17 / 例 21.18）----

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConservationEdgeSpec {
    pub id: String,
    pub coords: Vec<usize>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConservationScopeSpec {
    pub id: String,
    pub edges: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConservationSpec {
    pub finite_exponent: Option<BigInt>,
    pub dim0: usize,
    pub dim1: usize,
    pub dim2: usize,
    pub d0: Vec<Vec<ScalarLit>>,
    pub d1: Vec<Vec<ScalarLit>>,
    pub always_allowed: Vec<usize>,
    pub edges: Vec<ConservationEdgeSpec>,
    pub scopes: Vec<ConservationScopeSpec>,
}

// ---- 3. 整数アフィン修復の観測十分性と剰余障害（定理 21.23, 補題 21.24, 定理 21.25）----

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IntegerQueryKind {
    Linear {
        coeffs: Vec<BigInt>,
    },
    Residue {
        coeffs: Vec<BigInt>,
        modulus: BigInt,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntegerQuerySpec {
    pub id: String,
    pub kind: IntegerQueryKind,
    pub cost: Option<Rat>,
    pub origin: SourceRef,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntegerSufficiencySpec {
    pub num_repair_vars: usize,
    pub num_input_vars: usize,
    pub d_matrix: Vec<Vec<BigInt>>,
    pub b_matrix: Vec<Vec<BigInt>>,
    pub b0: Vec<BigInt>,
    pub v0: Option<Vec<BigInt>>,
    pub lattice_generators: Option<Vec<Vec<BigInt>>>,
    pub empty_family: bool,
    pub queries: Vec<IntegerQuerySpec>,
}

// ---- 4. 上書き置換と範囲×観測パレート最適化（構成 21.27〜定理 21.34）----

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OverwriteMode {
    FixedOverwrite,
    ChooseWithinScope,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OverwriteEdgeSpec {
    pub id: String,
    pub linear: Vec<Vec<ScalarLit>>,
    pub base_translation: Vec<ScalarLit>,
    pub input_matrix: Vec<Vec<ScalarLit>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OverwriteFaceSpec {
    pub id: String,
    pub left: Vec<String>,
    pub right: Vec<String>,
    pub base_comparison: Vec<ScalarLit>,
    pub input_matrix: Vec<Vec<ScalarLit>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OverwriteInputPointSpec {
    pub id: String,
    pub values: Vec<ScalarLit>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OverwriteQueryKind {
    Linear {
        coeffs: Vec<ScalarLit>,
    },
    Residue {
        coeffs: Vec<BigInt>,
        modulus: BigInt,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OverwriteQuerySpec {
    pub id: String,
    pub kind: OverwriteQueryKind,
    pub cost: Rat,
    pub origin: SourceRef,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OverwriteScopeSpec {
    pub id: String,
    pub edges: Vec<String>,
    pub cost: Rat,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParetoWeightQuerySpec {
    pub id: String,
    pub alpha: Rat,
    pub beta: Rat,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OverwriteParetoSpec {
    pub mode: OverwriteMode,
    pub nucleus_dim: usize,
    pub input_dim: usize,
    pub edges: Vec<OverwriteEdgeSpec>,
    pub faces: Vec<OverwriteFaceSpec>,
    pub v0: Option<Vec<ScalarLit>>,
    pub lattice_generators: Option<Vec<Vec<BigInt>>>,
    pub empty_family: bool,
    pub input_points: Vec<OverwriteInputPointSpec>,
    pub queries: Vec<OverwriteQuerySpec>,
    pub scopes: Vec<OverwriteScopeSpec>,
    pub comparisons: Vec<(String, String)>,
    pub weight_queries: Vec<ParetoWeightQuerySpec>,
}

// ---- 統合タスクモデル ----

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RepairObsTaskSpec {
    pub name: String,
    pub coeff_domain: CoeffDomain,
    pub adaptive: Option<AdaptiveSpec>,
    pub conservation: Option<ConservationSpec>,
    pub integer_sufficiency: Option<IntegerSufficiencySpec>,
    pub overwrite_pareto: Option<OverwriteParetoSpec>,
    pub provenance: Provenance,
    pub undeclared_unobserved_slots: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedRepairObsTask {
    name: String,
    coeff_domain: CoeffDomain,
    adaptive: Option<AdaptiveSpec>,
    conservation: Option<ConservationSpec>,
    integer_sufficiency: Option<IntegerSufficiencySpec>,
    overwrite_pareto: Option<OverwriteParetoSpec>,
    provenance: Provenance,
    undeclared_unobserved_slots: Vec<String>,
}

impl CheckedRepairObsTask {
    pub fn header(&self) -> crate::ir::validate::TaskHeader {
        crate::ir::validate::TaskHeader {
            name: self.name.clone(),
            coeff_domain: Some(self.coeff_domain.clone()),
            provenance: self.provenance.clone(),
        }
    }

    pub fn validate(spec: RepairObsTaskSpec) -> Result<Self, ValidationError> {
        validate_repair_obs_task(spec)
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn coeff_domain(&self) -> &CoeffDomain {
        &self.coeff_domain
    }

    pub fn adaptive(&self) -> Option<&AdaptiveSpec> {
        self.adaptive.as_ref()
    }

    pub fn conservation(&self) -> Option<&ConservationSpec> {
        self.conservation.as_ref()
    }

    pub fn integer_sufficiency(&self) -> Option<&IntegerSufficiencySpec> {
        self.integer_sufficiency.as_ref()
    }

    pub fn overwrite_pareto(&self) -> Option<&OverwriteParetoSpec> {
        self.overwrite_pareto.as_ref()
    }

    pub fn provenance(&self) -> &Provenance {
        &self.provenance
    }

    pub fn undeclared_unobserved_slots(&self) -> &[String] {
        &self.undeclared_unobserved_slots
    }

    pub fn all_unobserved_slots(&self) -> Vec<String> {
        let mut slots: BTreeSet<String> =
            self.undeclared_unobserved_slots.iter().cloned().collect();
        if let Some(AdaptiveSpec::FromObservations(obs)) = &self.adaptive {
            slots.extend(obs.unobserved_slots());
        }
        slots.into_iter().collect()
    }
}

pub fn validate_repair_obs_task(
    spec: RepairObsTaskSpec,
) -> Result<CheckedRepairObsTask, ValidationError> {
    let _vctx = crate::ir::validate::ValidationCtx::begin(
        "repair_obs",
        &spec.name,
        Some(&spec.coeff_domain),
        &spec.provenance,
        crate::ir::validate::ProvenancePolicy::RequireNonEmpty,
    )?;

    if spec.adaptive.is_none()
        && spec.conservation.is_none()
        && spec.integer_sufficiency.is_none()
        && spec.overwrite_pareto.is_none()
    {
        return Err(ValidationError::ConversionError {
            detail: format!(
                "repair_obs `{}` requires at least one analysis section",
                spec.name
            ),
        });
    }

    if let Some(adaptive) = &spec.adaptive {
        validate_adaptive(adaptive, &spec.name)?;
    }
    if let Some(conservation) = &spec.conservation {
        validate_conservation(conservation, &spec.coeff_domain, &spec.name)?;
    }
    if let Some(int_suf) = &spec.integer_sufficiency {
        validate_integer_sufficiency(int_suf, &spec.coeff_domain, &spec.name)?;
    }
    if let Some(pareto) = &spec.overwrite_pareto {
        validate_overwrite_pareto(pareto, &spec.coeff_domain, &spec.name)?;
    }

    Ok(CheckedRepairObsTask {
        name: spec.name,
        coeff_domain: spec.coeff_domain,
        adaptive: spec.adaptive,
        conservation: spec.conservation,
        integer_sufficiency: spec.integer_sufficiency,
        overwrite_pareto: spec.overwrite_pareto,
        provenance: spec.provenance,
        undeclared_unobserved_slots: spec.undeclared_unobserved_slots,
    })
}

fn validate_adaptive(adaptive: &AdaptiveSpec, task_name: &str) -> Result<(), ValidationError> {
    match adaptive {
        AdaptiveSpec::FromObservations(_) => Ok(()),
        AdaptiveSpec::Direct {
            queries,
            candidates,
        } => {
            if queries.is_empty() {
                return Err(ValidationError::ConversionError {
                    detail: format!(
                        "repair_obs `{task_name}` adaptive requires at least one query"
                    ),
                });
            }
            let mut q_ids = BTreeSet::new();
            let mut with_cost = 0usize;
            let mut without_cost = 0usize;
            for q in queries {
                require_non_empty(&q.id, "adaptive.query.id")?;
                if !q_ids.insert(q.id.as_str()) {
                    return Err(ValidationError::DuplicateDecl {
                        kind: "adaptive_query",
                        name: q.id.clone(),
                    });
                }
                validate_source_ref(&q.origin, &format!("adaptive query `{}`", q.id))?;
                if let Some(cost) = &q.cost {
                    if cost.is_negative() {
                        return Err(ValidationError::ConversionError {
                            detail: format!("adaptive query `{}` cost cannot be negative", q.id),
                        });
                    }
                    with_cost += 1;
                } else {
                    without_cost += 1;
                }
            }
            if with_cost > 0 && without_cost > 0 {
                return Err(ValidationError::ConversionError {
                    detail: format!(
                        "repair_obs `{task_name}` adaptive must specify cost on all queries or none"
                    ),
                });
            }
            let mut c_ids = BTreeSet::new();
            for c in candidates {
                require_non_empty(&c.id, "adaptive.candidate.id")?;
                if !c_ids.insert(c.id.as_str()) {
                    return Err(ValidationError::DuplicateDecl {
                        kind: "adaptive_candidate",
                        name: c.id.clone(),
                    });
                }
                for qid in &q_ids {
                    if !c.responses.contains_key(*qid) {
                        return Err(ValidationError::UnknownRef {
                            kind: "adaptive_query",
                            name: (*qid).to_owned(),
                            context: format!("candidate `{}`", c.id),
                        });
                    }
                }
                for k in c.responses.keys() {
                    if !q_ids.contains(k.as_str()) {
                        return Err(ValidationError::UnknownRef {
                            kind: "adaptive_query",
                            name: k.clone(),
                            context: format!("candidate `{}`", c.id),
                        });
                    }
                }
            }
            Ok(())
        }
    }
}

fn validate_conservation(
    cons: &ConservationSpec,
    domain: &CoeffDomain,
    task_name: &str,
) -> Result<(), ValidationError> {
    if let Some(m) = &cons.finite_exponent {
        if *m < BigInt::from(2) {
            return Err(ValidationError::ConversionError {
                detail: format!("repair_obs `{task_name}` finite_exponent must be >= 2"),
            });
        }
        if !matches!(domain, CoeffDomain::Z) {
            return Err(ValidationError::DomainMismatch {
                expected: CoeffDomain::Z,
                actual: domain.clone(),
                context: "conservation finite_exponent".to_owned(),
            });
        }
    }
    validate_lit_matrix(&cons.d0, cons.dim1, cons.dim0, domain, "conservation.d0")?;
    validate_lit_matrix(&cons.d1, cons.dim2, cons.dim1, domain, "conservation.d1")?;
    let mut covered = vec![false; cons.dim1];
    for &idx in &cons.always_allowed {
        if idx >= cons.dim1 || covered[idx] {
            return Err(ValidationError::ConversionError {
                detail: format!("invalid always_allowed coordinate {idx} in `{task_name}`"),
            });
        }
        covered[idx] = true;
    }
    let mut edge_ids = BTreeSet::new();
    for e in &cons.edges {
        if !edge_ids.insert(e.id.as_str()) {
            return Err(ValidationError::DuplicateDecl {
                kind: "conservation_edge",
                name: e.id.clone(),
            });
        }
        for &idx in &e.coords {
            if idx >= cons.dim1 || covered[idx] {
                return Err(ValidationError::ConversionError {
                    detail: format!("invalid edge `{}` coordinate {idx} in `{task_name}`", e.id),
                });
            }
            covered[idx] = true;
        }
    }
    if covered.iter().any(|&c| !c) {
        return Err(ValidationError::ConversionError {
            detail: format!(
                "conservation coordinates must partition 0..{} in `{task_name}`",
                cons.dim1
            ),
        });
    }
    let mut scope_ids = BTreeSet::new();
    for s in &cons.scopes {
        if !scope_ids.insert(s.id.as_str()) {
            return Err(ValidationError::DuplicateDecl {
                kind: "conservation_scope",
                name: s.id.clone(),
            });
        }
        for eid in &s.edges {
            if !edge_ids.contains(eid.as_str()) {
                return Err(ValidationError::UnknownRef {
                    kind: "conservation_edge",
                    name: eid.clone(),
                    context: format!("scope `{}`", s.id),
                });
            }
        }
    }
    Ok(())
}

fn validate_integer_sufficiency(
    spec: &IntegerSufficiencySpec,
    domain: &CoeffDomain,
    task_name: &str,
) -> Result<(), ValidationError> {
    if !matches!(domain, CoeffDomain::Z) {
        return Err(ValidationError::DomainMismatch {
            expected: CoeffDomain::Z,
            actual: domain.clone(),
            context: format!("repair_obs `{task_name}` integer_sufficiency"),
        });
    }
    let q = spec.d_matrix.len();
    if spec.b_matrix.len() != q || spec.b0.len() != q {
        return Err(ValidationError::ConversionError {
            detail: format!("integer_sufficiency row mismatch in `{task_name}`"),
        });
    }
    for row in &spec.d_matrix {
        if row.len() != spec.num_repair_vars {
            return Err(ValidationError::ConversionError {
                detail: format!("integer_sufficiency d_matrix width mismatch in `{task_name}`"),
            });
        }
    }
    for row in &spec.b_matrix {
        if row.len() != spec.num_input_vars {
            return Err(ValidationError::ConversionError {
                detail: format!("integer_sufficiency b_matrix width mismatch in `{task_name}`"),
            });
        }
    }
    if let Some(v0) = &spec.v0
        && v0.len() != spec.num_input_vars
    {
        return Err(ValidationError::ConversionError {
            detail: format!("integer_sufficiency v0 length mismatch in `{task_name}`"),
        });
    }
    if let Some(t) = &spec.lattice_generators {
        if t.len() != spec.num_input_vars {
            return Err(ValidationError::ConversionError {
                detail: format!(
                    "integer_sufficiency lattice_generators row mismatch in `{task_name}`"
                ),
            });
        }
        let k = t.first().map_or(0, Vec::len);
        if t.iter().any(|r| r.len() != k) {
            return Err(ValidationError::ConversionError {
                detail: format!("integer_sufficiency lattice_generators ragged in `{task_name}`"),
            });
        }
    }
    let mut with_cost = 0usize;
    let mut without_cost = 0usize;
    let mut q_ids = BTreeSet::new();
    for query in &spec.queries {
        if !q_ids.insert(query.id.as_str()) {
            return Err(ValidationError::DuplicateDecl {
                kind: "integer_query",
                name: query.id.clone(),
            });
        }
        validate_source_ref(&query.origin, &format!("integer query `{}`", query.id))?;
        match &query.kind {
            IntegerQueryKind::Linear { coeffs } => {
                if coeffs.len() != spec.num_input_vars {
                    return Err(ValidationError::ConversionError {
                        detail: format!("query `{}` coeff length mismatch", query.id),
                    });
                }
            }
            IntegerQueryKind::Residue { coeffs, modulus } => {
                if coeffs.len() != spec.num_input_vars || !modulus.is_positive() {
                    return Err(ValidationError::ConversionError {
                        detail: format!("invalid residue query `{}`", query.id),
                    });
                }
            }
        }
        if let Some(cost) = &query.cost {
            if cost.is_negative() {
                return Err(ValidationError::ConversionError {
                    detail: format!("query `{}` cost cannot be negative", query.id),
                });
            }
            with_cost += 1;
        } else {
            without_cost += 1;
        }
    }
    if with_cost > 0 && without_cost > 0 {
        return Err(ValidationError::ConversionError {
            detail: format!(
                "repair_obs `{task_name}` integer_sufficiency must specify cost on all queries or none"
            ),
        });
    }
    Ok(())
}

fn validate_overwrite_pareto(
    spec: &OverwriteParetoSpec,
    domain: &CoeffDomain,
    task_name: &str,
) -> Result<(), ValidationError> {
    if spec.nucleus_dim == 0 {
        return Err(ValidationError::ConversionError {
            detail: format!("overwrite_pareto nucleus_dim must be >= 1 in `{task_name}`"),
        });
    }
    let d = spec.nucleus_dim;
    let n = spec.input_dim;
    let mut edge_ids = BTreeSet::new();
    for e in &spec.edges {
        if !edge_ids.insert(e.id.as_str()) {
            return Err(ValidationError::DuplicateDecl {
                kind: "overwrite_edge",
                name: e.id.clone(),
            });
        }
        validate_lit_matrix(&e.linear, d, d, domain, &format!("edge `{}`.linear", e.id))?;
        if e.base_translation.len() != d {
            return Err(ValidationError::ConversionError {
                detail: format!("edge `{}` base_translation length mismatch", e.id),
            });
        }
        for lit in &e.base_translation {
            validate_scalar_lit(lit, domain, &format!("edge `{}`.base_translation", e.id))?;
        }
        validate_lit_matrix(
            &e.input_matrix,
            d,
            n,
            domain,
            &format!("edge `{}`.input_matrix", e.id),
        )?;
    }
    let mut face_ids = BTreeSet::new();
    for f in &spec.faces {
        if !face_ids.insert(f.id.as_str()) {
            return Err(ValidationError::DuplicateDecl {
                kind: "overwrite_face",
                name: f.id.clone(),
            });
        }
        for eid in f.left.iter().chain(&f.right) {
            if !edge_ids.contains(eid.as_str()) {
                return Err(ValidationError::UnknownRef {
                    kind: "overwrite_edge",
                    name: eid.clone(),
                    context: format!("face `{}`", f.id),
                });
            }
        }
        if f.base_comparison.len() != d {
            return Err(ValidationError::ConversionError {
                detail: format!("face `{}` base_comparison length mismatch", f.id),
            });
        }
        for lit in &f.base_comparison {
            validate_scalar_lit(lit, domain, &format!("face `{}`.base_comparison", f.id))?;
        }
        validate_lit_matrix(
            &f.input_matrix,
            d,
            n,
            domain,
            &format!("face `{}`.input_matrix", f.id),
        )?;
    }
    if let Some(v0) = &spec.v0 {
        if v0.len() != n {
            return Err(ValidationError::ConversionError {
                detail: format!("overwrite_pareto v0 length mismatch in `{task_name}`"),
            });
        }
        for lit in v0 {
            validate_scalar_lit(lit, domain, "overwrite_pareto.v0")?;
        }
    }
    if let Some(t) = &spec.lattice_generators {
        if t.len() != n {
            return Err(ValidationError::ConversionError {
                detail: format!(
                    "overwrite_pareto lattice_generators row count mismatch in `{task_name}`"
                ),
            });
        }
        let k = t.first().map_or(0, Vec::len);
        if t.iter().any(|r| r.len() != k) {
            return Err(ValidationError::ConversionError {
                detail: format!("overwrite_pareto lattice_generators ragged rows in `{task_name}`"),
            });
        }
    }
    for pt in &spec.input_points {
        if pt.values.len() != n {
            return Err(ValidationError::ConversionError {
                detail: format!("input_point `{}` length mismatch", pt.id),
            });
        }
        for lit in &pt.values {
            validate_scalar_lit(lit, domain, &format!("input_point `{}`", pt.id))?;
        }
    }
    let mut q_ids = BTreeSet::new();
    for q in &spec.queries {
        if !q_ids.insert(q.id.as_str()) {
            return Err(ValidationError::DuplicateDecl {
                kind: "overwrite_query",
                name: q.id.clone(),
            });
        }
        validate_source_ref(&q.origin, &format!("overwrite query `{}`", q.id))?;
        if q.cost.is_negative() {
            return Err(ValidationError::ConversionError {
                detail: format!("query `{}` cost cannot be negative", q.id),
            });
        }
        match &q.kind {
            OverwriteQueryKind::Linear { coeffs } => {
                if coeffs.len() != n {
                    return Err(ValidationError::ConversionError {
                        detail: format!("query `{}` coeff length mismatch", q.id),
                    });
                }
                for lit in coeffs {
                    validate_scalar_lit(lit, domain, &format!("query `{}`", q.id))?;
                }
            }
            OverwriteQueryKind::Residue { coeffs, modulus } => {
                if !matches!(domain, CoeffDomain::Z) {
                    return Err(ValidationError::DomainMismatch {
                        expected: CoeffDomain::Z,
                        actual: domain.clone(),
                        context: format!("overwrite_pareto residue query `{}`", q.id),
                    });
                }
                if coeffs.len() != n || !modulus.is_positive() {
                    return Err(ValidationError::ConversionError {
                        detail: format!("invalid residue query `{}`", q.id),
                    });
                }
            }
        }
    }
    let mut scope_ids = BTreeSet::new();
    for s in &spec.scopes {
        if !scope_ids.insert(s.id.as_str()) {
            return Err(ValidationError::DuplicateDecl {
                kind: "overwrite_scope",
                name: s.id.clone(),
            });
        }
        if s.cost.is_negative() {
            return Err(ValidationError::ConversionError {
                detail: format!("scope `{}` cost cannot be negative", s.id),
            });
        }
        for eid in &s.edges {
            if !edge_ids.contains(eid.as_str()) {
                return Err(ValidationError::UnknownRef {
                    kind: "overwrite_edge",
                    name: eid.clone(),
                    context: format!("scope `{}`", s.id),
                });
            }
        }
    }
    for (a, b) in &spec.comparisons {
        if !scope_ids.contains(a.as_str()) || !scope_ids.contains(b.as_str()) {
            return Err(ValidationError::UnknownRef {
                kind: "overwrite_scope",
                name: if !scope_ids.contains(a.as_str()) {
                    a.clone()
                } else {
                    b.clone()
                },
                context: "compare_overwrites".to_owned(),
            });
        }
    }
    for w in &spec.weight_queries {
        if w.alpha.is_negative() || w.alpha.is_zero() || w.beta.is_negative() || w.beta.is_zero() {
            return Err(ValidationError::ConversionError {
                detail: format!("weight_query `{}` weights must be positive", w.id),
            });
        }
    }
    Ok(())
}

fn validate_lit_matrix(
    mat: &[Vec<ScalarLit>],
    rows: usize,
    cols: usize,
    domain: &CoeffDomain,
    context: &str,
) -> Result<(), ValidationError> {
    if mat.len() != rows {
        return Err(ValidationError::ConversionError {
            detail: format!("{context} row count {} != expected {rows}", mat.len()),
        });
    }
    for row in mat {
        if row.len() != cols {
            return Err(ValidationError::ConversionError {
                detail: format!("{context} col count {} != expected {cols}", row.len()),
            });
        }
        for lit in row {
            validate_scalar_lit(lit, domain, context)?;
        }
    }
    Ok(())
}
