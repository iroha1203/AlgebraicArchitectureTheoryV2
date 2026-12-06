//! AAT 第12章 §12.8–12.10（混合・三重持ち上げ障害・非可換重なり・将来要求耐性）IR と検証。

use crate::ir::provenance::Provenance;
use crate::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use crate::ir::validate::ValidationError;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MultiLiftLawSpec {
    pub name: String,
    pub poly: PolyExpr,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MultiLiftNamedVecSpec {
    pub id: String,
    pub values: BTreeMap<String, ScalarLit>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MultiLiftTripleSpec {
    pub vars: Vec<String>,
    pub laws: Vec<MultiLiftLawSpec>,
    pub base_point: BTreeMap<String, ScalarLit>,
    pub directions: Vec<MultiLiftNamedVecSpec>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MultiLiftOverlapSpec {
    pub elements: Vec<String>,
    pub identity: usize,
    pub mul_table: Vec<Vec<usize>>,
    pub patches: Vec<String>,
    pub effective_descent: bool,
    pub transitions: Vec<(String, String, usize)>,
    pub allowed: Vec<(String, String, Vec<usize>)>,
    pub psis: Vec<(String, String, Vec<usize>)>,
    pub cocycles: Vec<(String, String, String, usize)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MultiLiftTheoryCompSpec {
    pub name: String,
    pub extra_laws: Vec<MultiLiftLawSpec>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MultiLiftFutureReqSpec {
    pub req_vars: Vec<String>,
    pub internal_vars: Vec<String>,
    pub laws: Vec<MultiLiftLawSpec>,
    pub base_ring_contrast: Option<String>,
    pub candidates: Vec<MultiLiftNamedVecSpec>,
    pub requirements: Vec<MultiLiftNamedVecSpec>,
    pub theory_comparisons: Vec<MultiLiftTheoryCompSpec>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MultiLiftTaskSpec {
    pub name: String,
    pub coeff_domain: CoeffDomain,
    pub provenance: Provenance,
    pub triple_lift: Option<MultiLiftTripleSpec>,
    pub nonabelian_overlap: Option<MultiLiftOverlapSpec>,
    pub future_req: Option<MultiLiftFutureReqSpec>,
    pub unobserved_slots: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedMultiLiftTask {
    spec: MultiLiftTaskSpec,
}

impl CheckedMultiLiftTask {
    pub fn spec(&self) -> &MultiLiftTaskSpec {
        &self.spec
    }

    pub fn coeff_domain(&self) -> &CoeffDomain {
        &self.spec.coeff_domain
    }

    pub fn provenance(&self) -> &Provenance {
        &self.spec.provenance
    }
}

fn err(msg: impl Into<String>) -> ValidationError {
    ValidationError::ConversionError { detail: msg.into() }
}

pub fn validate_multi_lift_task(
    spec: MultiLiftTaskSpec,
) -> Result<CheckedMultiLiftTask, ValidationError> {
    if spec.name.trim().is_empty() {
        return Err(err("multi_lift task name cannot be empty"));
    }
    if spec.triple_lift.is_none() && spec.nonabelian_overlap.is_none() && spec.future_req.is_none()
    {
        return Err(err(format!(
            "multi_lift `{}` requires at least one analysis sub-spec",
            spec.name
        )));
    }
    if let Some(tl) = &spec.triple_lift {
        if tl.vars.is_empty() || tl.directions.len() < 2 {
            return Err(err(
                "triple_lift requires non-empty vars and >= 2 directions",
            ));
        }
        let vset: BTreeSet<&str> = tl.vars.iter().map(String::as_str).collect();
        if vset.len() != tl.vars.len() || tl.base_point.len() != tl.vars.len() {
            return Err(err("triple_lift vars and base_point length mismatch"));
        }
        for d in &tl.directions {
            if d.values.len() != tl.vars.len() || !tl.vars.iter().all(|v| d.values.contains_key(v))
            {
                return Err(err(format!(
                    "triple_lift direction `{}` does not match vars",
                    d.id
                )));
            }
        }
    }
    if let Some(ov) = &spec.nonabelian_overlap
        && ov.patches.len() < 3
    {
        return Err(err("nonabelian_overlap requires at least three patches"));
    }
    if let Some(fr) = &spec.future_req
        && (fr.internal_vars.is_empty() || fr.candidates.is_empty())
    {
        return Err(err(
            "future_req requires non-empty internal_vars and at least one candidate",
        ));
    }
    Ok(CheckedMultiLiftTask { spec })
}
