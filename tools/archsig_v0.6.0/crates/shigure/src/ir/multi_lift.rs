//! AAT 第12章 §12.8–12.10（混合・三重持ち上げ障害・非可換重なり・将来要求耐性）IR と検証。

use crate::ir::provenance::Provenance;
use crate::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use crate::ir::validate::{
    ProvenancePolicy, TaskHeader, ValidationCtx, ValidationError, require_non_empty,
};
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
    pub fn header(&self) -> TaskHeader {
        TaskHeader {
            name: self.spec.name.clone(),
            coeff_domain: Some(self.spec.coeff_domain.clone()),
            provenance: self.spec.provenance.clone(),
        }
    }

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
    let vctx = ValidationCtx::begin(
        "multi_lift",
        &spec.name,
        Some(&spec.coeff_domain),
        &spec.provenance,
        ProvenancePolicy::AllowEmpty,
    )?;
    for (idx, slot) in spec.unobserved_slots.iter().enumerate() {
        require_non_empty(slot, &vctx.label(&format!("unobserved_slots[{idx}]")))?;
    }
    if spec.triple_lift.is_none() && spec.nonabelian_overlap.is_none() && spec.future_req.is_none()
    {
        return Err(err(format!(
            "multi_lift `{}` requires at least one analysis sub-spec",
            spec.name
        )));
    }
    let empty = BTreeSet::new();
    if let Some(tl) = &spec.triple_lift {
        if tl.vars.is_empty() || tl.directions.len() < 2 {
            return Err(err(
                "triple_lift requires non-empty vars and >= 2 directions",
            ));
        }
        let vset = vctx.check_unique_non_empty(
            tl.vars.iter().map(String::as_str),
            "triple_lift state variable",
        )?;
        if tl.base_point.len() != tl.vars.len()
            || !tl.vars.iter().all(|v| tl.base_point.contains_key(v))
        {
            return Err(err("triple_lift vars and base_point keys mismatch"));
        }
        for (k, v) in &tl.base_point {
            vctx.check_scalar(v, &format!("triple_lift.base_point `{k}`"))?;
        }
        let mut dir_ids = BTreeSet::new();
        for d in &tl.directions {
            require_non_empty(&d.id, "triple_lift.direction.id")?;
            if !dir_ids.insert(d.id.as_str()) {
                return Err(ValidationError::DuplicateDecl {
                    kind: "triple_lift direction",
                    name: d.id.clone(),
                });
            }
            if d.values.len() != tl.vars.len() || !tl.vars.iter().all(|v| d.values.contains_key(v))
            {
                return Err(err(format!(
                    "triple_lift direction `{}` does not match vars",
                    d.id
                )));
            }
            for (k, v) in &d.values {
                vctx.check_scalar(v, &format!("triple_lift.direction `{}`.{k}", d.id))?;
            }
        }
        let mut law_names = BTreeSet::new();
        for l in &tl.laws {
            require_non_empty(&l.name, "triple_lift.law.name")?;
            if !law_names.insert(l.name.as_str()) {
                return Err(ValidationError::DuplicateDecl {
                    kind: "triple_lift law",
                    name: l.name.clone(),
                });
            }
            vctx.check_poly(
                &l.poly,
                &vset,
                &empty,
                &empty,
                &format!("triple_lift.law `{}`", l.name),
            )?;
        }
    }
    if let Some(ov) = &spec.nonabelian_overlap {
        let g_len = ov.elements.len();
        if g_len == 0 || ov.identity >= g_len {
            return Err(err(
                "nonabelian_overlap requires non-empty elements and identity < elements.len()",
            ));
        }
        let _ = vctx.check_unique_non_empty(
            ov.elements.iter().map(String::as_str),
            "nonabelian_overlap element",
        )?;
        if ov.mul_table.len() != g_len
            || ov
                .mul_table
                .iter()
                .any(|row| row.len() != g_len || row.iter().any(|&v| v >= g_len))
        {
            return Err(err(
                "nonabelian_overlap mul_table shape or element index out of bounds",
            ));
        }
        let pset: BTreeSet<&str> = ov.patches.iter().map(String::as_str).collect();
        if ov.patches.len() < 3
            || pset.len() != ov.patches.len()
            || ov.patches.iter().any(|p| p.trim().is_empty())
        {
            return Err(err(
                "nonabelian_overlap requires at least 3 distinct non-empty patches",
            ));
        }
        for (p1, p2, g) in &ov.transitions {
            if !pset.contains(p1.as_str()) || !pset.contains(p2.as_str()) || *g >= g_len {
                return Err(err(
                    "nonabelian_overlap transition references invalid patch or group element",
                ));
            }
        }
        for (p1, p2, gs) in ov.allowed.iter().chain(&ov.psis) {
            if !pset.contains(p1.as_str())
                || !pset.contains(p2.as_str())
                || gs.iter().any(|&g| g >= g_len)
            {
                return Err(err(
                    "nonabelian_overlap patch pair or group element out of bounds",
                ));
            }
        }
        for (p1, p2, p3, g) in &ov.cocycles {
            if !pset.contains(p1.as_str())
                || !pset.contains(p2.as_str())
                || !pset.contains(p3.as_str())
                || *g >= g_len
            {
                return Err(err(
                    "nonabelian_overlap cocycle references invalid patch or group element",
                ));
            }
        }
    }
    if let Some(fr) = &spec.future_req {
        let req_set = vctx
            .check_unique_non_empty(fr.req_vars.iter().map(String::as_str), "future_req req_var")?;
        let int_set = vctx.check_unique_non_empty(
            fr.internal_vars.iter().map(String::as_str),
            "future_req internal_var",
        )?;
        if fr.internal_vars.is_empty() || fr.candidates.is_empty() {
            return Err(err(
                "future_req requires non-empty internal_vars and at least one candidate",
            ));
        }
        if !req_set.is_disjoint(&int_set) {
            return Err(err(
                "future_req req_vars and internal_vars must be distinct and disjoint",
            ));
        }
        let all_vars: BTreeSet<String> = req_set.union(&int_set).cloned().collect();
        let mut law_names = BTreeSet::new();
        for l in &fr.laws {
            require_non_empty(&l.name, "future_req.law.name")?;
            if !law_names.insert(l.name.as_str()) {
                return Err(ValidationError::DuplicateDecl {
                    kind: "future_req law",
                    name: l.name.clone(),
                });
            }
            vctx.check_poly(
                &l.poly,
                &all_vars,
                &empty,
                &empty,
                &format!("future_req.law `{}`", l.name),
            )?;
        }
        let expected_cand_len = req_set.len() + int_set.len();
        let mut cand_ids = BTreeSet::new();
        for cand in &fr.candidates {
            require_non_empty(&cand.id, "future_req.candidate.id")?;
            if !cand_ids.insert(cand.id.as_str()) {
                return Err(ValidationError::DuplicateDecl {
                    kind: "future_req candidate",
                    name: cand.id.clone(),
                });
            }
            if cand.values.len() != expected_cand_len
                || !fr
                    .req_vars
                    .iter()
                    .chain(&fr.internal_vars)
                    .all(|v| cand.values.contains_key(v))
            {
                return Err(err(format!(
                    "future_req candidate `{}` variable set does not match req_vars U internal_vars",
                    cand.id
                )));
            }
            for (k, v) in &cand.values {
                vctx.check_scalar(v, &format!("future_req.candidate `{}`.{k}", cand.id))?;
            }
        }
        let mut req_ids = BTreeSet::new();
        for r in &fr.requirements {
            require_non_empty(&r.id, "future_req.requirement.id")?;
            if !req_ids.insert(r.id.as_str()) {
                return Err(ValidationError::DuplicateDecl {
                    kind: "future_req requirement",
                    name: r.id.clone(),
                });
            }
            if r.values.len() != req_set.len()
                || !fr.req_vars.iter().all(|v| r.values.contains_key(v))
            {
                return Err(err(format!(
                    "future_req requirement `{}` variable set does not match req_vars",
                    r.id
                )));
            }
            for (k, v) in &r.values {
                vctx.check_scalar(v, &format!("future_req.requirement `{}`.{k}", r.id))?;
            }
        }
        let mut tc_names = BTreeSet::new();
        for tc in &fr.theory_comparisons {
            require_non_empty(&tc.name, "future_req.theory_comparison.name")?;
            if !tc_names.insert(tc.name.as_str()) {
                return Err(ValidationError::DuplicateDecl {
                    kind: "future_req theory_comparison",
                    name: tc.name.clone(),
                });
            }
            let mut extra_names = BTreeSet::new();
            for l in &tc.extra_laws {
                require_non_empty(&l.name, "future_req.theory_comparison.law.name")?;
                if !extra_names.insert(l.name.as_str()) {
                    return Err(ValidationError::DuplicateDecl {
                        kind: "future_req theory_comparison law",
                        name: format!("{}.{}", tc.name, l.name),
                    });
                }
                vctx.check_poly(
                    &l.poly,
                    &all_vars,
                    &empty,
                    &empty,
                    &format!(
                        "future_req.theory_comparison `{}` law `{}`",
                        tc.name, l.name
                    ),
                )?;
            }
        }
    }
    Ok(CheckedMultiLiftTask { spec })
}
