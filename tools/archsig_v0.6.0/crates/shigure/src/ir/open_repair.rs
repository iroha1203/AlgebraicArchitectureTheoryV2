//! AAT 第11章 §11.12（閉部分観測からの外部非依存不能証拠と共有境界固定の内部置換）IR と検証。

use crate::ir::provenance::Provenance;
use crate::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use crate::ir::validate::ValidationError;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum OpenRepairEdgeRole {
    Fixed,
    AlwaysAllowed,
    Candidate,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpenRepairEdgeSpec {
    pub name: String,
    pub src: String,
    pub dst: String,
    pub role: OpenRepairEdgeRole,
    pub allowed_local: Option<bool>,
    pub allowed_ambient: Option<bool>,
    pub transport: Option<Vec<Vec<ScalarLit>>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpenRepairFaceSpec {
    pub name: String,
    pub lhs_path: Vec<String>,
    pub rhs_path: Vec<String>,
    pub fixed: bool,
    pub defect: Vec<ScalarLit>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AmbientExtensionSpec {
    pub extra_vertices: Vec<String>,
    pub extra_fixed_vertices: Vec<String>,
    pub extra_edges: Vec<OpenRepairEdgeSpec>,
    pub extra_faces: Vec<OpenRepairFaceSpec>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClosedImpossibilitySpec {
    pub kernel_dim: usize,
    pub vertices: Vec<String>,
    pub fixed_vertices: Vec<String>,
    pub permission_inclusion: bool,
    pub edges: Vec<OpenRepairEdgeSpec>,
    pub faces: Vec<OpenRepairFaceSpec>,
    pub ambient_extension: Option<AmbientExtensionSpec>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpenRepairLawSpec {
    pub name: String,
    pub poly: PolyExpr,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InternalSideSpec {
    pub internal_vars: Vec<String>,
    pub internal_candidates: Vec<String>,
    pub laws: Vec<OpenRepairLawSpec>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpenRepairScopeSpec {
    pub name: String,
    pub shared_allowed: Vec<String>,
    pub before_allowed: Vec<String>,
    pub after_allowed: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SubdivisionWitnessSpec {
    pub replaced_edge: String,
    pub split_edges: [String; 2],
    pub transport_factor: ScalarLit,
    pub new_vertex_fixed: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StrictIsoWitnessSpec {
    pub forward: BTreeMap<String, PolyExpr>,
    pub backward: BTreeMap<String, PolyExpr>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InternalReplaceSpec {
    pub shared_vars: Vec<String>,
    pub shared_candidates: Vec<String>,
    pub external_vars: Vec<String>,
    pub nonlinear_out_of_scope: bool,
    pub before_side: InternalSideSpec,
    pub after_side: InternalSideSpec,
    pub scopes: Vec<OpenRepairScopeSpec>,
    pub subdivision: Option<SubdivisionWitnessSpec>,
    pub strict_iso: Option<StrictIsoWitnessSpec>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpenRepairTaskSpec {
    pub name: String,
    pub coeff_domain: CoeffDomain,
    pub provenance: Provenance,
    pub closed_impossibility: Option<ClosedImpossibilitySpec>,
    pub internal_replace: Option<InternalReplaceSpec>,
    pub unobserved_slots: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedOpenRepairTask {
    spec: OpenRepairTaskSpec,
}

impl CheckedOpenRepairTask {
    pub fn spec(&self) -> &OpenRepairTaskSpec {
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

fn validate_closed_impossibility(ci: &ClosedImpossibilitySpec) -> Result<(), ValidationError> {
    if ci.kernel_dim == 0 || ci.vertices.is_empty() {
        return Err(err(
            "closed_impossibility requires kernel_dim >= 1 and non-empty vertices",
        ));
    }
    let mut vset: BTreeSet<&str> = ci.vertices.iter().map(String::as_str).collect();
    if vset.len() != ci.vertices.len() {
        return Err(err("duplicate vertex in closed_impossibility"));
    }
    for fv in &ci.fixed_vertices {
        if !vset.contains(fv.as_str()) {
            return Err(err(format!("unknown fixed vertex `{fv}`")));
        }
    }
    let mut edge_names = BTreeSet::new();
    for e in &ci.edges {
        if !edge_names.insert(e.name.as_str()) {
            return Err(err(format!("duplicate edge `{}`", e.name)));
        }
        if !vset.contains(e.src.as_str()) || !vset.contains(e.dst.as_str()) {
            return Err(err(format!(
                "edge `{}` references undeclared vertex",
                e.name
            )));
        }
        if let Some(mat) = &e.transport
            && (mat.len() != ci.kernel_dim || mat.iter().any(|r| r.len() != ci.kernel_dim))
        {
            return Err(err(format!(
                "edge `{}` transport dimension does not match kernel_dim={}",
                e.name, ci.kernel_dim
            )));
        }
    }
    for f in &ci.faces {
        if f.lhs_path.is_empty() || f.rhs_path.is_empty() {
            return Err(err(format!("face `{}` has empty path", f.name)));
        }
        if f.defect.len() != ci.kernel_dim {
            return Err(err(format!(
                "face `{}` defect length {} does not match kernel_dim={}",
                f.name,
                f.defect.len(),
                ci.kernel_dim
            )));
        }
        for eid in f.lhs_path.iter().chain(f.rhs_path.iter()) {
            if !edge_names.contains(eid.as_str()) {
                return Err(err(format!(
                    "face `{}` references undeclared edge `{eid}`",
                    f.name
                )));
            }
        }
    }
    if let Some(ext) = &ci.ambient_extension {
        for v in &ext.extra_vertices {
            if !vset.insert(v.as_str()) {
                return Err(err(format!("extra vertex `{v}` already exists")));
            }
        }
        for fv in &ext.extra_fixed_vertices {
            if !vset.contains(fv.as_str()) {
                return Err(err(format!("unknown extra fixed vertex `{fv}`")));
            }
        }
        for e in &ext.extra_edges {
            if !edge_names.insert(e.name.as_str()) {
                return Err(err(format!("duplicate extra edge `{}`", e.name)));
            }
            if !vset.contains(e.src.as_str()) || !vset.contains(e.dst.as_str()) {
                return Err(err(format!(
                    "extra edge `{}` references undeclared vertex",
                    e.name
                )));
            }
            if let Some(mat) = &e.transport
                && (mat.len() != ci.kernel_dim || mat.iter().any(|r| r.len() != ci.kernel_dim))
            {
                return Err(err(format!(
                    "extra edge `{}` transport dimension does not match kernel_dim={}",
                    e.name, ci.kernel_dim
                )));
            }
        }
        for f in &ext.extra_faces {
            if f.lhs_path.is_empty() || f.rhs_path.is_empty() || f.defect.len() != ci.kernel_dim {
                return Err(err(format!("invalid extra face `{}`", f.name)));
            }
            for eid in f.lhs_path.iter().chain(f.rhs_path.iter()) {
                if !edge_names.contains(eid.as_str()) {
                    return Err(err(format!(
                        "extra face `{}` references undeclared edge `{eid}`",
                        f.name
                    )));
                }
            }
        }
    }
    Ok(())
}

pub fn validate_open_repair_task(
    spec: OpenRepairTaskSpec,
) -> Result<CheckedOpenRepairTask, ValidationError> {
    if spec.name.trim().is_empty() {
        return Err(err("open_repair task name cannot be empty"));
    }
    if spec.closed_impossibility.is_none() && spec.internal_replace.is_none() {
        return Err(err(format!(
            "open_repair `{}` requires closed_impossibility or internal_replace",
            spec.name
        )));
    }
    if let Some(ci) = &spec.closed_impossibility {
        validate_closed_impossibility(ci)?;
    }
    if let Some(ir) = &spec.internal_replace {
        let shared: BTreeSet<&str> = ir.shared_vars.iter().map(String::as_str).collect();
        let ext: BTreeSet<&str> = ir.external_vars.iter().map(String::as_str).collect();
        let before: BTreeSet<&str> = ir
            .before_side
            .internal_vars
            .iter()
            .map(String::as_str)
            .collect();
        let after: BTreeSet<&str> = ir
            .after_side
            .internal_vars
            .iter()
            .map(String::as_str)
            .collect();
        if shared.len() != ir.shared_vars.len()
            || ext.len() != ir.external_vars.len()
            || before.len() != ir.before_side.internal_vars.len()
            || after.len() != ir.after_side.internal_vars.len()
        {
            return Err(err("duplicate variable in internal_replace"));
        }
        if !shared.is_disjoint(&before)
            || !shared.is_disjoint(&after)
            || !ext.is_disjoint(&shared)
            || !ext.is_disjoint(&before)
            || !ext.is_disjoint(&after)
        {
            return Err(err(
                "internal_replace shared_vars, external_vars, and internal_vars must be pairwise disjoint",
            ));
        }
        if let Some(iso) = &ir.strict_iso
            && (!iso
                .forward
                .keys()
                .all(|k| after.contains(k.as_str()) || shared.contains(k.as_str()))
                || !iso
                    .backward
                    .keys()
                    .all(|k| before.contains(k.as_str()) || shared.contains(k.as_str())))
        {
            return Err(err(
                "internal_replace strict_iso keys must belong to (after_side/before_side internal_vars) U shared_vars",
            ));
        }
        if let Some(sub) = &ir.subdivision
            && (!before.contains(sub.replaced_edge.as_str())
                || !after.contains(sub.split_edges[0].as_str())
                || !after.contains(sub.split_edges[1].as_str())
                || sub.split_edges[0] == sub.split_edges[1])
        {
            return Err(err("invalid subdivision edge references"));
        }
    }
    Ok(CheckedOpenRepairTask { spec })
}
