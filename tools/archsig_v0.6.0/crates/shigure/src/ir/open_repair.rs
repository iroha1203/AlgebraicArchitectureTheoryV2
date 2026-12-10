//! AAT 第11章 §11.12（閉部分観測からの外部非依存不能証拠と共有境界固定の内部置換）IR と検証。

use crate::ir::provenance::Provenance;
use crate::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use crate::ir::validate::{
    ProvenancePolicy, TaskHeader, ValidationCtx, ValidationError, require_non_empty,
};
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
    pub fn header(&self) -> TaskHeader {
        TaskHeader {
            name: self.spec.name.clone(),
            coeff_domain: Some(self.spec.coeff_domain.clone()),
            provenance: self.spec.provenance.clone(),
        }
    }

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

fn validate_closed_impossibility(
    vctx: &ValidationCtx<'_>,
    ci: &ClosedImpossibilitySpec,
) -> Result<(), ValidationError> {
    if ci.kernel_dim == 0 || ci.vertices.is_empty() {
        return Err(err(
            "closed_impossibility requires kernel_dim >= 1 and non-empty vertices",
        ));
    }
    let mut vset = vctx.check_unique_non_empty(
        ci.vertices.iter().map(String::as_str),
        "closed_impossibility vertex",
    )?;
    for fv in &ci.fixed_vertices {
        if !vset.contains(fv.as_str()) {
            return Err(err(format!("unknown fixed vertex `{fv}`")));
        }
    }
    let mut edge_names = BTreeSet::new();
    for e in &ci.edges {
        require_non_empty(&e.name, "closed_impossibility.edge.name")?;
        if !edge_names.insert(e.name.as_str()) {
            return Err(err(format!("duplicate edge `{}`", e.name)));
        }
        if !vset.contains(e.src.as_str()) || !vset.contains(e.dst.as_str()) {
            return Err(err(format!(
                "edge `{}` references undeclared vertex",
                e.name
            )));
        }
        if let Some(mat) = &e.transport {
            if mat.len() != ci.kernel_dim || mat.iter().any(|r| r.len() != ci.kernel_dim) {
                return Err(err(format!(
                    "edge `{}` transport dimension does not match kernel_dim={}",
                    e.name, ci.kernel_dim
                )));
            }
            for (r_idx, row) in mat.iter().enumerate() {
                for (c_idx, cell) in row.iter().enumerate() {
                    vctx.check_scalar(cell, &format!("edge `{}`.transport[{r_idx}][{c_idx}]", e.name))?;
                }
            }
        }
    }
    let mut face_names = BTreeSet::new();
    for f in &ci.faces {
        require_non_empty(&f.name, "closed_impossibility.face.name")?;
        if !face_names.insert(f.name.as_str()) {
            return Err(err(format!("duplicate face `{}`", f.name)));
        }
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
        for (d_idx, cell) in f.defect.iter().enumerate() {
            vctx.check_scalar(cell, &format!("face `{}`.defect[{d_idx}]", f.name))?;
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
            require_non_empty(v, "closed_impossibility.extra_vertex")?;
            if !vset.insert(v.clone()) {
                return Err(err(format!("extra vertex `{v}` already exists")));
            }
        }
        for fv in &ext.extra_fixed_vertices {
            if !vset.contains(fv.as_str()) {
                return Err(err(format!("unknown extra fixed vertex `{fv}`")));
            }
        }
        for e in &ext.extra_edges {
            require_non_empty(&e.name, "closed_impossibility.extra_edge.name")?;
            if !edge_names.insert(e.name.as_str()) {
                return Err(err(format!("duplicate extra edge `{}`", e.name)));
            }
            if !vset.contains(e.src.as_str()) || !vset.contains(e.dst.as_str()) {
                return Err(err(format!(
                    "extra edge `{}` references undeclared vertex",
                    e.name
                )));
            }
            if let Some(mat) = &e.transport {
                if mat.len() != ci.kernel_dim || mat.iter().any(|r| r.len() != ci.kernel_dim) {
                    return Err(err(format!(
                        "extra edge `{}` transport dimension does not match kernel_dim={}",
                        e.name, ci.kernel_dim
                    )));
                }
                for (r_idx, row) in mat.iter().enumerate() {
                    for (c_idx, cell) in row.iter().enumerate() {
                        vctx.check_scalar(
                            cell,
                            &format!("extra_edge `{}`.transport[{r_idx}][{c_idx}]", e.name),
                        )?;
                    }
                }
            }
        }
        for f in &ext.extra_faces {
            require_non_empty(&f.name, "closed_impossibility.extra_face.name")?;
            if !face_names.insert(f.name.as_str()) {
                return Err(err(format!("duplicate extra face `{}`", f.name)));
            }
            if f.lhs_path.is_empty() || f.rhs_path.is_empty() || f.defect.len() != ci.kernel_dim {
                return Err(err(format!("invalid extra face `{}`", f.name)));
            }
            for (d_idx, cell) in f.defect.iter().enumerate() {
                vctx.check_scalar(cell, &format!("extra_face `{}`.defect[{d_idx}]", f.name))?;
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
    let vctx = ValidationCtx::begin(
        "open_repair",
        &spec.name,
        Some(&spec.coeff_domain),
        &spec.provenance,
        ProvenancePolicy::AllowEmpty,
    )?;
    for (idx, slot) in spec.unobserved_slots.iter().enumerate() {
        require_non_empty(slot, &vctx.label(&format!("unobserved_slots[{idx}]")))?;
    }
    if spec.closed_impossibility.is_none() && spec.internal_replace.is_none() {
        return Err(err(format!(
            "open_repair `{}` requires closed_impossibility or internal_replace",
            spec.name
        )));
    }
    if let Some(ci) = &spec.closed_impossibility {
        validate_closed_impossibility(&vctx, ci)?;
    }
    if let Some(ir) = &spec.internal_replace {
        let shared = vctx.check_unique_non_empty(
            ir.shared_vars.iter().map(String::as_str),
            "internal_replace.shared_var",
        )?;
        let ext = vctx.check_unique_non_empty(
            ir.external_vars.iter().map(String::as_str),
            "internal_replace.external_var",
        )?;
        let before = vctx.check_unique_non_empty(
            ir.before_side.internal_vars.iter().map(String::as_str),
            "internal_replace.before_var",
        )?;
        let after = vctx.check_unique_non_empty(
            ir.after_side.internal_vars.iter().map(String::as_str),
            "internal_replace.after_var",
        )?;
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
        for c in &ir.shared_candidates {
            if !shared.contains(c) {
                return Err(ValidationError::UnknownRef {
                    kind: "shared_var",
                    name: c.clone(),
                    context: "internal_replace.shared_candidates".to_owned(),
                });
            }
        }
        for c in &ir.before_side.internal_candidates {
            if !before.contains(c) {
                return Err(ValidationError::UnknownRef {
                    kind: "before_side.internal_var",
                    name: c.clone(),
                    context: "internal_replace.before_side.internal_candidates".to_owned(),
                });
            }
        }
        for c in &ir.after_side.internal_candidates {
            if !after.contains(c) {
                return Err(ValidationError::UnknownRef {
                    kind: "after_side.internal_var",
                    name: c.clone(),
                    context: "internal_replace.after_side.internal_candidates".to_owned(),
                });
            }
        }
        let empty = BTreeSet::new();
        let before_all: BTreeSet<String> = shared
            .iter()
            .chain(&before)
            .chain(&ext)
            .cloned()
            .collect();
        let after_all: BTreeSet<String> = shared
            .iter()
            .chain(&after)
            .chain(&ext)
            .cloned()
            .collect();
        let mut before_law_names = BTreeSet::new();
        for l in &ir.before_side.laws {
            require_non_empty(&l.name, "internal_replace.before_side.law.name")?;
            if !before_law_names.insert(l.name.as_str()) {
                return Err(ValidationError::DuplicateDecl {
                    kind: "internal_replace before law",
                    name: l.name.clone(),
                });
            }
            vctx.check_poly(
                &l.poly,
                &before_all,
                &empty,
                &empty,
                &format!("internal_replace.before_side.law `{}`", l.name),
            )?;
        }
        let mut after_law_names = BTreeSet::new();
        for l in &ir.after_side.laws {
            require_non_empty(&l.name, "internal_replace.after_side.law.name")?;
            if !after_law_names.insert(l.name.as_str()) {
                return Err(ValidationError::DuplicateDecl {
                    kind: "internal_replace after law",
                    name: l.name.clone(),
                });
            }
            vctx.check_poly(
                &l.poly,
                &after_all,
                &empty,
                &empty,
                &format!("internal_replace.after_side.law `{}`", l.name),
            )?;
        }
        let mut scope_names = BTreeSet::new();
        for sc in &ir.scopes {
            require_non_empty(&sc.name, "internal_replace.scope.name")?;
            if !scope_names.insert(sc.name.as_str()) {
                return Err(ValidationError::DuplicateDecl {
                    kind: "internal_replace scope",
                    name: sc.name.clone(),
                });
            }
            for v in &sc.shared_allowed {
                if !shared.contains(v) {
                    return Err(ValidationError::UnknownRef {
                        kind: "shared_var",
                        name: v.clone(),
                        context: format!("internal_replace.scope `{}`.shared_allowed", sc.name),
                    });
                }
            }
            for v in &sc.before_allowed {
                if !before.contains(v) {
                    return Err(ValidationError::UnknownRef {
                        kind: "before_side.internal_var",
                        name: v.clone(),
                        context: format!("internal_replace.scope `{}`.before_allowed", sc.name),
                    });
                }
            }
            for v in &sc.after_allowed {
                if !after.contains(v) {
                    return Err(ValidationError::UnknownRef {
                        kind: "after_side.internal_var",
                        name: v.clone(),
                        context: format!("internal_replace.scope `{}`.after_allowed", sc.name),
                    });
                }
            }
        }
        let before_shared: BTreeSet<String> = shared.union(&before).cloned().collect();
        let after_shared: BTreeSet<String> = shared.union(&after).cloned().collect();
        if let Some(iso) = &ir.strict_iso {
            if !iso
                .forward
                .keys()
                .all(|k| after.contains(k) || shared.contains(k))
                || !iso
                    .backward
                    .keys()
                    .all(|k| before.contains(k) || shared.contains(k))
            {
                return Err(err(
                    "internal_replace strict_iso keys must belong to (after_side/before_side internal_vars) U shared_vars",
                ));
            }
            for (k, expr) in &iso.forward {
                vctx.check_poly(
                    expr,
                    &before_shared,
                    &empty,
                    &empty,
                    &format!("internal_replace.strict_iso.forward `{k}`"),
                )?;
            }
            for (k, expr) in &iso.backward {
                vctx.check_poly(
                    expr,
                    &after_shared,
                    &empty,
                    &empty,
                    &format!("internal_replace.strict_iso.backward `{k}`"),
                )?;
            }
        }
        if let Some(sub) = &ir.subdivision {
            if !before.contains(&sub.replaced_edge)
                || !after.contains(&sub.split_edges[0])
                || !after.contains(&sub.split_edges[1])
                || sub.split_edges[0] == sub.split_edges[1]
            {
                return Err(err("invalid subdivision edge references"));
            }
            vctx.check_scalar(
                &sub.transport_factor,
                "internal_replace.subdivision.transport_factor",
            )?;
        }
    }
    Ok(CheckedOpenRepairTask { spec })
}
