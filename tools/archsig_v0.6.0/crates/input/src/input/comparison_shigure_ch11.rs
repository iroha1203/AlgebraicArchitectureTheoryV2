//! `shigure open_repair` 検査済みモデルの `ControlledEq` 実装（#6840）。

use super::BundleError;
use super::comparison::{Comparison, ControlledEq};
use crate::law::shigure::ast_ch11::{
    OpenRepairEdgeRole, ShigureAmbientExtension, ShigureClosedImpossibilitySpec,
    ShigureInternalReplaceSpec, ShigureInternalSideSpec, ShigureOpenRepairCoordSpec,
    ShigureOpenRepairEdge, ShigureOpenRepairFace, ShigureOpenRepairLawDecl,
    ShigureOpenRepairScopeSpec, ShigureOpenRepairTask, ShigureStrictIsoWitness,
    ShigureSubdivisionWitness,
};

impl ControlledEq for OpenRepairEdgeRole {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        if self == other { Ok(()) } else { c.mismatch() }
    }
}

impl ControlledEq for ShigureOpenRepairCoordSpec {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.value, &other.value)
    }
}

impl ControlledEq for ShigureOpenRepairLawDecl {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.name, &other.name)?;
        c.eq(&self.poly, &other.poly)
    }
}

impl ControlledEq for ShigureOpenRepairEdge {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.name, &other.name)?;
        c.eq(&self.src, &other.src)?;
        c.eq(&self.dst, &other.dst)?;
        c.eq(&self.role, &other.role)?;
        c.eq(&self.allowed_local, &other.allowed_local)?;
        c.eq(&self.allowed_ambient, &other.allowed_ambient)?;
        c.eq(&self.transport, &other.transport)
    }
}

impl ControlledEq for ShigureOpenRepairFace {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.name, &other.name)?;
        c.eq(&self.lhs_path, &other.lhs_path)?;
        c.eq(&self.rhs_path, &other.rhs_path)?;
        c.eq(&self.fixed, &other.fixed)?;
        c.eq(&self.defect, &other.defect)
    }
}

impl ControlledEq for ShigureAmbientExtension {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.extra_vertices, &other.extra_vertices)?;
        c.eq(&self.extra_fixed_vertices, &other.extra_fixed_vertices)?;
        c.eq(&self.extra_edges, &other.extra_edges)?;
        c.eq(&self.extra_faces, &other.extra_faces)
    }
}

impl ControlledEq for ShigureClosedImpossibilitySpec {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.kernel_dim, &other.kernel_dim)?;
        c.eq(&self.vertices, &other.vertices)?;
        c.eq(&self.fixed_vertices, &other.fixed_vertices)?;
        c.eq(&self.permission_inclusion, &other.permission_inclusion)?;
        c.eq(&self.edges, &other.edges)?;
        c.eq(&self.faces, &other.faces)?;
        c.eq(&self.ambient_extension, &other.ambient_extension)
    }
}

impl ControlledEq for ShigureInternalSideSpec {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.internal_vars, &other.internal_vars)?;
        c.eq(&self.internal_candidates, &other.internal_candidates)?;
        c.eq(&self.laws, &other.laws)
    }
}

impl ControlledEq for ShigureOpenRepairScopeSpec {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.name, &other.name)?;
        c.eq(&self.shared_allowed, &other.shared_allowed)?;
        c.eq(&self.before_allowed, &other.before_allowed)?;
        c.eq(&self.after_allowed, &other.after_allowed)
    }
}

impl ControlledEq for ShigureSubdivisionWitness {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.replaced_edge, &other.replaced_edge)?;
        c.eq(&self.split_edges[0], &other.split_edges[0])?;
        c.eq(&self.split_edges[1], &other.split_edges[1])?;
        c.eq(&self.transport_factor, &other.transport_factor)?;
        c.eq(&self.new_vertex_fixed, &other.new_vertex_fixed)
    }
}

impl ControlledEq for ShigureStrictIsoWitness {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.forward, &other.forward)?;
        c.eq(&self.backward, &other.backward)
    }
}

impl ControlledEq for ShigureInternalReplaceSpec {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.shared_vars, &other.shared_vars)?;
        c.eq(&self.shared_candidates, &other.shared_candidates)?;
        c.eq(&self.external_vars, &other.external_vars)?;
        c.eq(&self.nonlinear_out_of_scope, &other.nonlinear_out_of_scope)?;
        c.eq(&self.before_side, &other.before_side)?;
        c.eq(&self.after_side, &other.after_side)?;
        c.eq(&self.scopes, &other.scopes)?;
        c.eq(&self.subdivision, &other.subdivision)?;
        c.eq(&self.strict_iso, &other.strict_iso)
    }
}

impl ControlledEq for ShigureOpenRepairTask {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.name, &other.name)?;
        c.eq(&self.reading, &other.reading)?;
        c.eq(&self.coeff_domain, &other.coeff_domain)?;
        c.eq(&self.origins, &other.origins)?;
        c.eq(&self.observed_coords, &other.observed_coords)?;
        c.eq(&self.closed_impossibility, &other.closed_impossibility)?;
        c.eq(&self.internal_replace, &other.internal_replace)
    }
}
