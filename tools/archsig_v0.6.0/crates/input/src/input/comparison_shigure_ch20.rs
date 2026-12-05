//! `shigure visibility` 検査済みモデルの `ControlledEq` 実装（#6837）。

use super::BundleError;
use super::comparison::{Comparison, ControlledEq};
use crate::law::shigure::ast_ch20::{
    ShigureVisibilityAffineCandidate, ShigureVisibilityAffineCandidateKind,
    ShigureVisibilityAffinePatch, ShigureVisibilityAffineSharedReadout,
    ShigureVisibilityAffineSpec, ShigureVisibilityCoordSpec, ShigureVisibilityFiniteTableSpec,
    ShigureVisibilitySupportDecl, ShigureVisibilityTableCandidate,
    ShigureVisibilityTableCandidateKind, ShigureVisibilityTablePatch, ShigureVisibilityTableRow,
    ShigureVisibilityTableSharedReadout, ShigureVisibilityTask, VisibilitySupportKind,
};

impl ControlledEq for ShigureVisibilityCoordSpec {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.value, &other.value)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for VisibilitySupportKind {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        if self == other { Ok(()) } else { c.mismatch() }
    }
}

impl ControlledEq for ShigureVisibilitySupportDecl {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.kind, &other.kind)?;
        c.eq(&self.id, &other.id)?;
        c.eq(&self.support, &other.support)?;
        c.eq(&self.patch, &other.patch)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureVisibilityTableRow {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.values, &other.values)?;
        c.eq(&self.eval, &other.eval)?;
        c.eq(&self.ok, &other.ok)?;
        c.eq(&self.pub_vals, &other.pub_vals)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureVisibilityTablePatch {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.coords, &other.coords)?;
        c.eq(&self.rows, &other.rows)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureVisibilityTableSharedReadout {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.p1, &other.p1)?;
        c.eq(&self.p2, &other.p2)?;
        c.eq(&self.left_map, &other.left_map)?;
        c.eq(&self.right_map, &other.right_map)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureVisibilityTableCandidateKind {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        match (self, other) {
            (Self::Local { patch: p1, map: m1 }, Self::Local { patch: p2, map: m2 }) => {
                c.eq(p1, p2)?;
                c.eq(m1, m2)
            }
            (
                Self::Shared {
                    p1: a1,
                    p2: b1,
                    left_map: l1,
                    right_map: r1,
                },
                Self::Shared {
                    p1: a2,
                    p2: b2,
                    left_map: l2,
                    right_map: r2,
                },
            ) => {
                c.eq(a1, a2)?;
                c.eq(b1, b2)?;
                c.eq(l1, l2)?;
                c.eq(r1, r2)
            }
            _ => c.mismatch(),
        }
    }
}

impl ControlledEq for ShigureVisibilityTableCandidate {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.cost, &other.cost)?;
        c.eq(&self.origin, &other.origin)?;
        c.eq(&self.kind, &other.kind)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureVisibilityFiniteTableSpec {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.coords, &other.coords)?;
        c.eq(&self.patches, &other.patches)?;
        c.eq(&self.supports, &other.supports)?;
        c.eq(&self.shared_readouts, &other.shared_readouts)?;
        c.eq(&self.candidates, &other.candidates)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureVisibilityAffinePatch {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.coords, &other.coords)?;
        c.eq(&self.base_point, &other.base_point)?;
        c.eq(&self.direction_matrix, &other.direction_matrix)?;
        c.eq(&self.eval_matrix, &other.eval_matrix)?;
        c.eq(&self.eval_offset, &other.eval_offset)?;
        c.eq(&self.pub_matrix, &other.pub_matrix)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureVisibilityAffineSharedReadout {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.p1, &other.p1)?;
        c.eq(&self.p2, &other.p2)?;
        c.eq(&self.on_coords, &other.on_coords)?;
        c.eq(&self.matrix, &other.matrix)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureVisibilityAffineCandidateKind {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        match (self, other) {
            (
                Self::Local {
                    patch: p1,
                    matrix: m1,
                },
                Self::Local {
                    patch: p2,
                    matrix: m2,
                },
            ) => {
                c.eq(p1, p2)?;
                c.eq(m1, m2)
            }
            (
                Self::Shared {
                    p1: a1,
                    p2: b1,
                    on_coords: o1,
                    matrix: m1,
                },
                Self::Shared {
                    p1: a2,
                    p2: b2,
                    on_coords: o2,
                    matrix: m2,
                },
            ) => {
                c.eq(a1, a2)?;
                c.eq(b1, b2)?;
                c.eq(o1, o2)?;
                c.eq(m1, m2)
            }
            _ => c.mismatch(),
        }
    }
}

impl ControlledEq for ShigureVisibilityAffineCandidate {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.cost, &other.cost)?;
        c.eq(&self.origin, &other.origin)?;
        c.eq(&self.kind, &other.kind)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureVisibilityAffineSpec {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.coords, &other.coords)?;
        c.eq(&self.patches, &other.patches)?;
        c.eq(&self.supports, &other.supports)?;
        c.eq(&self.shared_readouts, &other.shared_readouts)?;
        c.eq(&self.candidates, &other.candidates)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureVisibilityTask {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.name, &other.name)?;
        c.eq(&self.reading, &other.reading)?;
        c.eq(&self.coeff_domain, &other.coeff_domain)?;
        c.eq(&self.origins, &other.origins)?;
        c.eq(&self.observed_coords, &other.observed_coords)?;
        c.eq(&self.nonlinear_out_of_scope, &other.nonlinear_out_of_scope)?;
        c.eq(&self.finite_table, &other.finite_table)?;
        c.eq(&self.affine, &other.affine)?;
        c.eq(&self.span, &other.span)
    }
}
