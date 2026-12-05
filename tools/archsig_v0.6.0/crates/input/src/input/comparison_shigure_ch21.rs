//! `shigure repair_obs` 検査済みモデルの `ControlledEq` 実装（#6835）。

use super::BundleError;
use super::comparison::{Comparison, ControlledEq};
use crate::law::shigure::ast_ch21::{
    ShigureAdaptiveCandidate, ShigureAdaptiveQuery, ShigureAdaptiveSpec, ShigureConservationEdge,
    ShigureConservationScope, ShigureConservationSpec, ShigureIntegerQuery,
    ShigureIntegerQueryKind, ShigureIntegerSufficiencySpec, ShigureOverwriteEdge,
    ShigureOverwriteFace, ShigureOverwriteInputPoint, ShigureOverwriteMode,
    ShigureOverwriteParetoSpec, ShigureOverwriteQuery, ShigureOverwriteQueryKind,
    ShigureOverwriteScope, ShigureParetoWeightQuery, ShigureRepairObsTask,
};
use crate::law::shigure::ast_phase5_obs::ShigureSymbolicValue;

impl ControlledEq for ShigureSymbolicValue {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        match (self, other) {
            (Self::Literal(a), Self::Literal(b)) => c.eq(a, b),
            (
                Self::ObservedField {
                    entity: e1,
                    field: f1,
                    span: s1,
                },
                Self::ObservedField {
                    entity: e2,
                    field: f2,
                    span: s2,
                },
            ) => {
                c.eq(e1, e2)?;
                c.eq(f1, f2)?;
                c.eq(s1, s2)
            }
            (Self::ObservedSubjectField(a), Self::ObservedSubjectField(b)) => {
                c.eq(&a.snapshot, &b.snapshot)?;
                c.eq(&a.subject, &b.subject)?;
                c.eq(&a.entity, &b.entity)?;
                c.eq(&a.field, &b.field)?;
                c.eq(&a.span, &b.span)
            }
            (Self::Missing, Self::Missing) => Ok(()),
            _ => c.mismatch(),
        }
    }
}

impl ControlledEq for ShigureAdaptiveQuery {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.cost, &other.cost)?;
        c.eq(&self.origin, &other.origin)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureAdaptiveCandidate {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.output, &other.output)?;
        c.eq(&self.responses, &other.responses)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureAdaptiveSpec {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        match (self, other) {
            (
                Self::Direct {
                    queries: q1,
                    candidates: c1,
                    span: s1,
                },
                Self::Direct {
                    queries: q2,
                    candidates: c2,
                    span: s2,
                },
            ) => {
                c.eq(q1, q2)?;
                c.eq(c1, c2)?;
                c.eq(s1, s2)
            }
            (
                Self::FromObservations {
                    observations_task: o1,
                    span: s1,
                },
                Self::FromObservations {
                    observations_task: o2,
                    span: s2,
                },
            ) => {
                c.eq(o1, o2)?;
                c.eq(s1, s2)
            }
            _ => c.mismatch(),
        }
    }
}

impl ControlledEq for ShigureConservationEdge {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.coords, &other.coords)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureConservationScope {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.edges, &other.edges)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureConservationSpec {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.finite_exponent, &other.finite_exponent)?;
        c.eq(&self.dim0, &other.dim0)?;
        c.eq(&self.dim1, &other.dim1)?;
        c.eq(&self.dim2, &other.dim2)?;
        c.eq(&self.d0, &other.d0)?;
        c.eq(&self.d1, &other.d1)?;
        c.eq(&self.always_allowed, &other.always_allowed)?;
        c.eq(&self.edges, &other.edges)?;
        c.eq(&self.scopes, &other.scopes)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureIntegerQueryKind {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        match (self, other) {
            (Self::Linear { coeffs: a }, Self::Linear { coeffs: b }) => c.eq(a, b),
            (
                Self::Residue {
                    coeffs: a,
                    modulus: m1,
                },
                Self::Residue {
                    coeffs: b,
                    modulus: m2,
                },
            ) => {
                c.eq(a, b)?;
                c.eq(m1, m2)
            }
            _ => c.mismatch(),
        }
    }
}

impl ControlledEq for ShigureIntegerQuery {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.kind, &other.kind)?;
        c.eq(&self.cost, &other.cost)?;
        c.eq(&self.origin, &other.origin)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureIntegerSufficiencySpec {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.num_repair_vars, &other.num_repair_vars)?;
        c.eq(&self.num_input_vars, &other.num_input_vars)?;
        c.eq(&self.d_matrix, &other.d_matrix)?;
        c.eq(&self.b_matrix, &other.b_matrix)?;
        c.eq(&self.b0, &other.b0)?;
        c.eq(&self.v0, &other.v0)?;
        c.eq(&self.lattice_generators, &other.lattice_generators)?;
        c.eq(&self.empty_family, &other.empty_family)?;
        c.eq(&self.queries, &other.queries)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureOverwriteMode {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        if self == other { Ok(()) } else { c.mismatch() }
    }
}

impl ControlledEq for ShigureOverwriteEdge {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.linear, &other.linear)?;
        c.eq(&self.base_translation, &other.base_translation)?;
        c.eq(&self.input_matrix, &other.input_matrix)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureOverwriteFace {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.left, &other.left)?;
        c.eq(&self.right, &other.right)?;
        c.eq(&self.base_comparison, &other.base_comparison)?;
        c.eq(&self.input_matrix, &other.input_matrix)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureOverwriteInputPoint {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.values, &other.values)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureOverwriteQueryKind {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        match (self, other) {
            (Self::Linear { coeffs: a }, Self::Linear { coeffs: b }) => c.eq(a, b),
            (
                Self::Residue {
                    coeffs: a,
                    modulus: m1,
                },
                Self::Residue {
                    coeffs: b,
                    modulus: m2,
                },
            ) => {
                c.eq(a, b)?;
                c.eq(m1, m2)
            }
            _ => c.mismatch(),
        }
    }
}

impl ControlledEq for ShigureOverwriteQuery {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.kind, &other.kind)?;
        c.eq(&self.cost, &other.cost)?;
        c.eq(&self.origin, &other.origin)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureOverwriteScope {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.edges, &other.edges)?;
        c.eq(&self.cost, &other.cost)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureParetoWeightQuery {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.alpha, &other.alpha)?;
        c.eq(&self.beta, &other.beta)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureOverwriteParetoSpec {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.mode, &other.mode)?;
        c.eq(&self.nucleus_dim, &other.nucleus_dim)?;
        c.eq(&self.input_dim, &other.input_dim)?;
        c.eq(&self.edges, &other.edges)?;
        c.eq(&self.faces, &other.faces)?;
        c.eq(&self.v0, &other.v0)?;
        c.eq(&self.lattice_generators, &other.lattice_generators)?;
        c.eq(&self.empty_family, &other.empty_family)?;
        c.eq(&self.input_points, &other.input_points)?;
        c.eq(&self.queries, &other.queries)?;
        c.eq(&self.scopes, &other.scopes)?;
        c.eq(&self.comparisons, &other.comparisons)?;
        c.eq(&self.weight_queries, &other.weight_queries)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureRepairObsTask {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.name, &other.name)?;
        c.eq(&self.reading, &other.reading)?;
        c.eq(&self.coeff_domain, &other.coeff_domain)?;
        c.eq(&self.origins, &other.origins)?;
        c.eq(&self.adaptive, &other.adaptive)?;
        c.eq(&self.conservation, &other.conservation)?;
        c.eq(&self.integer_sufficiency, &other.integer_sufficiency)?;
        c.eq(&self.overwrite_pareto, &other.overwrite_pareto)?;
        c.eq(&self.span, &other.span)
    }
}
