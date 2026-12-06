//! `shigure hankel_realization` 検査済みモデルの `ControlledEq` 実装（#6841）。

use super::BundleError;
use super::comparison::{Comparison, ControlledEq};
use crate::law::shigure::ast_ch23::{
    HankelLawKind, ShigureHankelCompareSpec, ShigureHankelCoordSpec, ShigureHankelLawDecl,
    ShigureHankelLawTerm, ShigureHankelOpDecl, ShigureHankelRealizationBody,
    ShigureHankelRealizationTask, ShigureHankelSortDecl, ShigureHankelTableEntry,
};

impl ControlledEq for HankelLawKind {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        if self == other { Ok(()) } else { c.mismatch() }
    }
}

impl ControlledEq for ShigureHankelCoordSpec {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.value, &other.value)
    }
}

impl ControlledEq for ShigureHankelSortDecl {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.name, &other.name)?;
        c.eq(&self.state_dim, &other.state_dim)?;
        c.eq(&self.input_dim, &other.input_dim)?;
        c.eq(&self.output_dim, &other.output_dim)
    }
}

impl ControlledEq for ShigureHankelOpDecl {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.name, &other.name)?;
        c.eq(&self.src, &other.src)?;
        c.eq(&self.dst, &other.dst)
    }
}

impl ControlledEq for ShigureHankelLawTerm {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.negated, &other.negated)?;
        c.eq(&self.coeff, &other.coeff)?;
        c.eq(&self.path, &other.path)
    }
}

impl ControlledEq for ShigureHankelLawDecl {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.name, &other.name)?;
        c.eq(&self.kind, &other.kind)?;
        c.eq(&self.src, &other.src)?;
        c.eq(&self.dst, &other.dst)?;
        c.eq(&self.terms, &other.terms)
    }
}

impl ControlledEq for ShigureHankelTableEntry {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.path, &other.path)?;
        c.eq(&self.src, &other.src)?;
        c.eq(&self.dst, &other.dst)?;
        c.eq(&self.matrix, &other.matrix)
    }
}

impl ControlledEq for ShigureHankelRealizationBody {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.inputs, &other.inputs)?;
        c.eq(&self.outputs, &other.outputs)?;
        c.eq(&self.op_matrices, &other.op_matrices)
    }
}

impl ControlledEq for ShigureHankelCompareSpec {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.left, &other.left)?;
        c.eq(&self.right, &other.right)
    }
}

impl ControlledEq for ShigureHankelRealizationTask {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.name, &other.name)?;
        c.eq(&self.reading, &other.reading)?;
        c.eq(&self.coeff_domain, &other.coeff_domain)?;
        c.eq(&self.origins, &other.origins)?;
        c.eq(&self.observed_coords, &other.observed_coords)?;
        c.eq(&self.nonlinear_out_of_scope, &other.nonlinear_out_of_scope)?;
        c.eq(&self.sorts, &other.sorts)?;
        c.eq(&self.ops, &other.ops)?;
        c.eq(&self.laws, &other.laws)?;
        c.eq(&self.hankel_table, &other.hankel_table)?;
        c.eq(&self.minimality_check, &other.minimality_check)?;
        c.eq(&self.compare_realizations, &other.compare_realizations)
    }
}
