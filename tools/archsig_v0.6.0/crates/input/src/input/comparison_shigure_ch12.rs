//! `shigure multi_lift` 検査済みモデルの `ControlledEq` 実装（#6839）。

use super::BundleError;
use super::comparison::{Comparison, ControlledEq};
use crate::law::shigure::ast_ch12::{
    ShigureMultiLiftAllowed, ShigureMultiLiftCocycle, ShigureMultiLiftCoordSpec,
    ShigureMultiLiftFutureReqSpec, ShigureMultiLiftLawDecl, ShigureMultiLiftNamedVec,
    ShigureMultiLiftOverlapSpec, ShigureMultiLiftPsi, ShigureMultiLiftTask,
    ShigureMultiLiftTheoryComp, ShigureMultiLiftTransition, ShigureMultiLiftTripleSpec,
};

impl ControlledEq for ShigureMultiLiftCoordSpec {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.value, &other.value)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureMultiLiftLawDecl {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.name, &other.name)?;
        c.eq(&self.poly, &other.poly)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureMultiLiftNamedVec {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.values, &other.values)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureMultiLiftTripleSpec {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.vars, &other.vars)?;
        c.eq(&self.laws, &other.laws)?;
        c.eq(&self.base_point, &other.base_point)?;
        c.eq(&self.directions, &other.directions)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureMultiLiftTransition {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.i, &other.i)?;
        c.eq(&self.j, &other.j)?;
        c.eq(&self.elem, &other.elem)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureMultiLiftAllowed {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.i, &other.i)?;
        c.eq(&self.j, &other.j)?;
        c.eq(&self.elems, &other.elems)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureMultiLiftPsi {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.i, &other.i)?;
        c.eq(&self.j, &other.j)?;
        c.eq(&self.map, &other.map)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureMultiLiftCocycle {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.i, &other.i)?;
        c.eq(&self.j, &other.j)?;
        c.eq(&self.k, &other.k)?;
        c.eq(&self.elem, &other.elem)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureMultiLiftOverlapSpec {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.elements, &other.elements)?;
        c.eq(&self.identity, &other.identity)?;
        c.eq(&self.mul_table, &other.mul_table)?;
        c.eq(&self.patches, &other.patches)?;
        c.eq(&self.effective_descent, &other.effective_descent)?;
        c.eq(&self.transitions, &other.transitions)?;
        c.eq(&self.allowed, &other.allowed)?;
        c.eq(&self.psis, &other.psis)?;
        c.eq(&self.cocycles, &other.cocycles)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureMultiLiftTheoryComp {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.name, &other.name)?;
        c.eq(&self.extra_laws, &other.extra_laws)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureMultiLiftFutureReqSpec {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.req_vars, &other.req_vars)?;
        c.eq(&self.internal_vars, &other.internal_vars)?;
        c.eq(&self.laws, &other.laws)?;
        c.eq(&self.base_ring_contrast, &other.base_ring_contrast)?;
        c.eq(&self.candidates, &other.candidates)?;
        c.eq(&self.requirements, &other.requirements)?;
        c.eq(&self.theory_comparisons, &other.theory_comparisons)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureMultiLiftTask {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.name, &other.name)?;
        c.eq(&self.reading, &other.reading)?;
        c.eq(&self.coeff_domain, &other.coeff_domain)?;
        c.eq(&self.origins, &other.origins)?;
        c.eq(&self.observed_coords, &other.observed_coords)?;
        c.eq(&self.triple_lift, &other.triple_lift)?;
        c.eq(&self.nonabelian_overlap, &other.nonabelian_overlap)?;
        c.eq(&self.future_req, &other.future_req)?;
        c.eq(&self.span, &other.span)
    }
}
