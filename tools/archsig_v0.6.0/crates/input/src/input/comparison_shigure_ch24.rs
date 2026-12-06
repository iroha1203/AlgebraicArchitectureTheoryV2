//! `shigure safe_scheme` 検査済みモデルの `ControlledEq` 実装（#6838）。

use super::BundleError;
use super::comparison::{Comparison, ControlledEq};
use crate::law::shigure::ast_ch24::{
    ShigureSafeSchemeCoordSpec, ShigureSafeSchemeDualState, ShigureSafeSchemeInitialState,
    ShigureSafeSchemeLawDecl, ShigureSafeSchemeOpDecl, ShigureSafeSchemeTask,
};

impl ControlledEq for ShigureSafeSchemeCoordSpec {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.value, &other.value)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureSafeSchemeLawDecl {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.name, &other.name)?;
        c.eq(&self.poly, &other.poly)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureSafeSchemeOpDecl {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.name, &other.name)?;
        c.eq(&self.guard, &other.guard)?;
        c.eq(&self.updates, &other.updates)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureSafeSchemeInitialState {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.values, &other.values)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureSafeSchemeDualState {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.values, &other.values)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureSafeSchemeTask {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.name, &other.name)?;
        c.eq(&self.reading, &other.reading)?;
        c.eq(&self.coeff_domain, &other.coeff_domain)?;
        c.eq(&self.origins, &other.origins)?;
        c.eq(&self.observed_coords, &other.observed_coords)?;
        c.eq(&self.vars, &other.vars)?;
        c.eq(&self.laws, &other.laws)?;
        c.eq(&self.operations, &other.operations)?;
        c.eq(&self.initial_states, &other.initial_states)?;
        c.eq(&self.dual_states, &other.dual_states)?;
        c.eq(&self.span, &other.span)
    }
}
