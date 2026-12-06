//! `shigure integer_obstruction` 検査済みモデルの `ControlledEq` 実装（#6842）。

use super::BundleError;
use super::comparison::{Comparison, ControlledEq};
use crate::law::shigure::ast_ch16::{
    ShigureIntObsComplexSpec, ShigureIntObsCoordSpec, ShigureIntObsPeriodBoundSpec,
    ShigureIntObsRepairCheckSpec, ShigureIntObsTask, ShigureIntObsZeroReflectionSpec,
};

impl ControlledEq for ShigureIntObsCoordSpec {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.value, &other.value)
    }
}

impl ControlledEq for ShigureIntObsComplexSpec {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.name, &other.name)?;
        c.eq(&self.dims, &other.dims)?;
        c.eq(&self.diffs, &other.diffs)
    }
}

impl ControlledEq for ShigureIntObsRepairCheckSpec {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.degree, &other.degree)?;
        c.eq(&self.cocycle, &other.cocycle)
    }
}

impl ControlledEq for ShigureIntObsZeroReflectionSpec {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.degree, &other.degree)?;
        c.eq(&self.maps, &other.maps)
    }
}

impl ControlledEq for ShigureIntObsPeriodBoundSpec {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.degree, &other.degree)?;
        c.eq(&self.cocycle, &other.cocycle)?;
        c.eq(&self.cycle_basis, &other.cycle_basis)
    }
}

impl ControlledEq for ShigureIntObsTask {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.name, &other.name)?;
        c.eq(&self.reading, &other.reading)?;
        c.eq(&self.coeff_domain, &other.coeff_domain)?;
        c.eq(&self.origins, &other.origins)?;
        c.eq(&self.observed_coords, &other.observed_coords)?;
        c.eq(&self.complex, &other.complex)?;
        c.eq(&self.target_complex, &other.target_complex)?;
        c.eq(&self.repair_check, &other.repair_check)?;
        c.eq(&self.zero_reflection, &other.zero_reflection)?;
        c.eq(&self.period_bound, &other.period_bound)
    }
}
