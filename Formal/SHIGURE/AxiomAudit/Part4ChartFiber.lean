import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartActual
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartBased
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartBasedFiber
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartBasedTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartBasedZero
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartFrame
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartFrameTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartModelMap
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartOriginal
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartPointZero
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartReduction
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartToActual

/-! # Kernel audit for the fiber of the fixed chart and the derivation action -/

namespace SHIGURE.AxiomAudit.Part4ChartFiber

/-- The Section 12.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.AffineReduction.Core.Constants.Comparison.actual,
  SHIGURE.AffineReduction.Core.Constants.Comparison.points,
  SHIGURE.AffineReduction.Core.Constants.Comparison.points_apply,
  SHIGURE.AffineReduction.Chart.based,
  SHIGURE.AffineReduction.Chart.based_restrict,
  SHIGURE.AffineReduction.Chart.based_kernel,
  SHIGURE.AffineReduction.Core.Source.fixed_value,
  SHIGURE.AffineReduction.Core.Source.fixedPoints,
  SHIGURE.AffineReduction.Test.PointChart.Space,
  SHIGURE.AffineReduction.Test.PointChart.possible,
  SHIGURE.AffineReduction.Test.PointChart.obstructed,
  SHIGURE.AffineReduction.Core.Source.fixed_zero_iff,
  SHIGURE.AffineReduction.Core.Source.fixedTorsor,
  SHIGURE.AffineReduction.Core.Source.fixedTorsor_vadd_apply,
  SHIGURE.AffineReduction.Test.FrameChart.moves,
  SHIGURE.AffineReduction.Test.FrameChart.no_torsor,
  SHIGURE.AffineReduction.Core.Constants.specialize,
  SHIGURE.AffineReduction.Core.Constants.specializes,
  SHIGURE.AffineReduction.Core.Constants.mapExtensions,
  SHIGURE.AffineReduction.Core.Constants.mapModels,
  SHIGURE.AffineReduction.Core.Constants.Comparison.original_data,
  SHIGURE.AffineReduction.Core.Constants.Comparison.reference,
  SHIGURE.AffineReduction.Core.Constants.Comparison.original,
  SHIGURE.AffineReduction.Core.Constants.Comparison.zero_iff,
  SHIGURE.AffineReduction.Core.Constants.mapModels_iff,
  SHIGURE.AffineReduction.Core.Constants.natural,
  SHIGURE.AffineReduction.Core.Constants.strictFiber,
  SHIGURE.AffineReduction.Core.Constants.Comparison.toActual,
  SHIGURE.AffineReduction.Core.Constants.Comparison.fromActual
]

end SHIGURE.AxiomAudit.Part4ChartFiber

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ChartFiber
