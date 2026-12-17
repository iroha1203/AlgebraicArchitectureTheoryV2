import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartDerivation
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartDescend
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartExtMap
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartExtRead
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartExtShift
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartExtValue
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartExtZero
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartShiftedExt
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartShiftedTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartShiftedZero

/-! # Kernel audit for the cotangent obstruction in the affine deformation complex -/

namespace SHIGURE.AxiomAudit.Part4ChartCotangent

/-- The Section 12.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.AffineReduction.Core.Constants.Comparison.coboundary,
  SHIGURE.AffineReduction.Core.Constants.Comparison.descend,
  SHIGURE.AffineReduction.Core.Constants.Comparison.descend_apply,
  SHIGURE.AffineReduction.Core.Constants.Comparison.extMap,
  SHIGURE.AffineReduction.Relation.read_specified,
  SHIGURE.AffineReduction.Core.Constants.Comparison.ext_shift,
  SHIGURE.AffineReduction.Core.Constants.Comparison.ext_value,
  SHIGURE.AffineReduction.Core.Constants.Comparison.detected,
  SHIGURE.AffineReduction.Core.Source.fixed_class,
  SHIGURE.AffineReduction.Test.ShiftedChart.obstructionAt,
  SHIGURE.AffineReduction.Test.ShiftedChart.unobstructed,
  SHIGURE.AffineReduction.Test.ShiftedChart.obstructed,
  SHIGURE.AffineReduction.Core.Source.fixed_detected
]

end SHIGURE.AxiomAudit.Part4ChartCotangent

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ChartCotangent
