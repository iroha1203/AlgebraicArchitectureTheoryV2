import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartConormalCycle
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartDisplacement
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartLiftTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartPresent
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartPresentationLift
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartPrimitive
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartPrimitiveTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartTensorValue

/-! # Kernel audit for ambient lifts and representatives of the affine residual -/

namespace SHIGURE.AxiomAudit.Part4ChartPresentation

/-- The Section 12.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.AffineReduction.Core.Constants.conormal,
  SHIGURE.AffineReduction.Core.Constants.conormal_value,
  SHIGURE.AffineReduction.Core.Constants.Comparison.edgesOver,
  SHIGURE.AffineReduction.Core.Constants.Comparison.displacement,
  SHIGURE.AffineReduction.Core.Constants.Comparison.displaced,
  SHIGURE.AffineReduction.Test.AmbientTest.ambient_only,
  SHIGURE.AffineReduction.Core.Constants.Comparison.ambientEquiv_atFamily,
  SHIGURE.AffineReduction.Core.Constants.Comparison.point,
  SHIGURE.AffineReduction.Core.Constants.Comparison.over_point,
  SHIGURE.AffineReduction.Core.Constants.Comparison.reference_over,
  SHIGURE.AffineReduction.Core.Constants.Comparison.projection_eq,
  SHIGURE.AffineReduction.Core.Constants.Comparison.presentationLift,
  SHIGURE.AffineReduction.Core.Constants.Comparison.lift_over,
  SHIGURE.AffineReduction.Core.Constants.Comparison.translated,
  SHIGURE.AffineReduction.Core.Constants.Comparison.primitive,
  SHIGURE.AffineReduction.Test.AmbientTest.conormal_detects,
  SHIGURE.AffineReduction.insert_value
]

end SHIGURE.AxiomAudit.Part4ChartPresentation

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ChartPresentation
