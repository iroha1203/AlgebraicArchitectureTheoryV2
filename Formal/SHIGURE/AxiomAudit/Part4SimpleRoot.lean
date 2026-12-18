import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartComplete
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartDifference
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartLift
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartLocal
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartMinorReduction
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartNewton
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartSimpleTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartTest

/-! # Kernel audit for simple roots in Theorem 12.21 -/

namespace SHIGURE.AxiomAudit.Part4SimpleRoot

/-- The Theorem 12.21 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.SimpleRoot.complete_lift,
  SHIGURE.SimpleRoot.pull_difference,
  SHIGURE.SimpleRoot.lift_of_near,
  SHIGURE.SimpleRoot.local_lift,
  SHIGURE.SimpleRoot.reducedMatrix,
  SHIGURE.SimpleRoot.reducedMatrix_apply,
  SHIGURE.SimpleRoot.reduce_det,
  SHIGURE.SimpleRoot.reduces,
  SHIGURE.SimpleRoot.improve,
  SHIGURE.SimpleRoot.nilpotent_lift,
  SHIGURE.SimpleRoot.ChartTest.two_lifts,
  SHIGURE.SimpleRoot.ChartTest.simple_lifts,
  SHIGURE.SimpleRoot.ChartTest.complete_simple_lifts,
  SHIGURE.SimpleRoot.ChartTest.singular
]

end SHIGURE.AxiomAudit.Part4SimpleRoot

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SimpleRoot
