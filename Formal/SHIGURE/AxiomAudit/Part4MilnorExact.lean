import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorDescent
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorExact
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorExactTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorFirst
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorLeft
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorMiddle
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorProductDifferential
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorProjection
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorRight
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorSecond

/-! # Kernel audit for the exact sequence of the total complex in Theorem 13.5 -/

namespace SHIGURE.AxiomAudit.Part4MilnorExact

/-- The Theorem 13.5 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Milnor.second_ker,
  SHIGURE.Milnor.connecting,
  SHIGURE.Milnor.connecting_project,
  SHIGURE.Milnor.exact_connecting,
  SHIGURE.Milnor.left_mk,
  SHIGURE.Milnor.exact_total,
  SHIGURE.Milnor.sequence,
  SHIGURE.Milnor.short_exact,
  SHIGURE.Milnor.Test.visible,
  SHIGURE.Milnor.Test.detected,
  SHIGURE.Milnor.exact_shift,
  SHIGURE.Milnor.liftClasses,
  SHIGURE.Milnor.lift_zero,
  SHIGURE.Milnor.left,
  SHIGURE.Milnor.left_injective,
  SHIGURE.Milnor.residual,
  SHIGURE.Milnor.exact_middle,
  SHIGURE.Milnor.product_d,
  SHIGURE.Milnor.product_closed,
  SHIGURE.Milnor.product_eq,
  SHIGURE.Milnor.first,
  SHIGURE.Milnor.first_connecting,
  SHIGURE.Milnor.fst_closed,
  SHIGURE.Milnor.shift_first,
  SHIGURE.Milnor.right,
  SHIGURE.Milnor.right_apply,
  SHIGURE.Milnor.right_surjective,
  SHIGURE.Milnor.right_zero,
  SHIGURE.Milnor.insertSecond,
  SHIGURE.Milnor.second_zero
]

end SHIGURE.AxiomAudit.Part4MilnorExact

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4MilnorExact
