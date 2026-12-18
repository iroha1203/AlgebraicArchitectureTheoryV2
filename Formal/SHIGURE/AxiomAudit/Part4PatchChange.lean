import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchBaseChange
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchBaseTest
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchOpenChange
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchPrimeTest
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchRelative
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchRelativeTest
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchTransport

/-! # Kernel audit for the base change and examples of Theorem 12.21 -/

namespace SHIGURE.AxiomAudit.Part4PatchChange

/-- The Theorem 12.21 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.SmoothPatch.after,
  SHIGURE.SmoothPatch.base_change,
  SHIGURE.SmoothPatch.Test.identity_lift,
  SHIGURE.SmoothPatch.Test.direction,
  SHIGURE.SmoothPatch.Test.no_series,
  SHIGURE.SmoothPatch.preimage,
  SHIGURE.SmoothPatch.open_change,
  SHIGURE.SmoothPatch.Test.kernel_square,
  SHIGURE.SmoothPatch.Test.no_section,
  SHIGURE.SmoothPatch.relative_finite,
  SHIGURE.SmoothPatch.relative_ideal,
  SHIGURE.SmoothPatch.relative_open,
  SHIGURE.SmoothPatch.Test.mod_two,
  SHIGURE.SmoothPatch.transport
]

end SHIGURE.AxiomAudit.Part4PatchChange

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4PatchChange
