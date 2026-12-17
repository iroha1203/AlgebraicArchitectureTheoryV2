import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.ParallelAbsoluteImage
import Formal.SHIGURE.Part4.Ariadne.ParallelAbsoluteZero

/-! # Kernel audit for absolute cohomology in Example 11.18 -/

namespace SHIGURE.AxiomAudit.Part4ParallelAbsolute

/-- The Section 11.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.ParallelEdges.backsolve,
  SHIGURE.Ariadne.ParallelEdges.backsolve_read,
  SHIGURE.Ariadne.ParallelEdges.released_onto,
  SHIGURE.Ariadne.ParallelEdges.absolute_zero,
  SHIGURE.Ariadne.ParallelEdges.fixed_matters
]

end SHIGURE.AxiomAudit.Part4ParallelAbsolute

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ParallelAbsolute
