import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.ParallelRelativeClass
import Formal.SHIGURE.Part4.Ariadne.ParallelRelativeCycles
import Formal.SHIGURE.Part4.Ariadne.ParallelRelativeDiagonal
import Formal.SHIGURE.Part4.Ariadne.ParallelRelativeProjection

/-! # Kernel audit for the relative class of Example 11.18 -/

namespace SHIGURE.AxiomAudit.Part4ParallelRelative

/-- The Section 11.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.ParallelEdges.relativeLine,
  SHIGURE.Ariadne.ParallelEdges.relative_read,
  SHIGURE.Ariadne.ParallelEdges.relative_obstruction,
  SHIGURE.Ariadne.ParallelEdges.obstruction_zero,
  SHIGURE.Ariadne.ParallelEdges.entry,
  SHIGURE.Ariadne.ParallelEdges.entry_ext,
  SHIGURE.Ariadne.ParallelEdges.closed_two,
  SHIGURE.Ariadne.ParallelEdges.projectTwo,
  SHIGURE.Ariadne.ParallelEdges.projectTwo_onto,
  SHIGURE.Ariadne.ParallelEdges.projectTwo_zero_iff,
  SHIGURE.Ariadne.ParallelEdges.difference,
  SHIGURE.Ariadne.ParallelEdges.same_kernel,
  SHIGURE.Ariadne.ParallelEdges.firstOnly,
  SHIGURE.Ariadne.ParallelEdges.difference_first,
  SHIGURE.Ariadne.ParallelEdges.class_surjective,
  SHIGURE.Ariadne.ParallelEdges.classMap,
  SHIGURE.Ariadne.ParallelEdges.classMap_surjective
]

end SHIGURE.AxiomAudit.Part4ParallelRelative

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ParallelRelative
