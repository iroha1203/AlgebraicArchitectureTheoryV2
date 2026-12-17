import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.LoopFixedArrows
import Formal.SHIGURE.Part4.Ariadne.LoopFixedData
import Formal.SHIGURE.Part4.Ariadne.LoopFixedFailure
import Formal.SHIGURE.Part4.Ariadne.LoopFixedTable

/-! # Kernel audit for the pinned vertex in Example 11.17 -/

namespace SHIGURE.AxiomAudit.Part4LoopFixed

/-- The Section 11.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.DoubleLoop.pinned_unique,
  SHIGURE.Ariadne.DoubleLoop.pinned_eq,
  SHIGURE.Ariadne.DoubleLoop.pinnedAut,
  SHIGURE.Ariadne.DoubleLoop.pinnedClasses,
  SHIGURE.Ariadne.DoubleLoop.pinned,
  SHIGURE.Ariadne.DoubleLoop.pinnedLayout,
  SHIGURE.Ariadne.DoubleLoop.new_fixed,
  SHIGURE.Ariadne.DoubleLoop.Pinned,
  SHIGURE.Ariadne.DoubleLoop.sameObjects,
  SHIGURE.Ariadne.DoubleLoop.same_operations,
  SHIGURE.Ariadne.DoubleLoop.no_equivalence,
  SHIGURE.Ariadne.DoubleLoop.counts,
  SHIGURE.Ariadne.DoubleLoop.row,
  SHIGURE.Ariadne.DoubleLoop.pinned_counts,
  SHIGURE.Ariadne.DoubleLoop.loop_table
]

end SHIGURE.AxiomAudit.Part4LoopFixed

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4LoopFixed
