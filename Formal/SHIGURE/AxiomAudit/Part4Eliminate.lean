import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.EliminateActual
import Formal.SHIGURE.Part4.Ariadne.EliminateBasis
import Formal.SHIGURE.Part4.Ariadne.EliminateData
import Formal.SHIGURE.Part4.Ariadne.EliminateExample
import Formal.SHIGURE.Part4.Ariadne.EliminateImage
import Formal.SHIGURE.Part4.Ariadne.EliminateLoop
import Formal.SHIGURE.Part4.Ariadne.EliminatePivot
import Formal.SHIGURE.Part4.Ariadne.EliminateRows
import Formal.SHIGURE.Part4.Ariadne.EliminateSearch
import Formal.SHIGURE.Part4.Ariadne.EliminateSection
import Formal.SHIGURE.Part4.Ariadne.EliminateTest

/-! # Kernel audit for finite elimination in Theorem 11.7 -/

namespace SHIGURE.AxiomAudit.Part4Eliminate

/-- The Section 11.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Eliminate.chart,
  SHIGURE.Ariadne.Eliminate.public_iff,
  SHIGURE.Ariadne.Eliminate.spans,
  SHIGURE.Ariadne.Eliminate.separates,
  SHIGURE.Ariadne.Eliminate.fromBases,
  SHIGURE.Ariadne.Eliminate.equality,
  SHIGURE.Ariadne.Eliminate.residual,
  SHIGURE.Ariadne.Eliminate.errorRow,
  SHIGURE.Ariadne.Eliminate.pivot,
  SHIGURE.Ariadne.Eliminate.pick,
  SHIGURE.Ariadne.Eliminate.advance,
  SHIGURE.Ariadne.Eliminate.solve,
  SHIGURE.Ariadne.Eliminate.unit_pivot,
  SHIGURE.Ariadne.Eliminate.zero_column,
  SHIGURE.Ariadne.Eliminate.zero_inconsistent,
  SHIGURE.Ariadne.Eliminate.inImage,
  SHIGURE.Ariadne.Eliminate.inImage_iff,
  SHIGURE.Ariadne.Eliminate.image_generators,
  SHIGURE.Ariadne.Eliminate.kernel_generators,
  SHIGURE.Ariadne.ReferenceExample.loop_elimination,
  SHIGURE.Ariadne.Eliminate.pivot_solves,
  SHIGURE.Ariadne.Eliminate.pivot_preserves,
  SHIGURE.Ariadne.Eliminate.advance_solves,
  SHIGURE.Ariadne.Eliminate.advance_preserves,
  SHIGURE.Ariadne.Eliminate.preserve_suffix,
  SHIGURE.Ariadne.Eliminate.solve_rows,
  SHIGURE.Ariadne.Eliminate.pick_none,
  SHIGURE.Ariadne.Eliminate.pick_some,
  SHIGURE.Ariadne.Eliminate.generalized,
  SHIGURE.Ariadne.Eliminate.sectionMap,
  SHIGURE.Ariadne.Eliminate.image_iff,
  SHIGURE.Ariadne.Eliminate.kernel,
  SHIGURE.Ariadne.Eliminate.image_idempotent,
  SHIGURE.Ariadne.Eliminate.residual_idempotent,
  SHIGURE.Ariadne.Eliminate.rectangular,
  SHIGURE.Ariadne.Eliminate.rectangular_image
]

end SHIGURE.AxiomAudit.Part4Eliminate

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Eliminate
