import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.PathPullArrows
import Formal.SHIGURE.Part4.Ariadne.PathPullData
import Formal.SHIGURE.Part4.Ariadne.PathPullDiscrete
import Formal.SHIGURE.Part4.Ariadne.PathPullFailure

/-! # Kernel audit for the ordinary homotopy pullback of Example 11.15 -/

namespace SHIGURE.AxiomAudit.Part4PathPull

/-- The Section 11.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.TwoStep.seam_arrow,
  SHIGURE.Ariadne.TwoStep.ordinary_thin,
  SHIGURE.Ariadne.TwoStep.distinct_crossings,
  SHIGURE.Ariadne.TwoStep.ordinary_card,
  SHIGURE.Ariadne.TwoStep.Ordinary,
  SHIGURE.Ariadne.TwoStep.seam,
  SHIGURE.Ariadne.TwoStep.crossing,
  SHIGURE.Ariadne.TwoStep.seam_crossing,
  SHIGURE.Ariadne.TwoStep.seam_injective,
  SHIGURE.Ariadne.TwoStep.seamEquiv,
  SHIGURE.Ariadne.TwoStep.readSeam,
  SHIGURE.Ariadne.TwoStep.putSeam,
  SHIGURE.Ariadne.TwoStep.ordinaryEquivalence,
  SHIGURE.Ariadne.TwoStep.emptyUnique,
  SHIGURE.Ariadne.TwoStep.discrepancy,
  SHIGURE.Ariadne.TwoStep.no_equivalence
]

end SHIGURE.AxiomAudit.Part4PathPull

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4PathPull
