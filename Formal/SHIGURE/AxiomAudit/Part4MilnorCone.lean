import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorCone
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorConeCriterion
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorConeTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorDoublingTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorNotHit

/-! # Kernel audit for the comparison cone of Theorem 13.5 -/

namespace SHIGURE.AxiomAudit.Part4MilnorCone

/-- The Theorem 13.5 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Milnor.cone_iff,
  SHIGURE.Milnor.obstruction,
  SHIGURE.Milnor.cone_exact,
  SHIGURE.Milnor.Test.not_hit,
  SHIGURE.Milnor.Test.not_quasi,
  SHIGURE.Milnor.Test.cone_nonzero,
  SHIGURE.Milnor.Test.twice,
  SHIGURE.Milnor.Test.misses_one,
  SHIGURE.Milnor.Test.twice_zero,
  SHIGURE.Milnor.Test.alternatingPair,
  SHIGURE.Milnor.second_image,
  SHIGURE.Milnor.second_required
]

end SHIGURE.AxiomAudit.Part4MilnorCone

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4MilnorCone
