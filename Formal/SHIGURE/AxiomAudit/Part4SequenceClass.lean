import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceClass
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceClassTest
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceDivisible
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceHomogeneous
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceIndependent
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceInvert
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceOrder
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceThree

/-! # Kernel audit for the order of the marked element in Example 12.8 -/

namespace SHIGURE.AxiomAudit.Part4SequenceClass

/-- The Section 12.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Alternating.changes,
  SHIGURE.Alternating.Quot,
  SHIGURE.Alternating.project,
  SHIGURE.Alternating.marked,
  SHIGURE.Alternating.project_zero,
  SHIGURE.Alternating.not_dyadic,
  SHIGURE.Alternating.nonzero,
  SHIGURE.Alternating.Test.one_exists,
  SHIGURE.Alternating.Test.one_fails,
  SHIGURE.Alternating.Test.integer_cancels,
  SHIGURE.Alternating.Test.sign_matters,
  SHIGURE.Alternating.vanish_int,
  SHIGURE.Alternating.twice,
  SHIGURE.Alternating.power,
  SHIGURE.Alternating.initialMap,
  SHIGURE.Alternating.second_unique,
  SHIGURE.Alternating.initial_map,
  SHIGURE.Alternating.independent,
  SHIGURE.Alternating.distinct,
  SHIGURE.Alternating.no_integral,
  SHIGURE.Alternating.series,
  SHIGURE.Alternating.series_zero,
  SHIGURE.Alternating.recover,
  SHIGURE.Alternating.atZero,
  SHIGURE.Alternating.dyadic,
  SHIGURE.Alternating.inverse_six,
  SHIGURE.Alternating.six,
  SHIGURE.Alternating.triple,
  SHIGURE.Alternating.killed,
  SHIGURE.Alternating.order,
  SHIGURE.Alternating.vanish_three,
  SHIGURE.Alternating.three_zero,
  SHIGURE.Alternating.three_trivial
]

end SHIGURE.AxiomAudit.Part4SequenceClass

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SequenceClass
