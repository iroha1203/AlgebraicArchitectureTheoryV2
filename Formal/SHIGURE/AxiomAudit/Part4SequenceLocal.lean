import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceAction
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceAway
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceCover
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceCoverTest
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceData
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceDenominator
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceDyadic
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceNatural
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceOverlap
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceOverlapTest
import Formal.SHIGURE.Part4.DeformationsObstructions.SequencePeriodic
import Formal.SHIGURE.Part4.DeformationsObstructions.SequencePoints
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceTest
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceUnits

/-! # Kernel audit for the local solutions of Example 12.8 -/

namespace SHIGURE.AxiomAudit.Part4SequenceLocal

/-- The Section 12.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Alternating.shift,
  SHIGURE.Alternating.shift_apply,
  SHIGURE.Alternating.action,
  SHIGURE.Alternating.gap,
  SHIGURE.Alternating.gap_apply,
  SHIGURE.Alternating.shift_gap,
  SHIGURE.Alternating.gap_shift,
  SHIGURE.Alternating.shift_bijective,
  SHIGURE.Alternating.torsor,
  SHIGURE.Alternating.denominators,
  SHIGURE.Alternating.away,
  SHIGURE.Alternating.localization,
  SHIGURE.Alternating.mem_away,
  SHIGURE.Alternating.domain,
  SHIGURE.Alternating.covers,
  SHIGURE.Alternating.meet,
  SHIGURE.Alternating.Test.shared,
  SHIGURE.Alternating.Test.excluded,
  SHIGURE.Alternating.input,
  SHIGURE.Alternating.diff,
  SHIGURE.Alternating.Lifts,
  SHIGURE.Alternating.Group,
  SHIGURE.Alternating.solution,
  SHIGURE.Alternating.arrows,
  SHIGURE.Alternating.clear,
  SHIGURE.Alternating.inclusion,
  SHIGURE.Alternating.cut,
  SHIGURE.Alternating.cut_val,
  SHIGURE.Alternating.forward,
  SHIGURE.Alternating.forward_diff,
  SHIGURE.Alternating.first,
  SHIGURE.Alternating.first_zero,
  SHIGURE.Alternating.even,
  SHIGURE.Alternating.odd,
  SHIGURE.Alternating.diff_apply,
  SHIGURE.Alternating.map_input,
  SHIGURE.Alternating.map_diff,
  SHIGURE.Alternating.restrict,
  SHIGURE.Alternating.linear,
  SHIGURE.Alternating.firstArrow,
  SHIGURE.Alternating.secondArrow,
  SHIGURE.Alternating.fromTwo,
  SHIGURE.Alternating.fromThree,
  SHIGURE.Alternating.difference,
  SHIGURE.Alternating.initial,
  SHIGURE.Alternating.value,
  SHIGURE.Alternating.Test.on_overlap,
  SHIGURE.Alternating.Test.wrong_sign,
  SHIGURE.Alternating.periodic,
  SHIGURE.Alternating.periodic_diff,
  SHIGURE.Alternating.second,
  SHIGURE.Alternating.second_zero,
  SHIGURE.Alternating.point,
  SHIGURE.Alternating.at_two,
  SHIGURE.Alternating.at_three,
  SHIGURE.Alternating.at_five,
  SHIGURE.Alternating.Test.binary,
  SHIGURE.Alternating.Test.binaryArrow,
  SHIGURE.Alternating.Test.zero_fails,
  SHIGURE.Alternating.reciprocal,
  SHIGURE.Alternating.cancel,
  SHIGURE.Alternating.two_unit,
  SHIGURE.Alternating.three_unit
]

end SHIGURE.AxiomAudit.Part4SequenceLocal

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SequenceLocal
