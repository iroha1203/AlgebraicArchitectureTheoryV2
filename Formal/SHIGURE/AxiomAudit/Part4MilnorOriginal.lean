import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorRestriction
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorSequence
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorSequenceTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorShort
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorTransport
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorVanishing

/-! # Kernel audit for the original complex in Theorem 13.5 -/

namespace SHIGURE.AxiomAudit.Part4MilnorOriginal

/-- The Theorem 13.5 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Milnor.toTotal_coordinate,
  SHIGURE.Milnor.restriction_apply,
  SHIGURE.Milnor.milnor,
  SHIGURE.Milnor.milnor_exact,
  SHIGURE.Milnor.milnor_apply,
  SHIGURE.Milnor.Test.constant_recovers,
  SHIGURE.Milnor.Test.constant_exact,
  SHIGURE.Milnor.Test.constant_vanishes,
  SHIGURE.Milnor.originalSequence,
  SHIGURE.Milnor.short_original,
  SHIGURE.Milnor.identify,
  SHIGURE.Milnor.includeClass,
  SHIGURE.Milnor.restrictClass,
  SHIGURE.Milnor.exact_original,
  SHIGURE.Milnor.vanishes,
  SHIGURE.Milnor.detected_iff,
  SHIGURE.Milnor.detected
]

end SHIGURE.AxiomAudit.Part4MilnorOriginal

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4MilnorOriginal
