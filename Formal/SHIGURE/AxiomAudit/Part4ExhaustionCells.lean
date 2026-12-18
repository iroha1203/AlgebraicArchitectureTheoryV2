import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionCells
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionConstraintTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionCoordinates
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionDegrees
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionGlue
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionIntegerTower
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionRaised
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionRealize
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionRecovery
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionRecoveryTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionStageTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionStages
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionSurjective
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionTransfer

/-! # Kernel audit for closed cell exhaustions in Construction 13.4 -/

namespace SHIGURE.AxiomAudit.Part4ExhaustionCells

/-- The Construction 13.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Exhaustion.step,
  SHIGURE.Exhaustion.step_onto,
  SHIGURE.Exhaustion.Sections,
  SHIGURE.Exhaustion.family,
  SHIGURE.Exhaustion.family_at,
  SHIGURE.Exhaustion.Test.interval,
  SHIGURE.Exhaustion.Test.nested,
  SHIGURE.Exhaustion.Test.groups,
  SHIGURE.Exhaustion.Test.first,
  SHIGURE.Exhaustion.Test.independent,
  SHIGURE.Exhaustion.Test.coupled,
  SHIGURE.Exhaustion.Test.recovered,
  SHIGURE.Exhaustion.coordinates,
  SHIGURE.Exhaustion.coordinates_apply,
  SHIGURE.Exhaustion.regrade_onto,
  SHIGURE.Exhaustion.integers,
  SHIGURE.Exhaustion.integersAdditive,
  SHIGURE.Exhaustion.regrade,
  SHIGURE.Exhaustion.nonnegative,
  SHIGURE.Exhaustion.nonnegative_natural,
  SHIGURE.Exhaustion.absent,
  SHIGURE.Exhaustion.compare,
  SHIGURE.Exhaustion.glue,
  SHIGURE.Exhaustion.bijective,
  SHIGURE.Exhaustion.equivalence,
  SHIGURE.Exhaustion.original,
  SHIGURE.Exhaustion.piece,
  SHIGURE.Exhaustion.project,
  SHIGURE.Exhaustion.transition,
  SHIGURE.Exhaustion.project_transition,
  SHIGURE.Exhaustion.transition_onto,
  SHIGURE.Exhaustion.original_recovers,
  SHIGURE.Exhaustion.Recovers,
  SHIGURE.Exhaustion.raised_onto,
  SHIGURE.Exhaustion.raised,
  SHIGURE.Exhaustion.recovers,
  SHIGURE.Exhaustion.regrade_recovers,
  SHIGURE.Exhaustion.Test.loop_recovers,
  SHIGURE.Exhaustion.Test.below,
  SHIGURE.Exhaustion.Test.hidden,
  SHIGURE.Exhaustion.Test.loopCover,
  SHIGURE.Exhaustion.Test.loopCover_strict,
  SHIGURE.Exhaustion.Test.loopCover_extension,
  SHIGURE.Exhaustion.Cover,
  SHIGURE.Exhaustion.stage,
  SHIGURE.Exhaustion.next,
  SHIGURE.Exhaustion.atStage,
  SHIGURE.Exhaustion.adjacent,
  SHIGURE.Exhaustion.commutes,
  SHIGURE.Exhaustion.onto,
  SHIGURE.Exhaustion.transfer,
  SHIGURE.Exhaustion.transfer_onto
]

end SHIGURE.AxiomAudit.Part4ExhaustionCells

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ExhaustionCells
