import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionConditions
import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionCone
import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionFinite
import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionNative
import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionNativeTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionParallelTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionRealize
import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionRules
import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionRulesTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionSteps
import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionTower
import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionTowerTest

/-! # Kernel audit for existence and reconstruction in Theorem 13.3 -/

namespace SHIGURE.AxiomAudit.Part4SolutionTower

/-- The Theorem 13.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Solutions.Edge,
  SHIGURE.Solutions.condition,
  SHIGURE.Solutions.conditions_iff,
  SHIGURE.Solutions.sections_eq,
  SHIGURE.Solutions.finite_intersection,
  SHIGURE.Solutions.closed,
  SHIGURE.Solutions.compatible,
  SHIGURE.Solutions.nonempty_limit,
  SHIGURE.Solutions.Readings,
  SHIGURE.Solutions.Readings.cone,
  SHIGURE.Solutions.Readings.leg_eq,
  SHIGURE.Solutions.Test.singletons,
  SHIGURE.Solutions.Test.reducts,
  SHIGURE.Solutions.Test.realization_iff_id,
  SHIGURE.Solutions.Test.recovered_collapse,
  SHIGURE.Solutions.Test.conflict,
  SHIGURE.Solutions.Test.levels,
  SHIGURE.Solutions.Test.impossible,
  SHIGURE.Solutions.Test.not_cofiltered,
  SHIGURE.Solutions.Readings.global,
  SHIGURE.Solutions.Readings.global_at,
  SHIGURE.Solutions.Readings.only,
  SHIGURE.Solutions.cofiltered,
  SHIGURE.Solutions.Readings.realization,
  SHIGURE.Solutions.satisfies,
  SHIGURE.Solutions.Readings.valid,
  SHIGURE.Solutions.Readings.exists_solution,
  SHIGURE.Solutions.Test.objects,
  SHIGURE.Solutions.Test.relaxed,
  SHIGURE.Solutions.Test.contrast,
  SHIGURE.Solutions.step,
  SHIGURE.Solutions.choose_chain,
  SHIGURE.Solutions.descend,
  SHIGURE.Solutions.tower_section,
  SHIGURE.Solutions.tower_onto,
  SHIGURE.Solutions.tower_nonempty,
  SHIGURE.Solutions.Test.repeatMap,
  SHIGURE.Solutions.Test.repeated,
  SHIGURE.Solutions.Test.constant_bits,
  SHIGURE.Solutions.Test.infinite_onto,
  SHIGURE.Solutions.Test.successor
]

end SHIGURE.AxiomAudit.Part4SolutionTower

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SolutionTower
