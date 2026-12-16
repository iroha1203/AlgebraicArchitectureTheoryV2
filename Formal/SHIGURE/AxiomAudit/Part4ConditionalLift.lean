import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.ConditionalLiftAbsolute
import Formal.SHIGURE.Part4.DeformationsObstructions.ConditionalLiftComponents
import Formal.SHIGURE.Part4.DeformationsObstructions.ConditionalLiftCoordinate
import Formal.SHIGURE.Part4.DeformationsObstructions.ConditionalLiftCriterion
import Formal.SHIGURE.Part4.DeformationsObstructions.ConditionalLiftEndpoint
import Formal.SHIGURE.Part4.DeformationsObstructions.ConditionalLiftExamples
import Formal.SHIGURE.Part4.DeformationsObstructions.ConditionalLiftMarkedTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ConditionalLiftNatural
import Formal.SHIGURE.Part4.DeformationsObstructions.ConditionalLiftPoints
import Formal.SHIGURE.Part4.DeformationsObstructions.ConditionalLiftSigma
import Formal.SHIGURE.Part4.DeformationsObstructions.ConditionalLiftValue

/-! # Kernel audit for the conditional chart of Corollary 8.9 in Theorem 12.2 -/

namespace SHIGURE.AxiomAudit.Part4ConditionalLift

/-- The Theorem 12.2 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.ConditionalLift.Total,
  SHIGURE.ConditionalLift.total_ext,
  SHIGURE.ConditionalLift.push,
  SHIGURE.ConditionalLift.read,
  SHIGURE.ConditionalLift.write,
  SHIGURE.ConditionalLift.absolute,
  SHIGURE.ConditionalLift.absolute_natural,
  SHIGURE.ConditionalLift.mapComponent,
  SHIGURE.ConditionalLift.componentFiber,
  SHIGURE.ConditionalLift.coordinates,
  SHIGURE.ConditionalLift.coordinates_injective,
  SHIGURE.ConditionalLift.coordinates_represented,
  SHIGURE.ConditionalLift.coordinates_natural,
  SHIGURE.ConditionalLift.Strict,
  SHIGURE.ConditionalLift.totalLifts,
  SHIGURE.ConditionalLift.endpointLifts,
  SHIGURE.ConditionalLift.endpointZero,
  SHIGURE.ConditionalLift.Admissible,
  SHIGURE.ConditionalLift.ComponentPoint,
  SHIGURE.ConditionalLift.componentRead,
  SHIGURE.ConditionalLift.endpoint,
  SHIGURE.ConditionalLift.represented,
  SHIGURE.ConditionalLift.test,
  SHIGURE.ConditionalLift.onePoint,
  SHIGURE.ConditionalLift.noTwo,
  SHIGURE.ConditionalLift.contrast,
  SHIGURE.ConditionalLift.MarkedTest.marked_contrast,
  SHIGURE.ConditionalLift.endpointLifts_val,
  SHIGURE.ConditionalLift.endpointLifts_natural,
  SHIGURE.ConditionalLift.reduce_iff,
  SHIGURE.ConditionalLift.lifts,
  SHIGURE.ConditionalLift.natural,
  SHIGURE.ConditionalLift.zero_iff,
  SHIGURE.ConditionalLift.over,
  SHIGURE.ConditionalLift.sameComponent,
  SHIGURE.ConditionalLift.readFiber,
  SHIGURE.ConditionalLift.chartValue_coordinates,
  SHIGURE.ConditionalLift.Strict.reduced_endpoint,
  SHIGURE.ConditionalLift.Strict.reduce_originalValue
]

end SHIGURE.AxiomAudit.Part4ConditionalLift

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ConditionalLift
