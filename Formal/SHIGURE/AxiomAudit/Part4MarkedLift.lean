import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.MarkedLiftExamples
import Formal.SHIGURE.Part4.DeformationsObstructions.MarkedLiftFiber
import Formal.SHIGURE.Part4.DeformationsObstructions.MarkedLiftInverse
import Formal.SHIGURE.Part4.DeformationsObstructions.MarkedLiftNatural
import Formal.SHIGURE.Part4.DeformationsObstructions.MarkedLiftObstruction
import Formal.SHIGURE.Part4.DeformationsObstructions.MarkedLiftQuadratic
import Formal.SHIGURE.Part4.DeformationsObstructions.MarkedLiftTorsor
import Formal.SHIGURE.Part4.DeformationsObstructions.MarkedLiftTransport

/-! # Kernel audit for the marked lifting criterion of Theorem 12.2 -/

namespace SHIGURE.AxiomAudit.Part4MarkedLift

/-- The Theorem 12.2 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.MarkedLift.withTwo,
  SHIGURE.MarkedLift.withTwoSolution,
  SHIGURE.MarkedLift.withTwo_empty,
  SHIGURE.MarkedLift.surjective_modTwo,
  SHIGURE.MarkedLift.contrast,
  SHIGURE.MarkedLift.point,
  SHIGURE.MarkedLift.Solutions,
  SHIGURE.MarkedLift.Points,
  SHIGURE.MarkedLift.recover,
  SHIGURE.MarkedLift.reduction_iff,
  SHIGURE.MarkedLift.lifts,
  SHIGURE.MarkedLift.extensionPoints,
  SHIGURE.MarkedLift.quotient_inverse_mul,
  SHIGURE.MarkedLift.inverse_mul_iff,
  SHIGURE.MarkedLift.lifts_unitInverse,
  SHIGURE.MarkedLift.reduce_unitInverse,
  SHIGURE.MarkedLift.reduce_inverse_variable,
  SHIGURE.MarkedLift.mapPoints,
  SHIGURE.MarkedLift.coefficient_obj_comp,
  SHIGURE.MarkedLift.mapSolutions,
  SHIGURE.MarkedLift.lifts_natural,
  SHIGURE.MarkedLift.lifts_symm_natural,
  SHIGURE.MarkedLift.algebra,
  SHIGURE.MarkedLift.obstruction,
  SHIGURE.MarkedLift.obstruction_zero_iff,
  SHIGURE.MarkedLift.quadratic_contrast,
  SHIGURE.MarkedLift.fromExtension,
  SHIGURE.MarkedLift.solutionTorsor,
  SHIGURE.MarkedLift.solutionTorsor_apply,
  SHIGURE.MarkedLift.solutionTorsor_sub,
  SHIGURE.MarkedLift.transport,
  SHIGURE.MarkedLift.transport_vadd
]

end SHIGURE.AxiomAudit.Part4MarkedLift

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4MarkedLift
