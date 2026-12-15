import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.FamilyLiftExamples
import Formal.SHIGURE.Part4.DeformationsObstructions.FamilyLiftFiber
import Formal.SHIGURE.Part4.DeformationsObstructions.FamilyLiftMoving
import Formal.SHIGURE.Part4.DeformationsObstructions.FamilyLiftNatural
import Formal.SHIGURE.Part4.DeformationsObstructions.FamilyLiftObstruction
import Formal.SHIGURE.Part4.DeformationsObstructions.FamilyLiftRealization
import Formal.SHIGURE.Part4.DeformationsObstructions.FamilyLiftTorsor

/-! # Kernel audit for lifts of realizations and changes in Theorem 12.2 -/

namespace SHIGURE.AxiomAudit.Part4FamilyLift

/-- The Theorem 12.2 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.FamilyLift.diagram_test,
  SHIGURE.FamilyLift.diagram_pair,
  SHIGURE.FamilyLift.Points,
  SHIGURE.FamilyLift.Solutions,
  SHIGURE.FamilyLift.reduction,
  SHIGURE.FamilyLift.compare,
  SHIGURE.FamilyLift.compare_val,
  SHIGURE.FamilyLift.compare_symm_val,
  SHIGURE.FamilyLift.movingLifts,
  SHIGURE.FamilyLift.movingMap,
  SHIGURE.FamilyLift.movingNatural,
  SHIGURE.FamilyLift.movingMatrix,
  SHIGURE.FamilyLift.movingZero,
  SHIGURE.FamilyLift.mapPoint,
  SHIGURE.FamilyLift.triangle,
  SHIGURE.FamilyLift.mapSolution,
  SHIGURE.FamilyLift.natural,
  SHIGURE.FamilyLift.symm_natural,
  SHIGURE.FamilyLift.obstruction,
  SHIGURE.FamilyLift.zero_iff,
  SHIGURE.FamilyLift.realLifts,
  SHIGURE.FamilyLift.realLifts_symm_coordinates,
  SHIGURE.FamilyLift.realLifts_reduce,
  SHIGURE.FamilyLift.realNatural,
  SHIGURE.FamilyLift.realZero,
  SHIGURE.FamilyLift.realTensor,
  SHIGURE.FamilyLift.extension,
  SHIGURE.FamilyLift.action,
  SHIGURE.FamilyLift.action_apply
]

end SHIGURE.AxiomAudit.Part4FamilyLift

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4FamilyLift
