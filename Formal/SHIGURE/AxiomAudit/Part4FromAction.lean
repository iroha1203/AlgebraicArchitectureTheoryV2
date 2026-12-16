import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.FromActionData
import Formal.SHIGURE.Part4.Ariadne.FromActionEquivalence
import Formal.SHIGURE.Part4.Ariadne.FromActionExample
import Formal.SHIGURE.Part4.Ariadne.FromActionForget
import Formal.SHIGURE.Part4.Ariadne.FromActionSolution
import Formal.SHIGURE.Part4.Ariadne.FromActionTest

/-! # Kernel audit for the conditional change family of Proposition 11.5a -/

namespace SHIGURE.AxiomAudit.Part4FromAction

/-- The Section 11.2 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.ActionRule.Models,
  SHIGURE.Ariadne.ActionRule.basePoint,
  SHIGURE.Ariadne.ActionRule.changes,
  SHIGURE.Ariadne.ActionRule.endpoint,
  SHIGURE.Ariadne.ActionRule.evaluation,
  SHIGURE.Ariadne.ActionRule.Family,
  SHIGURE.Ariadne.ActionRule.includeRecord,
  SHIGURE.Ariadne.ActionRule.toRepairs,
  SHIGURE.Ariadne.ActionRule.strictRecovery,
  SHIGURE.Ariadne.ActionRule.recordedRecovery,
  SHIGURE.Ariadne.ActionRule.toRepairs_op,
  SHIGURE.Ariadne.ActionRule.toRepairs_app,
  SHIGURE.Ariadne.ActionRule.recover_app,
  SHIGURE.Ariadne.ReferenceExample.identityChange,
  SHIGURE.Ariadne.ReferenceExample.identity_state,
  SHIGURE.Ariadne.ReferenceExample.coordinate_kept,
  SHIGURE.Ariadne.ReferenceExample.impossible_state,
  SHIGURE.Ariadne.ActionRule.fixed_source,
  SHIGURE.Ariadne.ActionRule.value,
  SHIGURE.Ariadne.ActionRule.family_ext,
  SHIGURE.Ariadne.ActionRule.liftComparison,
  SHIGURE.Ariadne.ActionRule.familyHomEquiv,
  SHIGURE.Ariadne.ActionRule.forgetWitnesses,
  SHIGURE.Ariadne.ActionRule.forgetWitnesses_isEquivalence,
  SHIGURE.Ariadne.ActionRule.solveHomEquiv,
  SHIGURE.Ariadne.ActionRule.solve,
  SHIGURE.Ariadne.ActionRule.solve_obj_op,
  SHIGURE.Ariadne.ActionRule.solve_map_app,
  SHIGURE.Ariadne.ActionRule.affineRecord,
  SHIGURE.Ariadne.ActionRule.solve_affineRecord,
  SHIGURE.Ariadne.ActionRule.solve_isEquivalence,
  SHIGURE.Ariadne.ReferenceExample.familyShift,
  SHIGURE.Ariadne.ReferenceExample.shift_recovered,
  SHIGURE.Ariadne.ReferenceExample.shift_visible
]

end SHIGURE.AxiomAudit.Part4FromAction

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4FromAction
