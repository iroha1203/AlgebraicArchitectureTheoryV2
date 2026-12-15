import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.HomologicalFoundations.HenselComparison
import Formal.SHIGURE.Part4.HomologicalFoundations.HenselDifference
import Formal.SHIGURE.Part4.HomologicalFoundations.HenselExamples
import Formal.SHIGURE.Part4.HomologicalFoundations.HenselSystems
import Formal.SHIGURE.Part4.HomologicalFoundations.NewtonIteration
import Formal.SHIGURE.Part4.HomologicalFoundations.NewtonLimit

/-! # Kernel audit for Lemma C.12 and Newton convergence -/

namespace SHIGURE.AxiomAudit.Part4Hensel

/-- The C.12 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.SimpleRoot.eval_aeval_X,
  SHIGURE.SimpleRoot.pderiv_aeval_X,
  SHIGURE.SimpleRoot.Hensel.exists_isRoot,
  SHIGURE.SimpleRoot.Hensel.henselianLocalRing,
  SHIGURE.SimpleRoot.difference_row,
  SHIGURE.SimpleRoot.difference_matrix,
  SHIGURE.SimpleRoot.taylor_error,
  SHIGURE.SimpleRoot.unique,
  SHIGURE.SimpleRoot.field_hensel,
  SHIGURE.SimpleRoot.linear_lift,
  SHIGURE.SimpleRoot.singular_distinct,
  SHIGURE.SimpleRoot.not_hensel_at_two,
  SHIGURE.SimpleRoot.exists_nonhensel,
  SHIGURE.SimpleRoot.value,
  SHIGURE.SimpleRoot.jacobian,
  SHIGURE.SimpleRoot.jacobian_apply,
  SHIGURE.SimpleRoot.specialJacobian,
  SHIGURE.SimpleRoot.reduce_jacobian,
  SHIGURE.SimpleRoot.Hensel,
  SHIGURE.SimpleRoot.simple_iff_unit,
  SHIGURE.SimpleRoot.hensel_iff,
  SHIGURE.SimpleRoot.newtonStep,
  SHIGURE.SimpleRoot.newtonStep_sub_mem,
  SHIGURE.SimpleRoot.newtonStep_error,
  SHIGURE.SimpleRoot.newton,
  SHIGURE.SimpleRoot.newton_estimate,
  SHIGURE.SimpleRoot.newton_sub_mem,
  SHIGURE.SimpleRoot.newton_converges,
  SHIGURE.SimpleRoot.newton_root,
  SHIGURE.SimpleRoot.hensel_of_bijective,
  SHIGURE.SimpleRoot.Hensel.existsUnique
]

end SHIGURE.AxiomAudit.Part4Hensel

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Hensel
