import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.ThirdAction
import Formal.SHIGURE.Part4.Ariadne.ThirdComparison
import Formal.SHIGURE.Part4.Ariadne.ThirdModel
import Formal.SHIGURE.Part4.Ariadne.ThirdShift
import Formal.SHIGURE.Part4.Ariadne.ThirdTower

/-! # Kernel audit for the three-element example of Proposition 11.5a -/

namespace SHIGURE.AxiomAudit.Part4ThirdShift

/-- The Section 11.2 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.ThreeExample.kernel,
  SHIGURE.Ariadne.ThreeExample.action,
  SHIGURE.Ariadne.ThreeExample.reference_action,
  SHIGURE.Ariadne.ThreeExample.action_comp,
  SHIGURE.Ariadne.ThreeExample.action_injective,
  SHIGURE.Ariadne.ThreeExample.displayed_action,
  SHIGURE.Ariadne.ThreeExample.distinct_at_zero,
  SHIGURE.Ariadne.ThreeExample.identification_source,
  SHIGURE.Ariadne.ThreeExample.identification_target,
  SHIGURE.Ariadne.ThreeExample.comparison,
  SHIGURE.Ariadne.ThreeExample.counit_beta,
  SHIGURE.Ariadne.ThreeExample.counit_gamma_source,
  SHIGURE.Ariadne.ThreeExample.counit_gamma_target,
  SHIGURE.Ariadne.ThreeExample.fixed_square_target,
  SHIGURE.Ariadne.ThreeExample.Vertex,
  SHIGURE.Ariadne.ThreeExample.Link,
  SHIGURE.Ariadne.ThreeExample.quiver,
  SHIGURE.Ariadne.ThreeExample.edge,
  SHIGURE.Ariadne.ThreeExample.only_edge,
  SHIGURE.Ariadne.ThreeExample.cells,
  SHIGURE.Ariadne.ThreeExample.finite,
  SHIGURE.Ariadne.ThreeExample.layout,
  SHIGURE.Ariadne.ThreeExample.candidate,
  SHIGURE.Ariadne.ThreeExample.Translations,
  SHIGURE.Ariadne.ThreeExample.forget,
  SHIGURE.Ariadne.ThreeExample.selection,
  SHIGURE.Ariadne.ThreeExample.coordinate,
  SHIGURE.Ariadne.ThreeExample.tau,
  SHIGURE.Ariadne.ThreeExample.shift,
  SHIGURE.Ariadne.ThreeExample.record,
  SHIGURE.Ariadne.ThreeExample.source,
  SHIGURE.Ariadne.ThreeExample.target,
  SHIGURE.Ariadne.ThreeExample.carried,
  SHIGURE.Ariadne.ThreeExample.displayed,
  SHIGURE.Ariadne.ThreeExample.violates_old,
  SHIGURE.Ariadne.ThreeExample.base_eq_id,
  SHIGURE.Ariadne.ThreeExample.path_eq_id,
  SHIGURE.Ariadne.ThreeExample.rho_eq_self,
  SHIGURE.Ariadne.ThreeExample.frame,
  SHIGURE.Ariadne.ThreeExample.coherent,
  SHIGURE.Ariadne.ThreeExample.fixed,
  SHIGURE.Ariadne.ThreeExample.repair
]

end SHIGURE.AxiomAudit.Part4ThirdShift

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ThirdShift
