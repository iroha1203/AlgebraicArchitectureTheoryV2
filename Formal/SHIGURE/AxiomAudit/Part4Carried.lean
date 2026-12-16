import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.CarriedConstraint
import Formal.SHIGURE.Part4.Ariadne.CarriedData
import Formal.SHIGURE.Part4.Ariadne.CarriedExample
import Formal.SHIGURE.Part4.Ariadne.CarriedGamma
import Formal.SHIGURE.Part4.Ariadne.CarriedModels
import Formal.SHIGURE.Part4.Ariadne.CarriedOps
import Formal.SHIGURE.Part4.Ariadne.CarriedPhysical
import Formal.SHIGURE.Part4.Ariadne.CarriedTest
import Formal.SHIGURE.Part4.Ariadne.CarriedTriples

/-! # Kernel audit for transported conditional changes in Proposition 11.5a -/

namespace SHIGURE.AxiomAudit.Part4Carried

/-- The Section 11.2 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.ActionRule.Carried.differential_iff,
  SHIGURE.Ariadne.ActionRule.Carried.gamma_differential_iff,
  SHIGURE.Ariadne.ActionRule.Carried.gamma_forbidden,
  SHIGURE.Ariadne.ActionRule.Carried.Recorded,
  SHIGURE.Ariadne.ActionRule.Carried.original,
  SHIGURE.Ariadne.ActionRule.Carried.allowed,
  SHIGURE.Ariadne.ActionRule.Carried.shift,
  SHIGURE.Ariadne.ActionRule.Carried.alpha,
  SHIGURE.Ariadne.ActionRule.Carried.displayed,
  SHIGURE.Ariadne.ActionRule.Carried.comparison,
  SHIGURE.Ariadne.ActionRule.Carried.gamma,
  SHIGURE.Ariadne.ActionRule.Carried.triple,
  SHIGURE.Ariadne.ThreeExample.changeAtTarget,
  SHIGURE.Ariadne.ThreeExample.change_label,
  SHIGURE.Ariadne.ThreeExample.change_repair,
  SHIGURE.Ariadne.ThreeExample.change_record,
  SHIGURE.Ariadne.ThreeExample.change_displayed,
  SHIGURE.Ariadne.ThreeExample.change_violates_old,
  SHIGURE.Ariadne.ActionRule.Carried.gammaMap,
  SHIGURE.Ariadne.ActionRule.Carried.gamma_zero,
  SHIGURE.Ariadne.ActionRule.Carried.recover_offset,
  SHIGURE.Ariadne.ActionRule.Carried.recover_app,
  SHIGURE.Ariadne.ActionRule.Carried.fixed_iff,
  SHIGURE.Ariadne.ActionRule.Carried.gamma_fixed_iff,
  SHIGURE.Ariadne.ActionRule.Carried.gamma_fixed,
  SHIGURE.Ariadne.ActionRule.Carried.model,
  SHIGURE.Ariadne.ActionRule.Carried.changeMap,
  SHIGURE.Ariadne.ActionRule.Carried.modelChange,
  SHIGURE.Ariadne.ActionRule.Carried.modelComparison,
  SHIGURE.Ariadne.ActionRule.Carried.model_square,
  SHIGURE.Ariadne.ActionRule.Carried.change_square,
  SHIGURE.Ariadne.ActionRule.Carried.displayed_eq_affine,
  SHIGURE.Ariadne.ActionRule.Carried.read_displayed,
  SHIGURE.Ariadne.ActionRule.Carried.read_original,
  SHIGURE.Ariadne.ActionRule.Carried.original_eq_affine,
  SHIGURE.Ariadne.ActionRule.Carried.forbidden_iff,
  SHIGURE.Ariadne.ActionRule.Carried.forbidden,
  SHIGURE.Ariadne.ActionRule.Carried.displayed_equivariant,
  SHIGURE.Ariadne.ActionRule.Carried.displayed_laws,
  SHIGURE.Ariadne.ActionRule.Carried.physical_coord,
  SHIGURE.Ariadne.ActionRule.Carried.displayed_edge,
  SHIGURE.Ariadne.ActionRule.Carried.displayed_forbidden,
  SHIGURE.Ariadne.ActionRule.Carried.gamma_app,
  SHIGURE.Ariadne.ActionRule.Carried.recovered_forbidden,
  SHIGURE.Ariadne.ThreeExample.unchanged,
  SHIGURE.Ariadne.ThreeExample.relabel,
  SHIGURE.Ariadne.ThreeExample.change_operation,
  SHIGURE.Ariadne.ThreeExample.relabel_beta,
  SHIGURE.Ariadne.ThreeExample.relabel_gamma,
  SHIGURE.Ariadne.ActionRule.Carried.triples,
  SHIGURE.Ariadne.ActionRule.Carried.triples_original,
  SHIGURE.Ariadne.ActionRule.Carried.triples_isEquivalence,
  SHIGURE.Ariadne.ActionRule.Carried.tripleEquivalence,
  SHIGURE.Ariadne.ActionRule.Carried.beta_app,
  SHIGURE.Ariadne.ActionRule.Carried.theta_app,
  SHIGURE.Ariadne.ActionRule.Carried.alpha_app
]

end SHIGURE.AxiomAudit.Part4Carried

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Carried
