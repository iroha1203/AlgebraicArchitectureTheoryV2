import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.UnifyData
import Formal.SHIGURE.Part4.Ariadne.UnifyEquivalence
import Formal.SHIGURE.Part4.Ariadne.UnifyExample
import Formal.SHIGURE.Part4.Ariadne.UnifyGenerated
import Formal.SHIGURE.Part4.Ariadne.UnifyInverse
import Formal.SHIGURE.Part4.Ariadne.UnifyMaps
import Formal.SHIGURE.Part4.Ariadne.UnifyNatural
import Formal.SHIGURE.Part4.Ariadne.UnifyObjects
import Formal.SHIGURE.Part4.Ariadne.UnifyProject
import Formal.SHIGURE.Part4.Ariadne.UnifyScope
import Formal.SHIGURE.Part4.Ariadne.UnifyTest
import Formal.SHIGURE.Part4.Ariadne.UnifyValues

/-! # Kernel audit for global recovery in Theorem 11.7 -/

namespace SHIGURE.AxiomAudit.Part4Unify

/-- The Section 11.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Unify.restrict,
  SHIGURE.Ariadne.Unify.project,
  SHIGURE.Ariadne.Unify.vertex,
  SHIGURE.Ariadne.Unify.operation,
  SHIGURE.Ariadne.Unify.correction,
  SHIGURE.Ariadne.Unify.candidate,
  SHIGURE.Ariadne.Unify.allowed,
  SHIGURE.Ariadne.Unify.fullyFaithful,
  SHIGURE.Ariadne.Unify.bijective,
  SHIGURE.Ariadne.Unify.recover,
  SHIGURE.Ariadne.Unify.coordinates_recover,
  SHIGURE.Ariadne.Unify.recover_coordinates,
  SHIGURE.Ariadne.ReferenceExample.repeated_external,
  SHIGURE.Ariadne.ReferenceExample.repeated_detect,
  SHIGURE.Ariadne.Unify.generated,
  SHIGURE.Ariadne.Unify.restore,
  SHIGURE.Ariadne.Unify.put_restore,
  SHIGURE.Ariadne.Unify.inverse,
  SHIGURE.Ariadne.Unify.inverse_comp,
  SHIGURE.Ariadne.Unify.comp_inverse,
  SHIGURE.Ariadne.Unify.map_surjective,
  SHIGURE.Ariadne.Unify.through_inverse,
  SHIGURE.Ariadne.Unify.recover_natural,
  SHIGURE.Ariadne.Unify.coordinates_surjective,
  SHIGURE.Ariadne.Unify.family,
  SHIGURE.Ariadne.Unify.coordinates,
  SHIGURE.Ariadne.Unify.coordinates_injective,
  SHIGURE.Ariadne.Unify.map_injective,
  SHIGURE.Ariadne.Unify.widen,
  SHIGURE.Ariadne.Unify.coordinates_natural,
  SHIGURE.Ariadne.ReferenceExample.repeated_result,
  SHIGURE.Ariadne.Unify.project_recover,
  SHIGURE.Ariadne.Unify.recover_candidate,
  SHIGURE.Ariadne.Unify.recover_operation,
  SHIGURE.Ariadne.Unify.transport_label,
  SHIGURE.Ariadne.Unify.recover_label
]

end SHIGURE.AxiomAudit.Part4Unify

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Unify
