import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.ActionLawArrows
import Formal.SHIGURE.Part4.Ariadne.ActionLawData
import Formal.SHIGURE.Part4.Ariadne.ActionLawExample
import Formal.SHIGURE.Part4.Ariadne.ActionLawFaces
import Formal.SHIGURE.Part4.Ariadne.ActionLawObjects
import Formal.SHIGURE.Part4.Ariadne.ActionLawSquare
import Formal.SHIGURE.Part4.Ariadne.ActionLawSupport
import Formal.SHIGURE.Part4.Ariadne.ActionLawTest

/-! # Kernel audit for the primitive equations in Proposition 11.5a -/

namespace SHIGURE.AxiomAudit.Part4ActionLaw

/-- The Section 11.2 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.RegularMap.offset_mem,
  SHIGURE.Ariadne.RegularMap.forbidden_zero,
  SHIGURE.Ariadne.RegularMap.extract,
  SHIGURE.Ariadne.RegularMap.realize,
  SHIGURE.Ariadne.RegularMap.realize_offset,
  SHIGURE.Ariadne.RegularMap.comparisonEquiv,
  SHIGURE.Ariadne.ActionData.Pinned,
  SHIGURE.Ariadne.ActionData.Allowed,
  SHIGURE.Ariadne.ActionData.Allowed.target,
  SHIGURE.Ariadne.ActionData.Allowed.change,
  SHIGURE.Ariadne.RegularMap.Pointed,
  SHIGURE.Ariadne.ReferenceExample.identity_pinned,
  SHIGURE.Ariadne.ReferenceExample.identity_allowed,
  SHIGURE.Ariadne.ReferenceExample.identity_change,
  SHIGURE.Ariadne.ReferenceExample.identity_rejected,
  SHIGURE.Ariadne.ReferenceExample.constant_unpinned,
  SHIGURE.Ariadne.ReferenceExample.pointed_one,
  SHIGURE.Ariadne.ReferenceExample.not_pointed,
  SHIGURE.Ariadne.ActionData.run_affine,
  SHIGURE.Ariadne.ActionData.affine_face_iff,
  SHIGURE.Ariadne.ActionData.affine_laws_iff,
  SHIGURE.Ariadne.ActionData.laws_iff,
  SHIGURE.Ariadne.ActionData.Allowed.solution,
  SHIGURE.Ariadne.ActionData.allowed_affine,
  SHIGURE.Ariadne.ActionData.Allowed.restore,
  SHIGURE.Ariadne.ActionData.solution_affine,
  SHIGURE.Ariadne.ActionData.allowedEquiv,
  SHIGURE.Ariadne.RegularMap.read_eq_add_d0_iff,
  SHIGURE.Ariadne.RegularMap.read_eq_add_d0,
  SHIGURE.Ariadne.RegularMap.ofEquation,
  SHIGURE.Ariadne.RegularMap.offset_ofEquation,
  SHIGURE.Ariadne.ActionData.Pinned.support,
  SHIGURE.Ariadne.ActionData.pinned_iff,
  SHIGURE.Ariadne.ActionData.affine_pinned_iff,
  SHIGURE.Ariadne.RegularMap.pointed_iff,
  SHIGURE.Ariadne.ReferenceExample.free_allowed,
  SHIGURE.Ariadne.ReferenceExample.shift_pointed,
  SHIGURE.Ariadne.ReferenceExample.shift_differential,
  SHIGURE.Ariadne.ReferenceExample.shift_parameter
]

end SHIGURE.AxiomAudit.Part4ActionLaw

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ActionLaw
