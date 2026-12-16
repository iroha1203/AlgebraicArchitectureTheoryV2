import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.ActiveCategory
import Formal.SHIGURE.Part4.Ariadne.ActiveComparison
import Formal.SHIGURE.Part4.Ariadne.ActiveData
import Formal.SHIGURE.Part4.Ariadne.ActiveExample
import Formal.SHIGURE.Part4.Ariadne.ActiveInitial
import Formal.SHIGURE.Part4.Ariadne.ActiveMap
import Formal.SHIGURE.Part4.Ariadne.ActiveRegular
import Formal.SHIGURE.Part4.Ariadne.ActiveTest

/-! # Kernel audit for primitive action models in Proposition 11.5a -/

namespace SHIGURE.AxiomAudit.Part4Active

/-- The Section 11.2 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Active.Hom,
  SHIGURE.Ariadne.Active.identity,
  SHIGURE.Ariadne.Active.compose,
  SHIGURE.Ariadne.Active.category,
  SHIGURE.Ariadne.Active.hom_ext,
  SHIGURE.Ariadne.Active.regular,
  SHIGURE.Ariadne.RegularMap.homEquiv,
  SHIGURE.Ariadne.RegularMap.modelIso,
  SHIGURE.Ariadne.RegularMap.isoEquiv,
  SHIGURE.Ariadne.RegularMap.state_naturality,
  SHIGURE.Ariadne.ActiveOps,
  SHIGURE.Ariadne.ActiveOps.run,
  SHIGURE.Ariadne.ActionData,
  SHIGURE.Ariadne.ActionData.Equivariant,
  SHIGURE.Ariadne.ActionData.Laws,
  SHIGURE.Ariadne.ActionData.regular,
  SHIGURE.Ariadne.Active,
  SHIGURE.Ariadne.ReferenceExample.identityData,
  SHIGURE.Ariadne.ReferenceExample.identity_equivariant,
  SHIGURE.Ariadne.ReferenceExample.identity_laws,
  SHIGURE.Ariadne.ReferenceExample.identityModel,
  SHIGURE.Ariadne.ReferenceExample.identity_fails,
  SHIGURE.Ariadne.ReferenceExample.constantData,
  SHIGURE.Ariadne.ReferenceExample.constant_laws,
  SHIGURE.Ariadne.ReferenceExample.constant_fails,
  SHIGURE.Ariadne.Active.initialModel,
  SHIGURE.Ariadne.Active.initialModel_carrier_isEmpty,
  SHIGURE.Ariadne.Active.state,
  SHIGURE.Ariadne.Active.eq_state,
  SHIGURE.Ariadne.Active.initialModelIsInitial,
  SHIGURE.Ariadne.Active.initialModel_iso_eq_refl,
  SHIGURE.Ariadne.Active.state_comp,
  SHIGURE.Ariadne.Active.state_square,
  SHIGURE.Ariadne.RegularMap,
  SHIGURE.Ariadne.RegularMap.offset,
  SHIGURE.Ariadne.RegularMap.translation,
  SHIGURE.Ariadne.RegularMap.offset_injective,
  SHIGURE.Ariadne.RegularMap.bijective,
  SHIGURE.Ariadne.RegularMap.reverse,
  SHIGURE.Ariadne.ActionData.read,
  SHIGURE.Ariadne.ActionData.affine,
  SHIGURE.Ariadne.ActionData.regular_equivariant_iff,
  SHIGURE.Ariadne.ActionData.read_affine,
  SHIGURE.Ariadne.ActionData.affine_equivariant,
  SHIGURE.Ariadne.ActionData.affine_read,
  SHIGURE.Ariadne.ActionData.regularEquiv,
  SHIGURE.Ariadne.ReferenceExample.unique_state,
  SHIGURE.Ariadne.ReferenceExample.identity_parameters,
  SHIGURE.Ariadne.ReferenceExample.shiftMap,
  SHIGURE.Ariadne.ReferenceExample.shiftIso,
  SHIGURE.Ariadne.ReferenceExample.shift_square,
  SHIGURE.Ariadne.ReferenceExample.shift_ne
]

end SHIGURE.AxiomAudit.Part4Active

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Active
