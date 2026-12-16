import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.RegionalData
import Formal.SHIGURE.Part4.Ariadne.RegionalExample
import Formal.SHIGURE.Part4.Ariadne.RegionalGluing
import Formal.SHIGURE.Part4.Ariadne.RegionalMaps
import Formal.SHIGURE.Part4.Ariadne.RegionalObjects
import Formal.SHIGURE.Part4.Ariadne.RegionalScope
import Formal.SHIGURE.Part4.Ariadne.RegionalTest
import Formal.SHIGURE.Part4.Ariadne.RegionalUnionTest

/-! # Kernel audit for gluing on intermediate regions in Theorem 11.7 -/

namespace SHIGURE.AxiomAudit.Part4Regional

/-- The Section 11.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Regional.inside,
  SHIGURE.Ariadne.Regional.vertex,
  SHIGURE.Ariadne.Regional.edge,
  SHIGURE.Ariadne.Regional.face,
  SHIGURE.Ariadne.Regional.Allowed,
  SHIGURE.Ariadne.Regional.allowed_iff,
  SHIGURE.Ariadne.ReferenceExample.regional_test,
  SHIGURE.Ariadne.Regional.glue_allowed,
  SHIGURE.Ariadne.Regional.glue_family,
  SHIGURE.Ariadne.Regional.hom_ext_of_restrict,
  SHIGURE.Ariadne.Regional.existsUnique_restrictHom,
  SHIGURE.Ariadne.Regional.glue_solutions,
  SHIGURE.Ariadne.Regional.glue_repairs,
  SHIGURE.Ariadne.Regional.Scoped,
  SHIGURE.Ariadne.Regional.allowed_coord,
  SHIGURE.Ariadne.Regional.public_allowed,
  SHIGURE.Ariadne.Regional.put_allowed,
  SHIGURE.Ariadne.ReferenceExample.proper_region,
  SHIGURE.Ariadne.ReferenceExample.first_union,
  SHIGURE.Ariadne.ReferenceExample.proper_union
]

end SHIGURE.AxiomAudit.Part4Regional

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Regional
