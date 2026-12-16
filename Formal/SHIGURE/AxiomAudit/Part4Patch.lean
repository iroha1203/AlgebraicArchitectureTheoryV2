import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.PatchComposition
import Formal.SHIGURE.Part4.Ariadne.PatchCoordinates
import Formal.SHIGURE.Part4.Ariadne.PatchData
import Formal.SHIGURE.Part4.Ariadne.PatchExample
import Formal.SHIGURE.Part4.Ariadne.PatchGluing
import Formal.SHIGURE.Part4.Ariadne.PatchMaps
import Formal.SHIGURE.Part4.Ariadne.PatchObjects

/-! # Kernel audit for gluing strictly agreeing repairs in Theorem 11.6 -/

namespace SHIGURE.AxiomAudit.Part4Patch

/-- The Section 11.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.LocalReident.eqToHom_app,
  SHIGURE.Ariadne.Patch.restrict_id,
  SHIGURE.Ariadne.Patch.restrict_comp,
  SHIGURE.Ariadne.Patch.project_comp,
  SHIGURE.Ariadne.Patch.vertex_restrict,
  SHIGURE.Ariadne.Patch.vertex_project,
  SHIGURE.Ariadne.Patch.edge_restrict,
  SHIGURE.Ariadne.Patch.edge_project,
  SHIGURE.Ariadne.Patch.restrictHom,
  SHIGURE.Ariadne.Patch.projectHom,
  SHIGURE.Ariadne.Patch.restrict,
  SHIGURE.Ariadne.Patch.project,
  SHIGURE.Ariadne.ReferenceExample.first_in_face,
  SHIGURE.Ariadne.ReferenceExample.retained_shift,
  SHIGURE.Ariadne.ReferenceExample.retained_shift_ne,
  SHIGURE.Ariadne.Patch.glue_repairs,
  SHIGURE.Ariadne.Patch.hom_ext_of_project,
  SHIGURE.Ariadne.Patch.existsUnique_projectHom,
  SHIGURE.Ariadne.Patch.existsUnique_ofGlobal_eq
]

end SHIGURE.AxiomAudit.Part4Patch

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Patch
