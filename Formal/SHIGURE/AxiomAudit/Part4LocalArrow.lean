import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.LocalArrowData
import Formal.SHIGURE.Part4.Ariadne.LocalArrowEquivalence
import Formal.SHIGURE.Part4.Ariadne.LocalArrowExample
import Formal.SHIGURE.Part4.Ariadne.LocalArrowGroupoid
import Formal.SHIGURE.Part4.Ariadne.LocalArrowSquare
import Formal.SHIGURE.Part4.Ariadne.LocalArrowTest
import Formal.SHIGURE.Part4.Ariadne.LocalArrowTranslation

/-! # Kernel audit for actual local reidentifications in Theorem 11.6 -/

namespace SHIGURE.AxiomAudit.Part4LocalArrow

/-- The Section 11.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Closed.src,
  SHIGURE.Ariadne.Closed.dst,
  SHIGURE.Ariadne.LocalReident,
  SHIGURE.Ariadne.LocalTranslation,
  SHIGURE.Ariadne.localReidentEquiv,
  SHIGURE.Ariadne.LocalReident.vertex_comp,
  SHIGURE.Ariadne.LocalRepair.solveFunctor,
  SHIGURE.Ariadne.LocalRepair.solve_isEquivalence,
  SHIGURE.Ariadne.LocalRepair.equivalence,
  SHIGURE.Ariadne.LocalReident.vertex_inv,
  SHIGURE.Ariadne.ReferenceExample.localStatic,
  SHIGURE.Ariadne.ReferenceExample.localShift,
  SHIGURE.Ariadne.ReferenceExample.localShift_injective,
  SHIGURE.Ariadne.ReferenceExample.localShift_ne,
  SHIGURE.Ariadne.LocalReident.ext,
  SHIGURE.Ariadne.LocalReident.conjugation,
  SHIGURE.Ariadne.LocalRepair.groupoid,
  SHIGURE.Ariadne.LocalReident.id_app,
  SHIGURE.Ariadne.LocalReident.comp_app,
  SHIGURE.Ariadne.LocalReident.inv_app,
  SHIGURE.Ariadne.LocalReident.iso_inv_app,
  SHIGURE.Ariadne.local_square_iff,
  SHIGURE.Ariadne.LocalReident.vertex,
  SHIGURE.Ariadne.LocalReident.translate,
  SHIGURE.Ariadne.LocalReident.ofTranslation,
  SHIGURE.Ariadne.ReferenceExample.localShift_closed,
  SHIGURE.Ariadne.ReferenceExample.localShift_read,
  SHIGURE.Ariadne.ReferenceExample.localShift_visible,
  SHIGURE.Ariadne.LocalTranslation.ext,
  SHIGURE.Ariadne.LocalSolution.groupoid,
  SHIGURE.Ariadne.LocalTranslation.id_value,
  SHIGURE.Ariadne.LocalTranslation.comp_value,
  SHIGURE.Ariadne.LocalTranslation.inv_value,
  SHIGURE.Ariadne.LocalTranslation.iso_inv_value,
  SHIGURE.Ariadne.LocalTranslation.eqToHom_value,
  SHIGURE.Ariadne.LocalSolution.translate,
  SHIGURE.Ariadne.LocalSolution.translate_h,
  SHIGURE.Ariadne.LocalSolution.move,
  SHIGURE.Ariadne.LocalSolution.move_value
]

end SHIGURE.AxiomAudit.Part4LocalArrow

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4LocalArrow
