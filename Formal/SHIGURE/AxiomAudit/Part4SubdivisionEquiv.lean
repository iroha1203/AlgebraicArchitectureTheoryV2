import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.SubdivisionEquivComponent
import Formal.SHIGURE.Part4.Ariadne.SubdivisionEquivExample
import Formal.SHIGURE.Part4.Ariadne.SubdivisionEquivFunctors
import Formal.SHIGURE.Part4.Ariadne.SubdivisionEquivHolonomy
import Formal.SHIGURE.Part4.Ariadne.SubdivisionEquivInclusion
import Formal.SHIGURE.Part4.Ariadne.SubdivisionEquivNatural

/-! # Kernel audit for the explicit equivalence of Theorem 11.12 -/

namespace SHIGURE.AxiomAudit.Part4SubdivisionEquiv

/-- The Section 11.8 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Subdivision.Factor.old_ext,
  SHIGURE.Ariadne.Subdivision.Factor.restoreAt,
  SHIGURE.Ariadne.Subdivision.Factor.restoreAt_old,
  SHIGURE.Ariadne.Subdivision.Factor.restoreAt_mid,
  SHIGURE.Ariadne.Subdivision.Factor.changed_object,
  SHIGURE.Ariadne.Subdivision.loop_change,
  SHIGURE.Ariadne.Subdivision.Factor.shrink,
  SHIGURE.Ariadne.Subdivision.Factor.insertZero,
  SHIGURE.Ariadne.Subdivision.Factor.insertZero_shrink,
  SHIGURE.Ariadne.Subdivision.Factor.insertZero_coord,
  SHIGURE.Ariadne.Subdivision.Factor.insertZero_vertex,
  SHIGURE.Ariadne.Reident.path_square,
  SHIGURE.Ariadne.Reident.path_conjugation,
  SHIGURE.Ariadne.Subdivision.Factor.shrink_path,
  SHIGURE.Ariadne.Subdivision.Factor.insertZero_path,
  SHIGURE.Ariadne.Subdivision.Factor.shrink_holonomy,
  SHIGURE.Ariadne.Subdivision.Factor.insertZero_holonomy,
  SHIGURE.Ariadne.Subdivision.Factor.shrink_inc,
  SHIGURE.Ariadne.Subdivision.Factor.insertZero_inc,
  SHIGURE.Ariadne.Subdivision.Factor.restoreAt_inc,
  SHIGURE.Ariadne.Subdivision.Factor.restore,
  SHIGURE.Ariadne.Subdivision.Factor.restore_inv_old,
  SHIGURE.Ariadne.Subdivision.Factor.equivalence
]

end SHIGURE.AxiomAudit.Part4SubdivisionEquiv

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SubdivisionEquiv
