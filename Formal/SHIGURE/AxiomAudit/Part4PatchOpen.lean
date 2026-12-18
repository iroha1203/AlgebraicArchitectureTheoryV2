import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchColumns
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchDifferential
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchExact
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchFitting
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchGenerators
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchOpen
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchOpenTest
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchSpan

/-! # Kernel audit for the Fitting locus in Theorem 12.21 -/

namespace SHIGURE.AxiomAudit.Part4PatchOpen

/-- The Theorem 12.21 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.SmoothPatch.reorder,
  SHIGURE.SmoothPatch.Rest,
  SHIGURE.SmoothPatch.split,
  SHIGURE.SmoothPatch.split_inl,
  SHIGURE.SmoothPatch.delta_split,
  SHIGURE.SmoothPatch.frame,
  SHIGURE.SmoothPatch.frame_basis,
  SHIGURE.SmoothPatch.column,
  SHIGURE.SmoothPatch.matrix,
  SHIGURE.SmoothPatch.omega,
  SHIGURE.SmoothPatch.omega_single,
  SHIGURE.SmoothPatch.omega_surjective,
  SHIGURE.SmoothPatch.exact,
  SHIGURE.SmoothPatch.finite,
  SHIGURE.SmoothPatch.ideal,
  SHIGURE.SmoothPatch.fitting,
  SHIGURE.SmoothPatch.generators,
  SHIGURE.SmoothPatch.generators_val,
  SHIGURE.SmoothPatch.span_eq,
  SHIGURE.SmoothPatch.relation,
  SHIGURE.SmoothPatch.relation_eq,
  SHIGURE.SmoothPatch.onto,
  SHIGURE.SmoothPatch.image,
  SHIGURE.SmoothPatch.locus,
  SHIGURE.SmoothPatch.isOpen,
  SHIGURE.SmoothPatch.mem_locus,
  SHIGURE.SmoothPatch.cover,
  SHIGURE.SmoothPatch.Test.all,
  SHIGURE.SmoothPatch.Test.none,
  SHIGURE.SmoothPatch.size,
  SHIGURE.SmoothPatch.span
]

end SHIGURE.AxiomAudit.Part4PatchOpen

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4PatchOpen
