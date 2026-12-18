import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchAway
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchMinor
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchPoint
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchRing
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchTest

/-! # Kernel audit for points of a standard smooth chart in Theorem 12.21 -/

namespace SHIGURE.AxiomAudit.Part4SmoothPatch

/-- The Theorem 12.21 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.SmoothPatch.Chart,
  SHIGURE.SmoothPatch.restrict,
  SHIGURE.SmoothPatch.unit,
  SHIGURE.SmoothPatch.restrict_injective,
  SHIGURE.SmoothPatch.extend,
  SHIGURE.SmoothPatch.restrict_extend,
  SHIGURE.SmoothPatch.full,
  SHIGURE.SmoothPatch.minor,
  SHIGURE.SmoothPatch.full_apply,
  SHIGURE.SmoothPatch.delta,
  SHIGURE.SmoothPatch.map_delta,
  SHIGURE.SmoothPatch.values,
  SHIGURE.SmoothPatch.zero,
  SHIGURE.SmoothPatch.regular,
  SHIGURE.SmoothPatch.values_injective,
  SHIGURE.SmoothPatch.point,
  SHIGURE.SmoothPatch.values_point,
  SHIGURE.SmoothPatch.values_comp,
  SHIGURE.SmoothPatch.relations,
  SHIGURE.SmoothPatch.Base,
  SHIGURE.SmoothPatch.coords,
  SHIGURE.SmoothPatch.read,
  SHIGURE.SmoothPatch.solves,
  SHIGURE.SmoothPatch.descend,
  SHIGURE.SmoothPatch.descend_apply,
  SHIGURE.SmoothPatch.base_ext,
  SHIGURE.SmoothPatch.Test.index,
  SHIGURE.SmoothPatch.Test.identity,
  SHIGURE.SmoothPatch.Test.singular
]

end SHIGURE.AxiomAudit.Part4SmoothPatch

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SmoothPatch
