import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.BinaryData
import Formal.SHIGURE.Part4.Ariadne.BinaryEssential
import Formal.SHIGURE.Part4.Ariadne.BinaryExample
import Formal.SHIGURE.Part4.Ariadne.BinaryFull
import Formal.SHIGURE.Part4.Ariadne.BinaryMove
import Formal.SHIGURE.Part4.Ariadne.BinaryPair
import Formal.SHIGURE.Part4.Ariadne.BinaryStrict
import Formal.SHIGURE.Part4.Ariadne.BinaryTest

/-! # Kernel audit for the homotopy pullback of Theorem 11.6 -/

namespace SHIGURE.AxiomAudit.Part4Binary

/-- The Section 11.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Binary.Overlap,
  SHIGURE.Ariadne.Binary.agree,
  SHIGURE.Ariadne.Binary.parts,
  SHIGURE.Ariadne.Binary.parts_app,
  SHIGURE.Ariadne.Binary.split,
  SHIGURE.Ariadne.Binary.comparison,
  SHIGURE.Ariadne.Binary.split_essSurj,
  SHIGURE.Ariadne.Binary.equivalence,
  SHIGURE.Ariadne.ReferenceExample.shiftedOverlap,
  SHIGURE.Ariadne.ReferenceExample.overlap_read,
  SHIGURE.Ariadne.ReferenceExample.overlap_nontrivial,
  SHIGURE.Ariadne.Binary.split_full,
  SHIGURE.Ariadne.Binary.split_faithful,
  SHIGURE.Ariadne.Binary.moved,
  SHIGURE.Ariadne.Binary.moved_h,
  SHIGURE.Ariadne.Binary.moveHom,
  SHIGURE.Ariadne.Binary.move_vertex,
  SHIGURE.Ariadne.Binary.same_target,
  SHIGURE.Ariadne.Binary.app_of_vertex,
  SHIGURE.Ariadne.Binary.glue_pair,
  SHIGURE.Ariadne.Binary.shift,
  SHIGURE.Ariadne.Binary.shift_spec,
  SHIGURE.Ariadne.Binary.shift_app,
  SHIGURE.Ariadne.Binary.strict,
  SHIGURE.Ariadne.ReferenceExample.onWhole,
  SHIGURE.Ariadne.ReferenceExample.wholeShift,
  SHIGURE.Ariadne.ReferenceExample.wholeOverlap,
  SHIGURE.Ariadne.ReferenceExample.whole_component,
  SHIGURE.Ariadne.ReferenceExample.whole_recovered
]

end SHIGURE.AxiomAudit.Part4Binary

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Binary
