import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFrameCoordinates
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFrameData
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFrameExample
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFrameFixed
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFrameMove
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFramePaste
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFrameTotal
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFrameWeight

/-! # Kernel audit for the comparisons on the subdivided presentation of Theorem 11.12 -/

namespace SHIGURE.AxiomAudit.Part4SubdivisionFrame

/-- The Section 11.8 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Subdivision.Factor.faceEquiv,
  SHIGURE.Ariadne.Subdivision.Factor.tripleEquiv,
  SHIGURE.Ariadne.Subdivision.Factor.face_square,
  SHIGURE.Ariadne.Subdivision.Factor.face_delta,
  SHIGURE.Ariadne.Subdivision.Factor.comparison,
  SHIGURE.Ariadne.Subdivision.Factor.frame,
  SHIGURE.Ariadne.Subdivision.Factor.compare_eq,
  SHIGURE.Ariadne.Subdivision.Factor.delta_eq,
  SHIGURE.Ariadne.Subdivision.test_fixed,
  SHIGURE.Ariadne.Subdivision.test_coherent,
  SHIGURE.Ariadne.Subdivision.round_nonzero,
  SHIGURE.Ariadne.Subdivision.Factor.fixed_eq,
  SHIGURE.Ariadne.Subdivision.Factor.fixed_iff,
  SHIGURE.Ariadne.Subdivision.Factor.suffix_eq,
  SHIGURE.Ariadne.Subdivision.Factor.move_eq,
  SHIGURE.Ariadne.Subdivision.Factor.paste_eq,
  SHIGURE.Ariadne.Subdivision.Factor.coherent_iff,
  SHIGURE.Ariadne.Subdivision.Factor.total_eq,
  SHIGURE.Ariadne.Subdivision.Factor.d2_eq,
  SHIGURE.Ariadne.Subdivision.Factor.faces,
  SHIGURE.Ariadne.Subdivision.Factor.weight_eq
]

end SHIGURE.AxiomAudit.Part4SubdivisionFrame

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SubdivisionFrame
