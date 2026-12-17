import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.CycleInputArrows
import Formal.SHIGURE.Part4.Ariadne.CycleInputCover
import Formal.SHIGURE.Part4.Ariadne.CycleInputData
import Formal.SHIGURE.Part4.Ariadne.CycleInputLayout
import Formal.SHIGURE.Part4.Ariadne.CycleInputMotion
import Formal.SHIGURE.Part4.Ariadne.CycleInputOps
import Formal.SHIGURE.Part4.Ariadne.CycleInputPairs
import Formal.SHIGURE.Part4.Ariadne.CycleInputShear

/-! # Kernel audit for the actual affine cycle in Example 11.16 -/

namespace SHIGURE.AxiomAudit.Part4CycleInput

/-- The Section 11.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.RoundTrip.moves,
  SHIGURE.Ariadne.RoundTrip.move_action,
  SHIGURE.Ariadne.RoundTrip.result,
  SHIGURE.Ariadne.RoundTrip.result_apply,
  SHIGURE.Ariadne.RoundTrip.result_move,
  SHIGURE.Ariadne.RoundTrip.part,
  SHIGURE.Ariadne.RoundTrip.cover,
  SHIGURE.Ariadne.RoundTrip.overlap_vertices,
  SHIGURE.Ariadne.RoundTrip.overlap_edges,
  SHIGURE.Ariadne.RoundTrip.F,
  SHIGURE.Ariadne.RoundTrip.A,
  SHIGURE.Ariadne.RoundTrip.Vertex,
  SHIGURE.Ariadne.RoundTrip.Link,
  SHIGURE.Ariadne.RoundTrip.graph,
  SHIGURE.Ariadne.RoundTrip.e,
  SHIGURE.Ariadne.RoundTrip.f,
  SHIGURE.Ariadne.RoundTrip.edges,
  SHIGURE.Ariadne.RoundTrip.cells,
  SHIGURE.Ariadne.RoundTrip.finite_cells,
  SHIGURE.Ariadne.RoundTrip.emptyPart,
  SHIGURE.Ariadne.RoundTrip.design,
  SHIGURE.Ariadne.RoundTrip.left,
  SHIGURE.Ariadne.RoundTrip.right,
  SHIGURE.Ariadne.RoundTrip.distinct,
  SHIGURE.Ariadne.RoundTrip.candidates,
  SHIGURE.Ariadne.RoundTrip.scopes,
  SHIGURE.Ariadne.RoundTrip.labels,
  SHIGURE.Ariadne.RoundTrip.motion,
  SHIGURE.Ariadne.RoundTrip.Shifts,
  SHIGURE.Ariadne.RoundTrip.shifts,
  SHIGURE.Ariadne.RoundTrip.ops,
  SHIGURE.Ariadne.RoundTrip.aligned,
  SHIGURE.Ariadne.RoundTrip.diagram,
  SHIGURE.Ariadne.RoundTrip.Repairs,
  SHIGURE.Ariadne.RoundTrip.Pairs,
  SHIGURE.Ariadne.RoundTrip.values,
  SHIGURE.Ariadne.RoundTrip.values_read,
  SHIGURE.Ariadne.RoundTrip.edge_zero,
  SHIGURE.Ariadne.RoundTrip.pairRows,
  SHIGURE.Ariadne.RoundTrip.pairs,
  SHIGURE.Ariadne.RoundTrip.pair_apply,
  SHIGURE.Ariadne.RoundTrip.shear,
  SHIGURE.Ariadne.RoundTrip.straight,
  SHIGURE.Ariadne.RoundTrip.shear_ne_straight
]

end SHIGURE.AxiomAudit.Part4CycleInput

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4CycleInput
