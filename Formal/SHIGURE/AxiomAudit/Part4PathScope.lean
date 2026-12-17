import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.PathScopeArrows
import Formal.SHIGURE.Part4.Ariadne.PathScopeCover
import Formal.SHIGURE.Part4.Ariadne.PathScopeData
import Formal.SHIGURE.Part4.Ariadne.PathScopeInput
import Formal.SHIGURE.Part4.Ariadne.PathScopeLayout
import Formal.SHIGURE.Part4.Ariadne.PathScopeMotion
import Formal.SHIGURE.Part4.Ariadne.PathScopePairs

/-! # Kernel audit for the two-edge path of Example 11.15 -/

namespace SHIGURE.AxiomAudit.Part4PathScope

/-- The Section 11.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.TwoStep.moves,
  SHIGURE.Ariadne.TwoStep.move_action,
  SHIGURE.Ariadne.TwoStep.frozen,
  SHIGURE.Ariadne.TwoStep.forbidden_one,
  SHIGURE.Ariadne.TwoStep.part,
  SHIGURE.Ariadne.TwoStep.cover,
  SHIGURE.Ariadne.TwoStep.overlap_vertices,
  SHIGURE.Ariadne.TwoStep.overlap_edges,
  SHIGURE.Ariadne.TwoStep.F,
  SHIGURE.Ariadne.TwoStep.Vertex,
  SHIGURE.Ariadne.TwoStep.Link,
  SHIGURE.Ariadne.TwoStep.graph,
  SHIGURE.Ariadne.TwoStep.e1,
  SHIGURE.Ariadne.TwoStep.e2,
  SHIGURE.Ariadne.TwoStep.edges,
  SHIGURE.Ariadne.TwoStep.cells,
  SHIGURE.Ariadne.TwoStep.finite_cells,
  SHIGURE.Ariadne.TwoStep.ops,
  SHIGURE.Ariadne.TwoStep.aligned,
  SHIGURE.Ariadne.TwoStep.diagram,
  SHIGURE.Ariadne.TwoStep.Repairs,
  SHIGURE.Ariadne.TwoStep.Pairs,
  SHIGURE.Ariadne.TwoStep.values,
  SHIGURE.Ariadne.TwoStep.values_read,
  SHIGURE.Ariadne.TwoStep.edge_zero,
  SHIGURE.Ariadne.TwoStep.basePair,
  SHIGURE.Ariadne.TwoStep.ends,
  SHIGURE.Ariadne.TwoStep.design,
  SHIGURE.Ariadne.TwoStep.left,
  SHIGURE.Ariadne.TwoStep.right,
  SHIGURE.Ariadne.TwoStep.distinct,
  SHIGURE.Ariadne.TwoStep.candidates,
  SHIGURE.Ariadne.TwoStep.scopes,
  SHIGURE.Ariadne.TwoStep.middle,
  SHIGURE.Ariadne.TwoStep.middle_iff,
  SHIGURE.Ariadne.TwoStep.motion,
  SHIGURE.Ariadne.TwoStep.Shift,
  SHIGURE.Ariadne.TwoStep.shifts,
  SHIGURE.Ariadne.TwoStep.pairRows,
  SHIGURE.Ariadne.TwoStep.pairs,
  SHIGURE.Ariadne.TwoStep.pair_apply,
  SHIGURE.Ariadne.TwoStep.baseRepair,
  SHIGURE.Ariadne.TwoStep.first_frozen
]

end SHIGURE.AxiomAudit.Part4PathScope

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4PathScope
