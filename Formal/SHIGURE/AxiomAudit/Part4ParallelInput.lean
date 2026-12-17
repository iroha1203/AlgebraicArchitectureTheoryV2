import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.ParallelInputCover
import Formal.SHIGURE.Part4.Ariadne.ParallelInputData
import Formal.SHIGURE.Part4.Ariadne.ParallelInputDiff
import Formal.SHIGURE.Part4.Ariadne.ParallelInputLayout
import Formal.SHIGURE.Part4.Ariadne.ParallelInputOps

/-! # Kernel audit for the three parallel edges of Example 11.18 -/

namespace SHIGURE.AxiomAudit.Part4ParallelInput

/-- The Section 11.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.ParallelEdges.region,
  SHIGURE.Ariadne.ParallelEdges.cover,
  SHIGURE.Ariadne.ParallelEdges.overlap,
  SHIGURE.Ariadne.ParallelEdges.overlap_vertices,
  SHIGURE.Ariadne.ParallelEdges.overlap_edges,
  SHIGURE.Ariadne.ParallelEdges.overlap_faces,
  SHIGURE.Ariadne.ParallelEdges.F,
  SHIGURE.Ariadne.ParallelEdges.Vertex,
  SHIGURE.Ariadne.ParallelEdges.Link,
  SHIGURE.Ariadne.ParallelEdges.graph,
  SHIGURE.Ariadne.ParallelEdges.e,
  SHIGURE.Ariadne.ParallelEdges.side,
  SHIGURE.Ariadne.ParallelEdges.side_ne,
  SHIGURE.Ariadne.ParallelEdges.side_injective,
  SHIGURE.Ariadne.ParallelEdges.edges,
  SHIGURE.Ariadne.ParallelEdges.cells,
  SHIGURE.Ariadne.ParallelEdges.defect,
  SHIGURE.Ariadne.ParallelEdges.degree_zero,
  SHIGURE.Ariadne.ParallelEdges.absolute_d,
  SHIGURE.Ariadne.ParallelEdges.relative_d,
  SHIGURE.Ariadne.ParallelEdges.diagonal,
  SHIGURE.Ariadne.ParallelEdges.finite_cells,
  SHIGURE.Ariadne.ParallelEdges.fixed,
  SHIGURE.Ariadne.ParallelEdges.design,
  SHIGURE.Ariadne.ParallelEdges.scope_empty,
  SHIGURE.Ariadne.ParallelEdges.always,
  SHIGURE.Ariadne.ParallelEdges.released,
  SHIGURE.Ariadne.ParallelEdges.values,
  SHIGURE.Ariadne.ParallelEdges.values_read,
  SHIGURE.Ariadne.ParallelEdges.inputs,
  SHIGURE.Ariadne.ParallelEdges.all_inputs,
  SHIGURE.Ariadne.ParallelEdges.ops,
  SHIGURE.Ariadne.ParallelEdges.aligned,
  SHIGURE.Ariadne.ParallelEdges.diagram,
  SHIGURE.Ariadne.ParallelEdges.compare_id,
  SHIGURE.Ariadne.ParallelEdges.law,
  SHIGURE.Ariadne.ParallelEdges.coherent
]

end SHIGURE.AxiomAudit.Part4ParallelInput

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ParallelInput
