import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.ParallelOmegaData
import Formal.SHIGURE.Part4.Ariadne.ParallelOmegaOverlap
import Formal.SHIGURE.Part4.Ariadne.ParallelOmegaRegions
import Formal.SHIGURE.Part4.Ariadne.ParallelOmegaValue

/-! # Kernel audit for the integration obstruction of Example 11.18 -/

namespace SHIGURE.AxiomAudit.Part4ParallelOmega

/-- The Section 11.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.ParallelEdges.joint,
  SHIGURE.Ariadne.ParallelEdges.vertex_zero,
  SHIGURE.Ariadne.ParallelEdges.edge_closed,
  SHIGURE.Ariadne.ParallelEdges.readOverlap,
  SHIGURE.Ariadne.ParallelEdges.difference_value,
  SHIGURE.Ariadne.ParallelEdges.edgeClass,
  SHIGURE.Ariadne.ParallelEdges.edgeClass_injective,
  SHIGURE.Ariadne.ParallelEdges.overlapProjection,
  SHIGURE.Ariadne.ParallelEdges.overlapLine,
  SHIGURE.Ariadne.ParallelEdges.overlap_value,
  SHIGURE.Ariadne.ParallelEdges.region_zero,
  SHIGURE.Ariadne.ParallelEdges.changes_zero,
  SHIGURE.Ariadne.ParallelEdges.omegaLine,
  SHIGURE.Ariadne.ParallelEdges.omega_project,
  SHIGURE.Ariadne.ParallelEdges.omega_value,
  SHIGURE.Ariadne.ParallelEdges.comparison
]

end SHIGURE.AxiomAudit.Part4ParallelOmega

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ParallelOmega
