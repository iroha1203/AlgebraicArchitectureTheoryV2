import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.SubdivisionCoordData
import Formal.SHIGURE.Part4.Ariadne.SubdivisionCoordDifferential
import Formal.SHIGURE.Part4.Ariadne.SubdivisionCoordEdge
import Formal.SHIGURE.Part4.Ariadne.SubdivisionCoordExample
import Formal.SHIGURE.Part4.Ariadne.SubdivisionCoordOperation
import Formal.SHIGURE.Part4.Ariadne.SubdivisionCoordPath
import Formal.SHIGURE.Part4.Ariadne.SubdivisionCoordVertex

/-! # Kernel audit for the unrestricted coordinates of Theorem 11.12 -/

namespace SHIGURE.AxiomAudit.Part4SubdivisionCoord

/-- The Section 11.8 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Subdivision.Factor.Mid,
  SHIGURE.Ariadne.Subdivision.Factor.rhoLeft,
  SHIGURE.Ariadne.Subdivision.Factor.rhoRight,
  SHIGURE.Ariadne.Subdivision.Factor.collapse,
  SHIGURE.Ariadne.Subdivision.Factor.collapse_keep,
  SHIGURE.Ariadne.Subdivision.Factor.collapse_pair,
  SHIGURE.Ariadne.Subdivision.Factor.expand,
  SHIGURE.Ariadne.Subdivision.Factor.expand_first,
  SHIGURE.Ariadne.Subdivision.Factor.expand_second,
  SHIGURE.Ariadne.Subdivision.Factor.expand_keep,
  SHIGURE.Ariadne.Subdivision.Factor.collapse_d0,
  SHIGURE.Ariadne.Subdivision.Factor.vertex_square,
  SHIGURE.Ariadne.Subdivision.Factor.collapse_d1,
  SHIGURE.Ariadne.Subdivision.Factor.expand_d1,
  SHIGURE.Ariadne.Subdivision.Factor.collapse_expand,
  SHIGURE.Ariadne.Subdivision.Factor.expand_collapse,
  SHIGURE.Ariadne.Subdivision.Factor.edgeEquiv,
  SHIGURE.Ariadne.Subdivision.two_expansions,
  SHIGURE.Ariadne.Subdivision.Factor.adjusted_pair,
  SHIGURE.Ariadne.Subdivision.Factor.expanded_path,
  SHIGURE.Ariadne.Subdivision.Factor.holonomy,
  SHIGURE.Ariadne.Subdivision.Factor.T_eq,
  SHIGURE.Ariadne.Subdivision.Factor.adjusted_eq,
  SHIGURE.Ariadne.Subdivision.Factor.restrictVertex,
  SHIGURE.Ariadne.Subdivision.Factor.gap,
  SHIGURE.Ariadne.Subdivision.Factor.gap_eq,
  SHIGURE.Ariadne.Subdivision.Factor.extendVertex,
  SHIGURE.Ariadne.Subdivision.Factor.vertexEquiv
]

end SHIGURE.AxiomAudit.Part4SubdivisionCoord

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SubdivisionCoord
