import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.SubdivisionRelativeDifferential
import Formal.SHIGURE.Part4.Ariadne.SubdivisionRelativeEdges
import Formal.SHIGURE.Part4.Ariadne.SubdivisionRelativeExample
import Formal.SHIGURE.Part4.Ariadne.SubdivisionRelativeFaces
import Formal.SHIGURE.Part4.Ariadne.SubdivisionRelativeInclusion
import Formal.SHIGURE.Part4.Ariadne.SubdivisionRelativeRestrict
import Formal.SHIGURE.Part4.Ariadne.SubdivisionRelativeVertex

/-! # Kernel audit for the relative coordinates of Theorem 11.12 -/

namespace SHIGURE.AxiomAudit.Part4SubdivisionRelative

/-- The Section 11.8 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Subdivision.Factor.relative_d1,
  SHIGURE.Ariadne.Subdivision.Factor.relative_defect,
  SHIGURE.Ariadne.Subdivision.Factor.fixed_edges,
  SHIGURE.Ariadne.Subdivision.Factor.scoped_edges,
  SHIGURE.Ariadne.Subdivision.Factor.edgeScope,
  SHIGURE.Ariadne.Subdivision.ScopeTest.data,
  SHIGURE.Ariadne.Subdivision.ScopeTest.allowed,
  SHIGURE.Ariadne.Subdivision.ScopeTest.check,
  SHIGURE.Ariadne.Subdivision.Factor.fixed_faces,
  SHIGURE.Ariadne.Subdivision.Factor.fixed_triples,
  SHIGURE.Ariadne.Subdivision.Factor.faceScope,
  SHIGURE.Ariadne.Subdivision.Factor.tripleScope,
  SHIGURE.Ariadne.Subdivision.Factor.relative_d2,
  SHIGURE.Ariadne.Subdivision.Factor.edgeScope_inc,
  SHIGURE.Ariadne.Subdivision.Factor.expand_inc,
  SHIGURE.Ariadne.Subdivision.Factor.vertexScope_inc,
  SHIGURE.Ariadne.Subdivision.Factor.extend_inc,
  SHIGURE.Ariadne.Subdivision.restrictPair,
  SHIGURE.Ariadne.Subdivision.restrictGroup,
  SHIGURE.Ariadne.Subdivision.Factor.fixed_vertices,
  SHIGURE.Ariadne.Subdivision.Factor.scoped_vertices,
  SHIGURE.Ariadne.Subdivision.Factor.vertexScope,
  SHIGURE.Ariadne.Subdivision.Factor.relative_d0
]

end SHIGURE.AxiomAudit.Part4SubdivisionRelative

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SubdivisionRelative
