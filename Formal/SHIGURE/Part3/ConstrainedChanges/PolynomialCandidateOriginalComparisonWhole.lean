import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonWholeEquiv

/-! # Whole Execution comparison from original chart GLs -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (E : RawPairwiseGL Q T cover)
    (shape : P.shape = Q.shape)

variable
    (a : ∀ z : P.shape.Vertex, Interpretation (P.theory z) (Q.theory ((PolynomialCandidateCommonShape.quiverOfEq shape).obj z)))
    (α : ∀ z : P.shape.Vertex, P.theory z ≅ Q.theory ((PolynomialCandidateCommonShape.quiverOfEq shape).obj z))
    (ha : ∀ z, Theory.ofInterpretation (a z) = (α z).hom)
    (q : ∀ e : P.shape.Edge, Theory.ofInterpretation (P.interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation (Q.interpretation (PolynomialCandidateGlobalHom.targetEdge (PolynomialCandidateCommonShape.quiverOfEq shape) e)))

variable
    (ranks : ∀ z s, Q.rank ((PolynomialCandidateCommonShape.quiverOfEq shape).obj z) ((a z).onSort s) = P.rank z s)
    (G : ∀ (z : P.shape.Vertex) (r : cover.I₀), ChartVertexGL D E r z ((PolynomialCandidateCommonShape.quiverOfEq shape).obj z) (a z) (ranks z))
    (overlap : ∀ z r l s, ChartVertexOverlapMatrix D E z ((PolynomialCandidateCommonShape.quiverOfEq shape).obj z) (a z) (ranks z) (G z) r l s)
    (generator : ∀ (e : P.shape.Edge) (r : cover.I₀),
      ChartGeneratorMatrixSquare D E r e (PolynomialCandidateGlobalHom.targetEdge (PolynomialCandidateCommonShape.quiverOfEq shape) e) (a e.1) (a e.2.1)
        (ranks e.1) (ranks e.2.1) (α e.1) (α e.2.1) (ha e.1) (ha e.2.1) (q e)
        (G e.1 r) (G e.2.1 r))

/-- Theorem 8.6 turns the original chart GL and its overlap and generator equations
into a comparison of whole Execution diagrams. The chosen theory isomorphisms and
their generator squares are the data of Definition 8.5. The interpretation `a`,
with `ha`, represents their forward maps. The chart input uses the rank equalities
`ranks` to type the invertible matrices `G` that preserve the primitive operations.
`overlap` is the transition equation on the actual double overlaps, and `generator`
is the square with the original rectangular edge matrices. Both descended diagram
laws and the target relations are constructed in `originalChartWholeHomEquiv`. -/
def originalChartWholeComparison :=
  (D.originalChartWholeHomEquiv E shape a α ha q)
    (D.originalChartLocalComparison E (PolynomialCandidateCommonShape.quiverOfEq shape) a ranks α ha q G overlap generator)

/-- The actual local reader recovers all the compatible endpoint data and
generator squares from the whole comparison constructed from the chart GL. -/
theorem originalChartWholeComparison_recovers :
    (D.originalChartWholeHomEquiv E shape a α ha q).symm
      (D.originalChartWholeComparison E shape a α ha q ranks G overlap generator) =
      D.originalChartLocalComparison E (PolynomialCandidateCommonShape.quiverOfEq shape) a ranks α ha q G overlap generator :=
  (D.originalChartWholeHomEquiv E shape a α ha q).left_inv
    (D.originalChartLocalComparison E (PolynomialCandidateCommonShape.quiverOfEq shape) a ranks α ha q G overlap generator)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
