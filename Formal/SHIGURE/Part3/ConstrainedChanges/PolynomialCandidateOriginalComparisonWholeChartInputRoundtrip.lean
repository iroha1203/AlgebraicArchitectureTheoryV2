import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonWhole
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonWholeChartGL

/-! # Recover the original input chart GLs after whole comparison evaluation -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (E : RawPairwiseGL Q T cover)
    (shape : P.shape = Q.shape)

/-- Match target vertices by shape equality when recovering the input matrices after gluing in
Theorem 8.6. -/
private abbrev comparisonQuiver := PolynomialCandidateCommonShape.quiverOfEq shape

variable
    (a : ∀ z : P.shape.Vertex, Interpretation (P.theory z) (Q.theory ((comparisonQuiver shape).obj z)))
    (α : ∀ z : P.shape.Vertex, P.theory z ≅ Q.theory ((comparisonQuiver shape).obj z))
    (ha : ∀ z, Theory.ofInterpretation (a z) = (α z).hom)
    (q : ∀ e : P.shape.Edge, Theory.ofInterpretation (P.interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation
        (Q.interpretation (PolynomialCandidateGlobalHom.targetEdge (comparisonQuiver shape) e)))

variable (ranks : ∀ z s, Q.rank ((comparisonQuiver shape).obj z) ((a z).onSort s) = P.rank z s)

variable
    (G : ∀ (z : P.shape.Vertex) (r : cover.I₀),
      ChartVertexGL D E r z ((comparisonQuiver shape).obj z) (a z) (ranks z))
    (overlap : ∀ z r l s, ChartVertexOverlapMatrix D E z ((comparisonQuiver shape).obj z)
      (a z) (ranks z) (G z) r l s)
    (generator : ∀ (e : P.shape.Edge) (r : cover.I₀),
      ChartGeneratorMatrixSquare D E r e (PolynomialCandidateGlobalHom.targetEdge (comparisonQuiver shape) e)
        (a e.1) (a e.2.1) (ranks e.1) (ranks e.2.1) (α e.1) (α e.2.1) (ha e.1) (ha e.2.1) (q e)
        (G e.1 r) (G e.2.1 r))

/-- Theorem 8.6 recovers the original GL after gluing. Definition 8.5 supplies
the common shape and specified theory components. The given GL satisfies
the original overlap and generator equations at the corresponding ranks. -/
theorem originalChartWholeComparison_readGL :
    D.originalWholeChartGL E shape a α ha
      (D.originalChartWholeComparison E shape a α ha q ranks G overlap generator) ranks = G := by
  let W := D.originalChartWholeComparison E shape a α ha q ranks G overlap generator
  let C := D.originalChartLocalComparison E (comparisonQuiver shape) a ranks α ha q G overlap generator
  have localRecovered : (D.originalChartWholeHomEquiv E shape a α ha q).symm W = C :=
    D.originalChartWholeComparison_recovers E shape a α ha q ranks G overlap generator
  funext z r
  apply (D.chartVertexActualEquiv E r z ((comparisonQuiver shape).obj z) (a z) (ranks z)).injective
  have atVertex := congrArg (fun c : PolynomialCandidateLocalGlobalHom.Local D.localDiagram E.localDiagram
    (comparisonQuiver shape) a α ha q => (c.val z).val r) localRecovered
  exact (D.originalWholeChartGL_endpoint E shape a α ha q W ranks z r).trans atVertex

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
