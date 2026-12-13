import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonWholeChartGL

/-! # The original rectangular generator equations of a whole comparison -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (E : RawPairwiseGL Q T cover)
    (shape : P.shape = Q.shape)

/-- Identify corresponding generators via the shape equality of Definition 8.5 for the rectangular
matrix equation. -/
private abbrev comparisonQuiver := PolynomialCandidateCommonShape.quiverOfEq shape

variable
    (a : ∀ z : P.shape.Vertex, Interpretation (P.theory z) (Q.theory ((comparisonQuiver shape).obj z)))
    (α : ∀ z : P.shape.Vertex, P.theory z ≅ Q.theory ((comparisonQuiver shape).obj z))
    (ha : ∀ z, Theory.ofInterpretation (a z) = (α z).hom)
    (q : ∀ e : P.shape.Edge, Theory.ofInterpretation (P.interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation
        (Q.interpretation (PolynomialCandidateGlobalHom.targetEdge (comparisonQuiver shape) e)))

/-- Use the chart laws to type the whole comparisons whose naturality gives the generator squares in
Theorem 8.6. -/
private abbrev wholeChartComparison :=
  PolynomialCandidateGlobalHom.Whole D.localDiagram E.localDiagram (comparisonQuiver shape)
    D.originalPointLocalLaws E.originalPointLocalLaws
    (polynomialCandidateTargetRelations_of_commonShape shape E.localDiagram E.originalPointLocalLaws) α

variable (W : wholeChartComparison D E shape α)
    (ranks : ∀ z s, Q.rank ((comparisonQuiver shape).obj z) ((a z).onSort s) = P.rank z s)

/-- The actual local square of each original generator gives its rectangular
matrix equation in the same recovered source and target GLs. -/
theorem originalWholeChartGL_generator (e : P.shape.Edge) (r : cover.I₀) :
    ChartGeneratorMatrixSquare D E r e (PolynomialCandidateGlobalHom.targetEdge (comparisonQuiver shape) e)
      (a e.1) (a e.2.1) (ranks e.1) (ranks e.2.1) (α e.1) (α e.2.1) (ha e.1) (ha e.2.1) (q e)
      (D.originalWholeChartGL E shape a α ha W ranks e.1 r)
      (D.originalWholeChartGL E shape a α ha W ranks e.2.1 r) := by
  let C := (D.originalChartWholeHomEquiv E shape a α ha q).symm W
  refine D.chartGeneratorMatrixSquare_of_rawSquare E r e
    (PolynomialCandidateGlobalHom.targetEdge (comparisonQuiver shape) e) (a e.1) (a e.2.1)
    (ranks e.1) (ranks e.2.1) (α e.1) (α e.2.1) (ha e.1) (ha e.2.1) (q e)
    (D.originalWholeChartGL E shape a α ha W ranks e.1 r)
    (D.originalWholeChartGL E shape a α ha W ranks e.2.1 r) ?_
  let endpoint (z : P.shape.Vertex) := D.chartVertexEndpoint E r z ((comparisonQuiver shape).obj z)
    (a z) (ranks z) (D.originalWholeChartGL E shape a α ha W ranks z r)
  have endpoints : (endpoint e.1, endpoint e.2.1) = ((C.val e.1).val r, (C.val e.2.1).val r) :=
    Prod.ext (D.originalWholeChartGL_endpoint E shape a α ha q W ranks e.1 r)
      (D.originalWholeChartGL_endpoint E shape a α ha q W ranks e.2.1 r)
  exact Eq.mpr (congrArg (SheafPolynomialRawComparisonSquare (α e.1) (α e.2.1)
    (ha e.1) (ha e.2.1) (D.edge e r)
    (E.edge (PolynomialCandidateGlobalHom.targetEdge (comparisonQuiver shape) e) r) (q e)) endpoints)
    (C.property e r)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
