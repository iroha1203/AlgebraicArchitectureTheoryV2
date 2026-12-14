import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonWholeChartGL

/-! # The original overlap equations of a whole comparison -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (E : RawPairwiseGL Q T cover)
    (shape : P.shape = Q.shape)

/-- Use the common shape to locate the target transitions in the overlap equation of Theorem 8.6. -/
private abbrev comparisonQuiver := PolynomialCandidateCommonShape.quiverOfEq shape

variable
    (a : ∀ z : P.shape.Vertex, Interpretation (P.theory z) (Q.theory ((comparisonQuiver shape).obj z)))
    (α : ∀ z : P.shape.Vertex, P.theory z ≅ Q.theory ((comparisonQuiver shape).obj z))
    (ha : ∀ z, Theory.ofInterpretation (a z) = (α z).hom)
    (q : ∀ e : P.shape.Edge, Theory.ofInterpretation (P.interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation
        (Q.interpretation (PolynomialCandidateGlobalHom.targetEdge (comparisonQuiver shape) e)))

/-- Use the chart laws to type comparisons over the given theories for the overlap test in Theorem
8.6. -/
private abbrev wholeChartComparison :=
  PolynomialCandidateGlobalHom.Whole D.localDiagram E.localDiagram (comparisonQuiver shape)
    D.originalPointLocalLaws E.originalPointLocalLaws
    (polynomialCandidateTargetRelations_of_commonShape shape E.localDiagram E.originalPointLocalLaws) α

variable (W : wholeChartComparison D E shape α)
    (ranks : ∀ z s, Q.rank ((comparisonQuiver shape).obj z) ((a z).onSort s) = P.rank z s)

include q in
/-- The same recovered GL satisfies the matrix equation on every original double overlap. -/
theorem originalWholeChartGL_overlap (z : P.shape.Vertex) :
    ∀ r l s, ChartVertexOverlapMatrix D E z ((comparisonQuiver shape).obj z) (a z) (ranks z)
      (D.originalWholeChartGL E shape a α ha W ranks z) r l s := by
  let C := (D.originalChartWholeHomEquiv E shape a α ha q).symm W
  have endpoints :
      (fun r => (D.chartVertexEndpoint E r z ((comparisonQuiver shape).obj z) (a z) (ranks z)
        (D.originalWholeChartGL E shape a α ha W ranks z r)).toChange) =
      (fun r => ((C.val z).val r).toChange) := by
    funext r
    exact congrArg (fun c : SheafPolynomialEndpointIso (a z) (D.model r z)
      (E.model r ((comparisonQuiver shape).obj z)) => c.toChange)
      (D.originalWholeChartGL_endpoint E shape a α ha q W ranks z r)
  apply (D.chartVertexEndpoint_compatible_iff_matrices E z ((comparisonQuiver shape).obj z)
    (a z) (ranks z) (D.originalWholeChartGL E shape a α ha W ranks z)).1
  rw [endpoints]
  exact (C.val z).property

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
