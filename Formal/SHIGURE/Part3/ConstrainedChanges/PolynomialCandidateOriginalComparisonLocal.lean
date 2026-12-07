import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonGeneratorSquare
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateLocalGlobalComparisons

/-! # Original chart data generate the exact compatible local comparison -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (E : RawPairwiseGL Q T cover)
    (ρ : P.shape.Vertex ⥤q Q.shape.Vertex)
    (a : ∀ z : P.shape.Vertex, Interpretation (P.theory z) (Q.theory (ρ.obj z)))
    (ranks : ∀ z s, Q.rank (ρ.obj z) ((a z).onSort s) = P.rank z s)
    (α : ∀ z : P.shape.Vertex, P.theory z ≅ Q.theory (ρ.obj z))
    (ha : ∀ z, Theory.ofInterpretation (a z) = (α z).hom)
    (q : ∀ e : P.shape.Edge, Theory.ofInterpretation (P.interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation (Q.interpretation (PolynomialCandidateGlobalHom.targetEdge ρ e)))
    (G : ∀ (z : P.shape.Vertex) (r : cover.I₀), ChartVertexGL D E r z (ρ.obj z) (a z) (ranks z))
    (overlap : ∀ z r l s, ChartVertexOverlapMatrix D E z (ρ.obj z) (a z) (ranks z) (G z) r l s)

local notation "target" => PolynomialCandidateGlobalHom.targetEdge ρ

/-- At each actual original vertex, matrix overlap laws yield a compatible
endpoint family for all prescribed tests of the two original descent data. -/
def originalChartLocalEndpoint (z : P.shape.Vertex) :
    PolynomialCandidateLocalEndpoint (P.equation z) (Q.equation (ρ.obj z))
      (P.rank z) (Q.rank (ρ.obj z)) (P.degree z).toSheaf (Q.degree (ρ.obj z)).toSheaf
      cover (D.vertexData z) (E.vertexData (ρ.obj z)) (a z) :=
  ⟨fun r => D.chartVertexEndpoint E r z (ρ.obj z) (a z) (ranks z) (G z r),
    (D.chartVertexEndpoint_compatible_iff_matrices E z (ρ.obj z) (a z) (ranks z) (G z)).2 (overlap z)⟩

/-- The original cross matrices and their geometric and generator equations
construct the exact local Hom consumed by whole comparison descent. -/
def originalChartLocalComparison
    (generator : ∀ (e : P.shape.Edge) (r : cover.I₀),
    ChartGeneratorMatrixSquare D E r e (target e) (a e.1) (a e.2.1)
      (ranks e.1) (ranks e.2.1) (α e.1) (α e.2.1) (ha e.1) (ha e.2.1) (q e)
      (G e.1 r) (G e.2.1 r)) :
    PolynomialCandidateLocalGlobalHom.Local D.localDiagram E.localDiagram ρ a α ha q := by
  refine ⟨D.originalChartLocalEndpoint E ρ a ranks G overlap, ?_⟩
  intro e r
  exact D.chartGeneratorRawSquare_of_matrix E r e (target e) (a e.1) (a e.2.1)
    (ranks e.1) (ranks e.2.1) (α e.1) (α e.2.1) (ha e.1) (ha e.2.1) (q e)
    (G e.1 r) (G e.2.1 r) (generator e r)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
