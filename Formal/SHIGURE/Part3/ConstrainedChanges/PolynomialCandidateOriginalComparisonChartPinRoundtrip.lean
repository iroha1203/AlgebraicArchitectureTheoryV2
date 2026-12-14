import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonWholePin
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonWholeChartInputRoundtrip

/-! # The original pin equations are retained after whole comparison evaluation -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates RealizationFamilies
open PolynomialCandidateComparisonFrames

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (E : RawPairwiseGL Q T cover)
    (shape : P.shape = Q.shape)

/-- Match vertices by shape equality for the matrix test of pin preservation after evaluation in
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

variable {l : ℕ} (z : P.shape.Vertex) (s : (P.signature z).SortType)
    (source : Marked.freeModuleSheaf T.left l ⟶ (D.globalModel z).str.carrier s)
    (target : Marked.freeModuleSheaf T.left l ⟶
      (E.globalModel ((comparisonQuiver shape).obj z)).str.carrier ((a z).onSort s))

/-- Evaluating original compatible chart matrices preserves a pin exactly
when that same input family satisfies the original local matrix equations.

Theorem 8.6 constructs the whole comparison from the original chart overlap and generator squares. The common shape and theory comparison of Definition 8.5 determine which endpoints the source and target pins use. -/
theorem originalChartWholeComparison_pin_iff_matrix :
    source ≫ ((D.originalWholeEndpoint E shape a α ha
      (D.originalChartWholeComparison E shape a α ha q ranks G overlap generator) z).onSort s).hom = target ↔
      ∀ r : cover.I₀,
        ((G z r).matrices s).val * freeChartLinearMapMatrixEquiv (Iso.refl _) (D.frame r z s)
          (D.originalChartPin r z s source) =
          freeChartLinearMapMatrixEquiv (Iso.refl _)
            (rankFrame (ranks z s) (E.frame r ((comparisonQuiver shape).obj z) ((a z).onSort s)))
            (E.originalChartPin r ((comparisonQuiver shape).obj z) ((a z).onSort s) target) := by
  have read := D.originalWholeChartPin_iff_matrix E shape a α ha q
    (D.originalChartWholeComparison E shape a α ha q ranks G overlap generator) ranks z s source target
  rw [D.originalChartWholeComparison_readGL E shape a α ha q ranks G overlap generator] at read
  exact read

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
