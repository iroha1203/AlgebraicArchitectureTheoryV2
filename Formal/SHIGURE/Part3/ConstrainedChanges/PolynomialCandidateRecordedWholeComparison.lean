import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedGeneratorMatrices

/-! # Whole execution comparison from the recorded matrices

## Implementation notes

For Theorem 8.6, use the comparison on the full quotient and verify
that its restriction to a common chart is the supplied GL element.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAffineCandidate

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidateGlobalHom
open PolynomialCandidatePointPairwise PolynomialCandidatePointPairwise.RawPairwiseGL
open PolynomialCandidateComparisonFrames PolynomialCandidateCommonRefinement

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k} {T : Over (Spec (.of k))}
    (D : MarkedAffineCandidate P T) (F : MarkedAffineCandidate Q T)
    (ρ : P.shape.Vertex ⥤q Q.shape.Vertex)
    (h : OriginalRestrictedRelations F.evaluate.val ρ)
    (a : ∀ z : P.shape.Vertex, Interpretation (P.theory z) (Q.theory (ρ.obj z)))
    (α : ∀ z : P.shape.Vertex, P.theory z ≅ Q.theory (ρ.obj z))
    (ha : ∀ z, Theory.ofInterpretation (a z) = (α z).hom)
    (q : ∀ e : P.shape.Edge, Theory.ofInterpretation (P.interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation (Q.interpretation (targetEdge ρ e)))
    (ranks : ∀ z s, Q.rank (ρ.obj z) ((a z).onSort s) = P.rank z s)

open PolynomialCandidateRefinedEndpointGL

local notation "R" => D.comparisonCover F

/-- In Theorem 8.6 the original theory component and all mixed
generator equations classify isomorphisms on the path quotient. -/
def wholeComparisonEquiv :
    D.DiagramMatrices F ρ a α ha q ranks ≃
    IndependentOriginalWholeHom D.evaluate.val F.evaluate.val D.evaluate.property ρ h α :=
  (D.diagramMatricesEquiv F ρ a α ha q ranks).trans (D.vertexComparisonEquiv F ρ h a α ha q)

/-- This restriction lemma for Theorem 8.6 recovers both directions
of the input GL in the original frames of the common cover. -/
theorem wholeComparisonEquiv_recovers (G : D.DiagramMatrices F ρ a α ha q ranks)
    (z : P.shape.Vertex) (r : (R).I₀) :
    (readIndependentEndpoint D.evaluate.val F.evaluate.val D.evaluate.property ρ h a α ha
      (D.wholeComparisonEquiv F ρ h a α ha q ranks G) z).pullback ((R).f r) =
        ((G.val z).val r).evaluate := by
  have h₁ := D.vertexComparisonEquiv_endpoint F ρ h a α ha q
    (D.diagramMatricesEquiv F ρ a α ha q ranks G) z
  exact (congrArg (fun e => e.pullback ((R).f r)) h₁).trans
    (D.vertexMatricesEquiv_recovers F ρ a ranks z (G.val z) r)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAffineCandidate
