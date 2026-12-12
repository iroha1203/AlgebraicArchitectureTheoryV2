import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedResidualDiagram

/-! # Read the same chart entries after the generator tests

## Implementation notes

The evaluation comparison acts on the actual GL family.
No generator condition changes an entry.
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
    (a : ∀ z : P.shape.Vertex, Interpretation (P.theory z) (Q.theory (ρ.obj z)))
    (α : ∀ z : P.shape.Vertex, P.theory z ≅ Q.theory (ρ.obj z))
    (ha : ∀ z, Theory.ofInterpretation (a z) = (α z).hom)
    (q : ∀ e : P.shape.Edge, Theory.ofInterpretation (P.interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation (Q.interpretation (targetEdge ρ e)))
    (ranks : ∀ z s, Q.rank (ρ.obj z) ((a z).onSort s) = P.rank z s)

open PolynomialCandidateRefinedEndpointGL

local notation "R" => D.comparisonCover F

/-- Theorem 8.6. The diagram comparison keeps the complete GL
array of the coefficient solution at every vertex and chart. -/
theorem residualDiagramEquiv_entries
    (G : D.ResidualDiagram F ρ a α ha q ranks) (z : P.shape.Vertex) (r : (R).I₀) :
    (((D.residualDiagramEquiv F ρ a α ha q ranks G).val z).val r).matrices =
      ((G.val z).val r).val :=
  D.residualVertexEquiv_entries F ρ a ranks z (G.val z) r

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAffineCandidate
