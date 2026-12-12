import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedResidualVertex
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedGeneratorMatrices

/-! # Generator equations on primitive coefficient solutions

## Implementation notes

Each corner of a rectangular generator square uses the same
GL as the corresponding primitive and double-overlap equations.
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
local notation "src" => D.sourceFrame F
local notation "dst" => D.targetFrame F ρ a ranks

/-- Definition 8.5. Impose the mixed generator products on the
coefficient solutions, with both original legs of the refinement. -/
abbrev ResidualDiagram :=
  {G : ∀ z, D.ResidualVertex F ρ a ranks z //
    ∀ (e : P.shape.Edge) (r : (R).I₀),
    chartGeneratorMatrixSquare (α e.1) (α e.2.1) (ha e.1) (ha e.2.1)
      ((D.evaluate.val.edge e).pullback ((R).f r))
      ((F.evaluate.val.edge (targetEdge ρ e)).pullback ((R).f r)) (q e)
      (src e.1 r) (src e.2.1 r) (dst e.1 r) (dst e.2.1 r)
      ((G e.1).val r).val ((G e.2.1).val r).val}

/-- Theorem 8.6. Changing from residuals to preservation keeps
each factor of both products in the generator equations. -/
def residualDiagramEquiv :
    D.ResidualDiagram F ρ a α ha q ranks ≃ D.DiagramMatrices F ρ a α ha q ranks := by
  refine Equiv.subtypeEquiv (Equiv.piCongrRight (D.residualVertexEquiv F ρ a ranks)) ?_
  intro G
  simp only [Equiv.piCongrRight_apply, Pi.map_apply, residualVertexEquiv_entries]

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAffineCandidate
