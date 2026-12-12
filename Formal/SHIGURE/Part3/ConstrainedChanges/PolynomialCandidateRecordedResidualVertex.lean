import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedResidualChart

/-! # All primitive and overlap equations at a vertex

## Implementation notes

Take the double overlap products directly on the arrays. The
comparison equivalence changes no matrix in these products.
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
    (ranks : ∀ z s, Q.rank (ρ.obj z) ((a z).onSort s) = P.rank z s)

open PolynomialCandidateRefinedEndpointGL

local notation "R" => D.comparisonCover F
local notation "src" => D.sourceFrame F
local notation "dst" => D.targetFrame F ρ a ranks

/-- Definition 8.5. The full vertex equations are the two
primitive tests and the ordered products on actual overlaps. -/
abbrev ResidualVertex (z : P.shape.Vertex) :=
  {G : ∀ r, D.ResidualChart F ρ a ranks z r //
    ∀ s, moduleMatrixCompatible R
      ((D.evaluate.val.model z).str.carrier s)
      ((F.evaluate.val.model (ρ.obj z)).str.carrier ((a z).onSort s))
      ((D.evaluate.val.model z).carrierRank s).1.quasiCoherent
      ((F.evaluate.val.model (ρ.obj z)).carrierRank ((a z).onSort s)).1.quasiCoherent
      (fun r => src z r s) (fun r => dst z r s) (fun r => (G r).val s)}

/-- Theorem 8.6. Read and reconstruct the entire vertex family,
retaining all its GLs on both charts of every overlap. -/
def residualVertexEquiv (z : P.shape.Vertex) :
    D.ResidualVertex F ρ a ranks z ≃ D.VertexMatrices F ρ a ranks z := by
  refine Equiv.subtypeEquiv (Equiv.piCongrRight
    (fun r => (D.residualChartEquiv F ρ a ranks z r).val)) ?_
  intro G
  unfold MatrixCompatible
  have eq := fun r => (D.residualChartEquiv F ρ a ranks z r).property (G r)
  simp only [Equiv.piCongrRight_apply, Pi.map_apply, eq]

/-- Theorem 8.6. The recovered vertex has the supplied entries. -/
theorem residualVertexEquiv_entries (z : P.shape.Vertex)
    (G : D.ResidualVertex F ρ a ranks z) (r : (R).I₀) :
    ((D.residualVertexEquiv F ρ a ranks z G).val r).matrices = (G.val r).val :=
  (D.residualChartEquiv F ρ a ranks z r).property (G.val r)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAffineCandidate
