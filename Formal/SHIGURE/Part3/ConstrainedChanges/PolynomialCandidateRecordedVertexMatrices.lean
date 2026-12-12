import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedComparisonFrames
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRefinedEndpointMatrix
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRefinedEndpointGL

/-! # Full vertex matrices on the actual common refinement

## Implementation notes

Theorem 8.6 compares the two local presentations using invertible
matrices. The original double-overlap equations imply effective
descent by Proposition 7.9 and conversely are read off the pullbacks.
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

/-- Definition 8.5 requires a preserving invertible matrix at each
vertex over each common chart, with the given translated rank. -/
abbrev ChartMatrices (z : P.shape.Vertex) (r : (R).I₀) :=
  ChartGL (D.evaluate.val.model z) (F.evaluate.val.model (ρ.obj z)) (a z) R (src z) (dst z) r

/-- In Theorem 8.6 the two given covers impose actual ordered matrix
products on the double overlaps of the common refinement. -/
abbrev VertexMatrices (z : P.shape.Vertex) :=
  {G : ∀ r, D.ChartMatrices F ρ a ranks z r //
    MatrixCompatible R (D.evaluate.val.model z) (F.evaluate.val.model (ρ.obj z)) (a z)
      (src z) (dst z) G}

/-- The vertex step of Theorem 8.6 applies the endpoint equivalence
of Proposition 7.9 to those same preserving matrix families. -/
def vertexMatricesEquiv (z : P.shape.Vertex) :
    D.VertexMatrices F ρ a ranks z ≃
      SheafPolynomialEndpointIso (a z) (D.evaluate.val.model z) (F.evaluate.val.model (ρ.obj z)) :=
  (Equiv.subtypeEquiv (Equiv.refl _) (matrixCompatible_iff R
    (D.evaluate.val.model z) (F.evaluate.val.model (ρ.obj z)) (a z) (src z) (dst z))).trans
    (endpointEquiv (D.evaluate.val.model z) (F.evaluate.val.model (ρ.obj z)) (a z) R (src z) (dst z))

/-- For the generator and pin equations in Theorem 8.6, recover the
given local maps by restriction along the original refinement arrows. -/
theorem vertexMatricesEquiv_recovers (z : P.shape.Vertex)
    (G : D.VertexMatrices F ρ a ranks z) (r : (R).I₀) :
    (D.vertexMatricesEquiv F ρ a ranks z G).pullback ((R).f r) = (G.val r).evaluate :=
  endpointEquiv_recovers (D.evaluate.val.model z) (F.evaluate.val.model (ρ.obj z)) (a z)
    R (src z) (dst z) ⟨G.val, (matrixCompatible_iff R _ _ _ _ _ G.val).mp G.property⟩ r

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAffineCandidate
