import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateResidualAtFrame
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedVertexMatrices

/-! # The original two affine chart arrays on the common refinement

## Implementation notes

No new choice of frames is made. The right leg supplies
all target sorts before the given translation is applied.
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

local notation "coverDE" => D.comparisonCover F
local notation "src" => D.sourceFrame F

/-- Theorem 8.6. On the common refinement of the two recorded
objects, impose just the two families of primitive coefficient equations. -/
abbrev ResidualChart (z : P.shape.Vertex) (r : (coverDE).I₀) :=
  letI : IsAffine ((coverDE).X r) := member_isAffine (affineAtlasCover D.U) (affineAtlasCover F.U) r
  ResidualGL (m := P.rank z) (n := Q.rank (ρ.obj z))
    (S := P.theory z) (U := Q.theory (ρ.obj z))
    (P.degree z) (Q.degree (ρ.obj z)) (D.evaluate.val.model z)
    (F.evaluate.val.model (ρ.obj z)) (a z) coverDE (src z)
    (fun j => F.refinedFrame (R := coverDE)
      (right (affineAtlasCover D.U) (affineAtlasCover F.U)) j (ρ.obj z)) (ranks z) r

/-- Theorem 8.6. These coefficient solutions recover exactly all
the comparisons of the two pulled models, with the same GLs. -/
def residualChartEquiv (z : P.shape.Vertex) (r : (coverDE).I₀) :
    {E : D.ResidualChart F ρ a ranks z r ≃ D.ChartMatrices F ρ a ranks z r //
      ∀ G, (E G).matrices = G.val} :=
  letI : IsAffine ((coverDE).X r) := member_isAffine (affineAtlasCover D.U) (affineAtlasCover F.U) r
  residualAtFrame (m := P.rank z) (n := Q.rank (ρ.obj z))
    (S := P.theory z) (U := Q.theory (ρ.obj z))
    (P.degree z) (Q.degree (ρ.obj z)) (D.evaluate.val.model z)
    (F.evaluate.val.model (ρ.obj z)) (a z) coverDE (src z)
    (fun j => F.refinedFrame (R := coverDE)
      (right (affineAtlasCover D.U) (affineAtlasCover F.U)) j (ρ.obj z)) (ranks z) r
    (D.targetFrame F ρ a ranks z) rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAffineCandidate
