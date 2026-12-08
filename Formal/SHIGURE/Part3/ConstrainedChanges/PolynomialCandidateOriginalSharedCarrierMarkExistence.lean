import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalSharedCarrierMarkCompatibility
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSharedCarrierPolynomialMarkExistence

/-! # Existence and original local components of the shared module mark -/

universe u v

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (z : P.shape.Vertex) (s : (P.signature z).SortType)
    (identity : D.OriginalCarrierOverlapOne z s)

include identity in
/-- The actual shared mark exists on the original globally descended
carrier, with its precise original local maps and vertex counit. -/
theorem originalIdentityCarrierMark_exists :
    ∃ e : (D.globalModel z).str.carrier s ≅ Marked.freeModuleSheaf T.left (P.rank z s),
      ∀ r : cover.I₀, (Scheme.Modules.pullback (cover.f r)).mapIso e =
        polynomialDescendedLocalCarrierIso (P.equation z) (P.rank z) (P.degree z).toSheaf
          cover (D.vertexData z) r s ≪≫ D.originalSharedLocalMark z s r :=
  polynomialCarrierMark_exists (P.equation z) (P.rank z) (P.degree z).toSheaf
    cover (D.vertexData z) s (Marked.freeModuleSheaf T.left (P.rank z s))
    (freeModuleSheaf_quasiCoherent T.left (P.rank z s)) (D.originalSharedLocalMark z s)
    (D.originalSharedLocalMark_compatible z s identity)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
