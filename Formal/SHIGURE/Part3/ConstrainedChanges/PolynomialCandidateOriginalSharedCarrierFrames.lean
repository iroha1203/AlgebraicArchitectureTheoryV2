import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalSharedCarrierMarkExistence

/-! # Frames on the same globally descended shared carriers -/

universe u v

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (z : P.shape.Vertex) (s : (P.signature z).SortType)
    (identity : D.OriginalCarrierOverlapOne z s)

/-- Choose the actual mark together with its original local readout. -/
noncomputable abbrev originalIdentityCarrierMark :=
  Classical.choose (D.originalIdentityCarrierMark_exists z s identity)

/-- The same mark returns the specified original chart frame through the
actual local carrier counit. -/
theorem originalIdentityCarrierMark_recovers (r : cover.I₀) :
    (Scheme.Modules.pullback (cover.f r)).mapIso (D.originalIdentityCarrierMark z s identity) =
      polynomialDescendedLocalCarrierIso (P.equation z) (P.rank z) (P.degree z).toSheaf
        cover (D.vertexData z) r s ≪≫ D.originalSharedLocalMark z s r :=
  Classical.choose_spec (D.originalIdentityCarrierMark_exists z s identity) r

/-- The frame on the generated global carrier is the inverse of the same
original mark. -/
noncomputable def originalIdentityCarrierFrame :=
  (D.originalIdentityCarrierMark z s identity).symm

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
