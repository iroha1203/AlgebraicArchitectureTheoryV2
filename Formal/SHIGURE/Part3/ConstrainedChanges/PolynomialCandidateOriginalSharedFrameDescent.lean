import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateActualSharedMark
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalSharedFrameReadback
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalFramedAtlas

/-! # The original shared frames satisfy the actual overlap squares

## Implementation notes

The common frame in each chart comes from one global frame. Taking
its inverse in the pulled module removes the free basis adjustment,
so the ordinary canonical transition square applies.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open PolynomialCandidatePointPairwise.RawPairwiseGL
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    (law : A.OriginalRelations) (U : Scheme.AffineOpenCover.{u,u} T.left)
    (tests : ∀ r, A.OriginalAffineTest (U.f r))
    (z : P.shape.Vertex) (s : (P.signature z).SortType) (hs : IsOriginalSharedSort P z s)

include hs in
/-- The supplied shared frame is compatible with the descent datum of
the same vertex for every source and target occurrence. -/
theorem originalFramedAtlas_sharedCompatible :
    PolynomialFixedMarkCompatible (P.equation z) (P.rank z) (P.degree z).toSheaf (affineAtlasCover U)
      ((A.originalFramedAtlas law U tests).native.vertex z) s (Marked.freeModuleSheaf T.left (P.rank z s))
      (freeModuleSheaf_quasiCoherent T.left (P.rank z s))
      ((A.originalFramedAtlas law U tests).chartFreeMark (U := U) z s) :=
  @actualMark_compatible T.left (affineAtlasCover U) (P.signature z) _ _ (P.LawName z) (P.equation z) (P.rank z) (P.degree z).toSheaf
    (A.model z) s (A.sharedFrame z s hs).inv
    ((A.originalFramedAtlas law U tests).chartFreeMark (U := U) z s)
    (A.originalFramedAtlas_freeMark law U tests z s hs)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
