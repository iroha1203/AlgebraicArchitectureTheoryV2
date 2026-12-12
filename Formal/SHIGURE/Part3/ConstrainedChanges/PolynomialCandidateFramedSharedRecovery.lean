import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedSharedSquare

/-! # Simultaneous descent and recovery of the shared frames

## Implementation notes

The shared equations and the restriction to each chart must concern
the same frame family. The existential statement exposes both properties
without expanding the carrier descent construction inside every mark.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FramedNativeAtlas

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open PolynomialCandidateComparisonFrames PolynomialCandidatePointPairwise PolynomialCandidatePointPairwise.RawPairwiseGL
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {X : Scheme.{u}} {U : X.AffineOpenCover} (B : FramedNativeAtlas P (affineAtlasCover U))


/-- Simultaneous shared-frame recovery and the edge equations use the
same descended carrier maps at every occurrence. -/
theorem exists_globalFrames (law : B.native.Laws) (shared : ∀ r, B.Shared r)
    (common : ∀ z s, IsOriginalSharedSort P z s →
      PolynomialFixedMarkCompatible (P.equation z) (P.rank z) (P.degree z).toSheaf (affineAtlasCover U)
        (B.native.vertex z) s (Marked.freeModuleSheaf X (P.rank z s))
        (freeModuleSheaf_quasiCoherent X (P.rank z s)) (B.chartFreeMark z s)) :
    ∃ frame : ∀ z s, IsOriginalSharedSort P z s →
        (Marked.freeModuleSheaf X (P.rank z s) ≅ (B.native.descendedModel z).str.carrier s),
      (∀ e : P.shape.Edge, ∀ s (hs : s ∈ P.sharedSorts e),
        (frame e.1 s (isOriginalSharedSource P e s hs)).hom ≫ (B.native.descendedChange law e).onSort s =
          (rankFrame (P.sharedRanks e s hs)
            (frame e.2.1 ((P.interpretation e).onSort s) (isOriginalSharedTarget P e s hs))).hom) ∧
      ∀ z s h r, pullFreeFrame (U.f r) (frame z s h) ≪≫
        polynomialDescendedLocalCarrierIso (P.equation z) (P.rank z) (P.degree z).toSheaf
          (affineAtlasCover U) (B.native.vertex z) r s = B.frame r z s := by
  refine ⟨fun z s h => B.gluedFrame z s (common z s h), ?_, ?_⟩
  · exact B.gluedFrame_comm law shared common
  · exact fun z s h r => B.gluedFrame_recovers z s (common z s h) r

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FramedNativeAtlas
