import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSharedCarrierPolynomialMarkExistence
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedNativeAtlasCore
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentMarkedCharts

/-! # Effective descent of a shared frame on any native chart atlas

## Implementation notes

The shared sorts of Definition 8.5 have specified free frames. Express
the local frame against the pulled free module so its descent is an
instance of the same module comparison as for a polynomial vertex.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FramedNativeAtlas

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open PolynomialCandidateComparisonFrames PolynomialCandidatePointPairwise PolynomialCandidatePointPairwise.RawPairwiseGL
open SemanticChanges SemanticChanges.CompletionCandidates

/-- Inverting a recovered mark gives its frame in the pulled free basis. -/
private theorem frame_of_inverse {Y Z : Scheme.{u}} (g : Y ⟶ Z) {n : ℕ}
    {M : Z.Modules} {N : Y.Modules} (e : M ≅ Marked.freeModuleSheaf Z n)
    (u : (Scheme.Modules.pullback g).obj M ≅ N) (a : Marked.freeModuleSheaf Y n ≅ N)
    (h : (Scheme.Modules.pullback g).mapIso e =
      u ≪≫ a.symm ≪≫ (freeModuleSheafPullbackIso g n).symm) :
    pullFreeFrame g e.symm ≪≫ u = a := by
  change ((freeModuleSheafPullbackIso g n).symm ≪≫ ((Scheme.Modules.pullback g).mapIso e).symm) ≪≫ u = a
  rw [h]
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {X : Scheme.{u}} {U : X.AffineOpenCover} (B : FramedNativeAtlas P (affineAtlasCover U))
    (z : P.shape.Vertex) (s : (P.signature z).SortType)


/-- In the chart the common free module is reached by the inverse frame. -/
def chartFreeMark (r : U.I₀) :
    (B.model r z).str.carrier s ≅ (Scheme.Modules.pullback (U.f r)).obj (Marked.freeModuleSheaf X (P.rank z s)) :=
  (B.frame r z s).symm ≪≫ (freeModuleSheafPullbackIso (U.f r) (P.rank z s)).symm

variable (compatible : PolynomialFixedMarkCompatible (P.equation z) (P.rank z) (P.degree z).toSheaf (affineAtlasCover U)
    (B.native.vertex z) s (Marked.freeModuleSheaf X (P.rank z s)) (freeModuleSheaf_quasiCoherent X (P.rank z s)) (B.chartFreeMark z s))

/-- The global frame is the inverse of the effective free-module mark. -/
def gluedFrame : (Marked.freeModuleSheaf X (P.rank z s)) ≅ (B.native.descendedModel z).str.carrier s :=
  (polynomialMixedFixedCarrierMark (P.equation z) (P.rank z) (P.degree z).toSheaf (affineAtlasCover U)
    (B.native.vertex z) s (Marked.freeModuleSheaf X (P.rank z s)) (freeModuleSheaf_quasiCoherent X (P.rank z s))
    (B.chartFreeMark z s) compatible).symm

/-- The same vertex counit carries the restriction of the global frame
to the originally supplied affine frame. -/
theorem gluedFrame_recovers (r : U.I₀) :
    pullFreeFrame (U.f r) (B.gluedFrame z s compatible) ≪≫
      polynomialDescendedLocalCarrierIso (P.equation z) (P.rank z) (P.degree z).toSheaf (affineAtlasCover U)
        (B.native.vertex z) r s = B.frame r z s := by
  let e := polynomialMixedFixedCarrierMark (P.equation z) (P.rank z) (P.degree z).toSheaf (affineAtlasCover U)
    (B.native.vertex z) s (Marked.freeModuleSheaf X (P.rank z s)) (freeModuleSheaf_quasiCoherent X (P.rank z s))
    (B.chartFreeMark z s) compatible
  let u := polynomialDescendedLocalCarrierIso (P.equation z) (P.rank z) (P.degree z).toSheaf
    (affineAtlasCover U) (B.native.vertex z) r s
  exact frame_of_inverse (U.f r) e u (B.frame r z s) (polynomialMixedFixedCarrierMark_recovers (P.equation z) (P.rank z) (P.degree z).toSheaf (affineAtlasCover U)
    (B.native.vertex z) s (Marked.freeModuleSheaf X (P.rank z s)) (freeModuleSheaf_quasiCoherent X (P.rank z s))
    (B.chartFreeMark z s) compatible r)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FramedNativeAtlas
