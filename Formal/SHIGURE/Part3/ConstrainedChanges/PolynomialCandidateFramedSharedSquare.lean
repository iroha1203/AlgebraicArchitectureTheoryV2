import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedSharedGlue
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSharedMatrixSquare
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeDescent

/-! # Shared generators commute with the descended frames

## Implementation notes

Theorem 8.6 requires the same shared basis on the two ends of each
declared shared occurrence. We check the exact square after restriction
to each affine member using the two independent vertex counits.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FramedNativeAtlas

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open PolynomialCandidateComparisonFrames PolynomialCandidatePointPairwise PolynomialCandidatePointPairwise.RawPairwiseGL
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {X : Scheme.{u}} {U : X.AffineOpenCover} (B : FramedNativeAtlas P (affineAtlasCover U))

/-- The extracted matrix condition gives the original shared square in
the supplied chart frames, including rank zero. -/
theorem chartSharedSquare (shared : ∀ r, B.Shared r) (r : U.I₀)
    (e : P.shape.Edge) (s : (P.signature e.1).SortType) (hs : s ∈ P.sharedSorts e) :
    (B.frame r e.1 s).hom ≫ (B.edge r e).onSort s =
      (rankFrame (P.sharedRanks e s hs) (B.frame r e.2.1 ((P.interpretation e).onSort s))).hom :=
  IndependentMarkedDiagram.specFramedShared_square (R := U.X r) (S := P.theory e.1) (T := P.theory e.2.1)
    (m := P.rank e.1) (n := P.rank e.2.1) (P.degree e.1) (P.degree e.2.1)
    (B.model r e.1) (B.model r e.2.1) (B.frame r e.1) (B.frame r e.2.1)
    (P.interpretation e) (B.edge r e) (P.sharedSorts e) (P.sharedRanks e) (shared r e) s hs

/-- Transport the two frames and the generator across the two counits. -/
private theorem square_paste {Y : Scheme.{u}} {m n : ℕ} {M N M' N' : Y.Modules}
    (a : Marked.freeModuleSheaf Y m ≅ M) (b : Marked.freeModuleSheaf Y n ≅ N)
    (a' : Marked.freeModuleSheaf Y m ≅ M') (b' : Marked.freeModuleSheaf Y n ≅ N')
    (u : M ≅ M') (v : N ≅ N') (H : M ⟶ N) (K : M' ⟶ N') (same : n = m)
    (ha : a ≪≫ u = a') (hb : b ≪≫ v = b') (h : H = u.hom ≫ K ≫ v.inv)
    (square : a'.hom ≫ K = (rankFrame same b').hom) :
    a.hom ≫ H = (rankFrame same b).hom := by
  cases same
  cases ha
  cases hb
  simp only [rankFrame, eqToIso_refl, Iso.refl_trans, Iso.trans_hom, Category.assoc] at square ⊢
  rw [h, ← Category.assoc u.hom K, ← Category.assoc, square, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The shared equation on the base can be tested after pulling the
frames and the original generator to the common affine cover. -/
private theorem check_square {m n : ℕ} {M N : X.Modules}
    (a : Marked.freeModuleSheaf X m ≅ M) (b : Marked.freeModuleSheaf X n ≅ N)
    (H : M ⟶ N) (same : n = m) (hN : IsQuasiCoherentModule N)
    (h : ∀ r, (pullFreeFrame (U.f r) a).hom ≫ (Scheme.Modules.pullback (U.f r)).map H =
      (rankFrame same (pullFreeFrame (U.f r) b)).hom) :
    a.hom ≫ H = (rankFrame same b).hom := by
  apply quasiCoherentMap_eq_of_fppf (affineAtlasCover U) (freeModuleSheaf_quasiCoherent X m) hN
  intro r
  have hr := h r
  rw [← pullFrame_rankFrame] at hr
  apply (cancel_epi (freeModuleSheafPullbackIso (U.f r) m).inv).1
  simpa only [pullFreeFrame, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc] using hr

/-- The actual descended mixed generator carries the descended frame
to the shared target frame, with the prescribed rank correspondence. -/
theorem gluedFrame_comm (law : B.native.Laws) (shared : ∀ r, B.Shared r)
    (common : ∀ z s, IsOriginalSharedSort P z s →
      PolynomialFixedMarkCompatible (P.equation z) (P.rank z) (P.degree z).toSheaf (affineAtlasCover U)
        (B.native.vertex z) s (Marked.freeModuleSheaf X (P.rank z s))
        (freeModuleSheaf_quasiCoherent X (P.rank z s)) (B.chartFreeMark z s))
    (e : P.shape.Edge) (s : (P.signature e.1).SortType) (hs : s ∈ P.sharedSorts e) :
    (B.gluedFrame e.1 s (common _ _ (isOriginalSharedSource P e s hs))).hom ≫
      (B.native.descendedChange law e).onSort s =
      (rankFrame (P.sharedRanks e s hs) (B.gluedFrame e.2.1 ((P.interpretation e).onSort s)
        (common _ _ (isOriginalSharedTarget P e s hs)))).hom := by
  let t := (P.interpretation e).onSort s
  apply check_square (U := U) _ _ _ _ (((B.native.descendedModel e.2.1).carrierRank t).1.quasiCoherent)
  intro r
  have edge := (B.native.descendedChange_recovers law e r s).trans
    (polynomialMixedNormalizedLocalChange_onSort (P.equation e.1) (P.equation e.2.1)
      (P.rank e.1) (P.rank e.2.1) (P.degree e.1).toSheaf (P.degree e.2.1).toSheaf
      (affineAtlasCover U) (B.native.vertex e.1) (B.native.vertex e.2.1)
      (P.interpretation e) (B.native.edge e) r s)
  exact square_paste _ _ _ _ _ _ _ _ (P.sharedRanks e s hs)
    (B.gluedFrame_recovers e.1 s (common _ _ (isOriginalSharedSource P e s hs)) r)
    (B.gluedFrame_recovers e.2.1 t (common _ _ (isOriginalSharedTarget P e s hs)) r)
    edge (B.chartSharedSquare shared r e s hs)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FramedNativeAtlas
