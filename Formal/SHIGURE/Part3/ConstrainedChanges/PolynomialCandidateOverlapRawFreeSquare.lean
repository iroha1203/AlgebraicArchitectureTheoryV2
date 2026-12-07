import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOverlapRawFramePullback

/-! # Transport of a free-carrier square to the actual overlap -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointOverlap
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open RealizationFamilies

/-- The original module square is recovered by cancellation of the actual
frames at its source and target. -/
theorem rawFrameSquare_iff {C : Type*} [Category C]
    {A B A' B' E F : C} (a : E ≅ A) (b : F ≅ B) (a' : E ≅ A') (b' : F ≅ B')
    (H : A ⟶ B) (K : A' ⟶ B') (p : A ⟶ A') (q : B ⟶ B') :
    H ≫ q = p ≫ K ↔
      (a.hom ≫ H ≫ b.inv) ≫ (b.hom ≫ q ≫ b'.inv) =
        (a.hom ≫ p ≫ a'.inv) ≫ (a'.hom ≫ K ≫ b'.inv) := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  constructor
  · intro h
    simpa only [Category.assoc] using congrArg (fun f => a.hom ≫ f ≫ b'.inv) h
  · intro h
    apply (cancel_epi a.hom).1
    apply (cancel_mono b'.inv).1
    simpa only [Category.assoc] using h

/-- Pull a rectangular map of free sheaves back in the canonical
source and target frames, with the two ranks kept independently. -/
def canonicalFreePull {X Y : Scheme.{u}} (f : Y ⟶ X) (m n : ℕ)
    (H : Marked.freeModuleSheaf X m ⟶ Marked.freeModuleSheaf X n) :
    Marked.freeModuleSheaf Y m ⟶ Marked.freeModuleSheaf Y n :=
  (freeModuleSheafPullbackIso f m).inv ≫ (Scheme.Modules.pullback f).map H ≫
    (freeModuleSheafPullbackIso f n).hom

/-- A square between free-carrier maps can be pulled back without
changing its multiplication order or its rectangular maps. -/
theorem canonicalFreePull_comp {X Y : Scheme.{u}} (f : Y ⟶ X) {l m n : ℕ}
    (H : Marked.freeModuleSheaf X l ⟶ Marked.freeModuleSheaf X m)
    (K : Marked.freeModuleSheaf X m ⟶ Marked.freeModuleSheaf X n) :
    canonicalFreePull f l n (H ≫ K) =
      canonicalFreePull f l m H ≫ canonicalFreePull f m n K := by
  simp only [canonicalFreePull, Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

/-- The Γ–Spec pullback of a normalized affine GL component is exactly
the original Γ-valued automorphism of the actual free carrier. -/
theorem canonicalFreePull_specGL {Y : Scheme.{u}} {sig : Signature.{u}}
    (rank : sig.SortType → ℕ) (G : PolynomialBasisFamily Γ(Y, ⊤) rank)
    (s : sig.SortType) :
    canonicalFreePull Y.toSpecΓ (rank s) (rank s)
        (polynomialBasisSheafAutomorphismMulEquiv (Spec (.of Γ(Y, ⊤))) rank
          (PolynomialBasisFamily.mapRing
            (Scheme.ΓSpecIso (.of Γ(Y, ⊤))).commRingCatIsoToRingEquiv.symm.toRingHom G) s).hom =
      (polynomialBasisSheafAutomorphismMulEquiv Y rank G s).hom := by
  let G₀ := PolynomialBasisFamily.mapRing
    (Scheme.ΓSpecIso (.of Γ(Y, ⊤))).commRingCatIsoToRingEquiv.symm.toRingHom G
  have scalar : PolynomialBasisFamily.mapRing Y.toSpecΓ.appTop.hom G₀ = G := by
    funext v
    apply Units.ext
    funext i j
    change Y.toSpecΓ.appTop.hom
      ((Scheme.ΓSpecIso (.of Γ(Y, ⊤))).commRingCatIsoToRingEquiv.symm (G v i j)) = G v i j
    rw [Scheme.toSpecΓ_appTop]
    exact (Scheme.ΓSpecIso (.of Γ(Y, ⊤))).commRingCatIsoToRingEquiv.apply_symm_apply _
  have read := congrFun (polynomialBasisSheafAutomorphism_pullback Y.toSpecΓ rank G₀) s
  rw [scalar] at read
  exact (congrArg Iso.hom read).symm

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointOverlap
