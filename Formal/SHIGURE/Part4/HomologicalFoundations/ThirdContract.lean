import Formal.SHIGURE.Part4.HomologicalFoundations.GridAlternating

/-! # Exactness from a last extra degeneracy (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Third
open CategoryTheory
universe u

open AlgebraicTopology AlternatingFaceMapComplex Opposite Simplicial
variable {R : Type u} [CommRing R]

/-- A contraction with either sign supplies primitives for cycles. -/
theorem exact_signed {L M N : ModuleCat.{u} R} (d : L ⟶ M) (e : M ⟶ N)
    (s : M ⟶ L) (t : N ⟶ M) (r : ℕ) (hd : d ≫ e = 0)
    (h : s ≫ d = e ≫ t + (-1 : ℤ)^r • 𝟙 M) : Function.Exact d.hom e.hom := by
  intro x
  constructor
  · intro hx
    refine ⟨(-1 : ℤ)^r • s.hom x, ?_⟩
    have eq := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) x
    rw [ModuleCat.hom_comp, ModuleCat.hom_add, ModuleCat.hom_comp,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hx, map_zero,
      zero_add] at eq
    change d.hom (s.hom x) = (-1 : ℤ)^r • x at eq
    rw [map_zsmul, eq, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  · rintro ⟨y, rfl⟩
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hd) y

variable (X : SimplicialObject (ModuleCat.{u} R))

/-- Earlier faces give the preceding differential. The last face supplies
the signed identity, including in characteristic two. -/
theorem last_exact (n : ℕ) (s : X _⦋n+1⦌ ⟶ X _⦋n+2⦌)
    (t : X _⦋n⦌ ⟶ X _⦋n+1⦌)
    (hp : ∀ i : Fin (n+2), s ≫ X.δ i.castSucc = X.δ i ≫ t)
    (hl : s ≫ X.δ (Fin.last (n+2)) = 𝟙 _) :
    Function.Exact (objD X (n+1)).hom (objD X n).hom := by
  apply exact_signed _ _ s t (n+2) (d_squared X n)
  simp only [objD, Preadditive.comp_sum, Preadditive.sum_comp, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp]
  rw [Fin.sum_univ_castSucc]
  simp only [hp, hl, Fin.val_castSucc, Fin.val_last]

/-- At degree zero the other face factors through the augmentation. -/
theorem vertex_exact {M : ModuleCat.{u} R} (e : X _⦋0⦌ ⟶ M)
    (s : X _⦋0⦌ ⟶ X _⦋1⦌) (t : M ⟶ X _⦋0⦌)
    (he : X.δ (0 : Fin 2) ≫ e = X.δ (1 : Fin 2) ≫ e)
    (hp : s ≫ X.δ (0 : Fin 2) = e ≫ t)
    (hl : s ≫ X.δ (1 : Fin 2) = 𝟙 _) :
    Function.Exact (objD X 0).hom e.hom := by
  apply exact_signed _ _ s t 1
  · simp [objD, Fin.sum_univ_two, he]
  · simp [objD, Fin.sum_univ_two, hp, hl]

end SHIGURE.Transitivity.Third
