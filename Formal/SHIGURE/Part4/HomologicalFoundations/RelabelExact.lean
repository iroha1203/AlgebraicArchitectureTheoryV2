import Formal.SHIGURE.Part4.HomologicalFoundations.ThirdContract

/-! # Exactness from a first extra degeneracy (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Relabel
open CategoryTheory
universe u

open AlgebraicTopology AlternatingFaceMapComplex Opposite Simplicial
variable {R : Type u} [CommRing R] (X : SimplicialObject (ModuleCat.{u} R))

/-- Cancellation between the noninitial faces and the preceding
differential gives a primitive of every cycle. -/
theorem first_exact (n : ℕ) (s : X _⦋n+1⦌ ⟶ X _⦋n+2⦌)
    (t : X _⦋n⦌ ⟶ X _⦋n+1⦌)
    (h0 : s ≫ X.δ (0 : Fin (n+3)) = 𝟙 _)
    (hp : ∀ i : Fin (n+2), s ≫ X.δ i.succ = X.δ i ≫ t) :
    Function.Exact (objD X (n+1)).hom (objD X n).hom := by
  apply Third.exact_signed _ _ s (-t) 0 (d_squared X n)
  simp only [objD, Preadditive.comp_sum, Preadditive.sum_comp, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp]
  rw [Fin.sum_univ_succ]
  simp only [h0, hp, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one,
    neg_smul, Preadditive.comp_neg, smul_neg]
  exact add_comm _ _

/-- At the first vertex the second face factors through the augmentation. -/
theorem initial_exact {M : ModuleCat.{u} R} (e : X _⦋0⦌ ⟶ M)
    (s : X _⦋0⦌ ⟶ X _⦋1⦌) (t : M ⟶ X _⦋0⦌)
    (he : X.δ (0 : Fin 2) ≫ e = X.δ (1 : Fin 2) ≫ e)
    (h0 : s ≫ X.δ (0 : Fin 2) = 𝟙 _)
    (h1 : s ≫ X.δ (1 : Fin 2) = e ≫ t) :
    Function.Exact (objD X 0).hom e.hom := by
  apply Third.exact_signed _ _ s (-t) 0
  · simp [objD, Fin.sum_univ_two, he]
  · simp [objD, Fin.sum_univ_two, h0, h1, add_comm]

end SHIGURE.Transitivity.Relabel
