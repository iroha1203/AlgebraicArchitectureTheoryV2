import Formal.SHIGURE.Part4.HomologicalFoundations.GridAlternating

/-! # A contractible simplicial direction in the resolution of C.1 -/

namespace SHIGURE.Transitivity.Grid
open CategoryTheory AlgebraicTopology AlternatingFaceMapComplex Opposite Simplicial
universe u
variable {R : Type u} [CommRing R] (X : SimplicialObject (ModuleCat.{u} R))
  (h : ∀ {a b} (f g : a ⟶ b), X.map f = X.map g)

include h in
/-- If all parallel simplicial operators agree, the two initial
faces cancel in the alternating complex. -/
theorem constant_zero : objD X 0 = 0 := by
  rw [objD, Fin.sum_univ_two]
  have e : X.δ (1 : Fin 2) = X.δ (0 : Fin 2) := h _ _
  rw [e]
  simp

include h in
/-- Every endomorphism of an ordinal acts by the identity. -/
private theorem parallel_id {a : SimplexCategoryᵒᵖ} (f : a ⟶ a) :
    X.map f = 𝟙 _ := (h _ (𝟙 a)).trans (X.map_id _)

include h in
/-- In positive degrees the first degeneracy contracts the alternating
complex when every pair of parallel operators agrees. -/
theorem constant_contraction (n : ℕ) :
    X.σ (0 : Fin (n+2)) ≫ objD X (n+1) + objD X n ≫ X.σ 0 = 𝟙 _ := by
  have h₁ (i : Fin (n+3)) : X.σ (0 : Fin (n+2)) ≫ X.δ i = 𝟙 _ := by
    unfold SimplicialObject.σ SimplicialObject.δ
    rw [← X.map_comp, parallel_id X h]
  have h₂ (i : Fin (n+2)) : X.δ i ≫ X.σ 0 = 𝟙 _ := by
    unfold SimplicialObject.σ SimplicialObject.δ
    rw [← X.map_comp, parallel_id X h]
  simp only [objD, Preadditive.comp_sum, Preadditive.sum_comp, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp, h₁, h₂]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one,
    neg_smul, Finset.sum_neg_distrib, add_assoc, neg_add_cancel, add_zero]

include h in
/-- Exactness in all positive degrees of this direction. -/
theorem constant_exact (n : ℕ) :
    Function.Exact (objD X (n+1)).hom (objD X n).hom := by
  intro x
  constructor
  · intro hx
    refine ⟨X.σ (0 : Fin (n+2)) x, ?_⟩
    have e := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (constant_contraction X h n)) x
    rw [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp, ModuleCat.hom_comp,
      LinearMap.comp_apply, LinearMap.comp_apply, hx, map_zero, add_zero] at e
    exact e
  · rintro ⟨y, rfl⟩
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (d_squared X n)) y

end SHIGURE.Transitivity.Grid
