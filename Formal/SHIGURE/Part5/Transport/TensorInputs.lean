import Formal.SHIGURE.Part2.Realizations.TensorCoefficientExtension

/-!
# 定理14.2　入力テンソル積の比較式

## Implementation notes

第4章の入力比較の逆向きを使う。全入力への係数の分配は多重線形性で
処理し、先頭位置を選ばない。零項演算でも係数は空積になる。
-/

universe u
noncomputable section
open CategoryTheory PiTensorProduct
open scoped TensorProduct BigOperators
namespace SHIGURE.Transport
open TensorRealization

variable {K : Type u} {R : Type u} [CommRing R] (M : K → ModuleCat.{u} R)
  (S : Type u) [CommRing S] [Algebra R S] (Γ : List K)

/-- すべての位置の係数を一か所に集める比較。元のテスト式(4.3)の入力側。 -/
theorem collect_coefficients (x : ∀ i : TensorPosition Γ, M i.1) (r : TensorPosition Γ → S) :
    letI : Fintype (TensorPosition Γ) := Fintype.ofFinite _
    (inputTensorBaseChange R M S Γ).symm (tprod S (fun i => r i ⊗ₜ[R] x i)) =
      (∏ i, r i) ⊗ₜ[R] tprod R x := by
  letI : Fintype (TensorPosition Γ) := Fintype.ofFinite _
  let y (i : TensorPosition Γ) : extendCarriers R M S i.1 := (1 : S) ⊗ₜ[R] x i
  have h : (fun i : TensorPosition Γ => r i ⊗ₜ[R] x i) = fun i => r i • y i := by
    funext i
    change r i ⊗ₜ[R] x i = r i • ((1 : S) ⊗ₜ[R] x i)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hy : tprod S y = inputTensorBaseChange R M S Γ ((1 : S) ⊗ₜ[R] tprod R x) :=
    (inputTensorBaseChange_unit_tprod R M S Γ x).symm
  rw [h, MultilinearMap.map_smul_univ, map_smul, hy, LinearEquiv.symm_apply_apply,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- 上の比較の逆は、任意の係数を一度だけ全入力へ作用させる。 -/
theorem distribute_coefficient (x : ∀ i : TensorPosition Γ, M i.1) (r : S) :
    inputTensorBaseChange R M S Γ (r ⊗ₜ[R] tprod R x) =
      r • tprod S (fun i => (1 : S) ⊗ₜ[R] x i) := by
  rw [← inputTensorBaseChange_unit_tprod R M S Γ x, ← map_smul (inputTensorBaseChange R M S Γ) r,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end SHIGURE.Transport
