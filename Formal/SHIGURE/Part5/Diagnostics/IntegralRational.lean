import Formal.SHIGURE.Part5.Diagnostics.ScalarTranspose
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# 構成16.28　ラベル付き可視セルの有理係数への拡張

## Implementation notes

定義16.1 の可視セルをラベルとセルの依存対で添字付けしたまま、整数基底
`visibleBasis` を有理数へ拡張する。次元の一致だけから同型を選ぶと、構成16.12 の
比較が各可視セルで与える値を保つ保証がない。そこで拡張した基底の座標を取り、
`LinearEquiv.piCurry` で診断複体の元の関数型に戻す。
-/

open Module
open scoped TensorProduct
noncomputable section
namespace SHIGURE.Diagnostic.Input

variable {I : Type*} (J : I → Type*) [Finite (Σ i, J i)]

/-- 構成16.28 の可視セル座標の有理化。添字の有限性は定義16.1 の有限ラベルと
有限セル系から得る。 -/
def rationalCoords : ℚ ⊗[ℤ] (∀ i, J i → ℤ) ≃ₗ[ℚ] (∀ i, J i → ℚ) :=
  ((visibleBasis ℤ J).baseChange ℚ).equivFun ≪≫ₗ LinearEquiv.piCurry ℚ (fun i (_ : J i) => ℚ)

/-- 構成16.28 の `rationalCoords` の純テンソルでの評価。定義16.1 の有限な
ラベル付き可視セルの各出現で、整数値に有理係数を掛ける。 -/
theorem rationalCoords_tmul (q : ℚ) (x : ∀ i, J i → ℤ) (i : I) (a : J i) :
    rationalCoords J (q ⊗ₜ[ℤ] x) i a = q * (x i a : ℚ) := by
  change ((visibleBasis ℤ J).baseChange ℚ).equivFun (q ⊗ₜ[ℤ] x) ⟨i, a⟩ = _
  rw [Basis.equivFun_apply, Basis.baseChange_repr_tmul, visibleBasis_repr, zsmul_eq_mul, mul_comm]

/-- 構成16.28 の `rationalCoords` と比較の可換性を示す API 補題。
構成16.12 の各次数の整数加群を `M` に取り、整数上と有理数上の読み出しの一致を
各可視セルで確認すれば、テンソル積全体で二つの有理線形写像が一致する。 -/
theorem rationalCoords_comp_baseChange {M : Type*} [AddCommGroup M]
    (f : M →ₗ[ℤ] (∀ i, J i → ℤ)) (g : M →ₗ[ℤ] (∀ i, J i → ℚ))
    (h : ∀ x i a, g x i a = (f x i a : ℚ)) :
    (rationalCoords J).toLinearMap.comp (f.baseChange ℚ) = g.liftBaseChange ℚ := by
  apply (LinearMap.liftBaseChangeEquiv (R := ℤ) (M := M) (N := ∀ i, J i → ℚ) ℚ).symm.injective
  ext x i a
  rw [LinearMap.liftBaseChangeEquiv_symm_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul,
    LinearEquiv.coe_coe, rationalCoords_tmul, one_mul, LinearMap.liftBaseChangeEquiv_symm_apply,
    LinearMap.liftBaseChange_one_tmul, h]

end SHIGURE.Diagnostic.Input
