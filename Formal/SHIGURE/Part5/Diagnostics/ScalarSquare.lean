import Formal.SHIGURE.Part5.Diagnostics.ScalarCells

/-!
# 系16.16a　係数を拡大した微分

## Implementation notes

有理数の純テンソル上で接続行列を照合し、加法性により全ての要素へ延長する。これにより核と像の係数拡大を同じ複体上で計算できる。
-/

open CategoryTheory TensorProduct
universe u v w z r
noncomputable section
namespace SHIGURE.Diagnostic.Scalar
variable (𝕜 : Type r) [Field 𝕜] [CharZero 𝕜]
variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {K : Cells.{z}} {T : Type w} (P : Input D K T)

/-- 系16.16a の係数拡大は定義16.1 の端点差を保つ。 -/
theorem expand_zero (x : 𝕜 ⊗[ℚ] ((P.complex ℚ).X 0)) :
    expandE 𝕜 P (AlgebraTensorModule.lTensor 𝕜 𝕜 ((P.complex ℚ).d 0 1).hom x) =
      (P.complex 𝕜).d 0 1 (expandV 𝕜 P x) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul t y =>
    change expandE 𝕜 P (t ⊗ₜ[ℚ] ((P.complex ℚ).d 0 1 y)) = _
    funext b c
    simp only [expandE_tmul,Input.d_zero,expandV_tmul,Rat.cast_sub, sub_mul]

/-- 系16.16a の係数拡大は定義16.1 の面の交代和を保つ。 -/
theorem expand_one (x : 𝕜 ⊗[ℚ] ((P.complex ℚ).X 1)) :
    expandF 𝕜 P (AlgebraTensorModule.lTensor 𝕜 𝕜 ((P.complex ℚ).d 1 2).hom x) =
      (P.complex 𝕜).d 1 2 (expandE 𝕜 P x) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul t y =>
    change expandF 𝕜 P (t ⊗ₜ[ℚ] ((P.complex ℚ).d 1 2 y)) = _
    funext b c
    simp only [expandF_tmul,Input.d_one,expandE_tmul,Rat.cast_add,Rat.cast_sub,add_mul,sub_mul]

end SHIGURE.Diagnostic.Scalar
