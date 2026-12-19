import Formal.SHIGURE.Part5.Diagnostics.ScalarKernel
import Formal.SHIGURE.Part5.Diagnostics.ScalarExact

/-!
# 系16.16a　閉元と微分像の係数拡大

## Implementation notes

平坦性で得た閉元の同型と零次の座標の同型を先に可換な図式にする。微分像を商に移すだけでは元の指定類との対応を追えないので、同じテンソル代表元で両方の核を比較する。
-/

open CategoryTheory TensorProduct
universe u v w z r
noncomputable section
namespace SHIGURE.Diagnostic.Scalar
variable (𝕜 : Type r) [Field 𝕜] [CharZero 𝕜]
variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {K : Cells.{z}} {T : Type w} (P : Input D K T)

/-- 系16.16a の係数拡大で閉元への微分も可換。零次の座標での可換性を使う。 -/
theorem expand_toClosed (x : 𝕜 ⊗[ℚ] ((P.complex ℚ).X 0)) :
    expandKer 𝕜 P (AlgebraTensorModule.lTensor 𝕜 𝕜 (toClosed (P.complex ℚ)) x) =
      toClosed (P.complex 𝕜) (expandV 𝕜 P x) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul t y =>
    apply Subtype.ext
    change (expandKer 𝕜 P (t ⊗ₜ[ℚ] toClosed (P.complex ℚ) y)).val = _
    rw [expandKer_tmul,toClosed_apply,toClosed_apply]
    exact expand_zero 𝕜 P (t ⊗ₜ[ℚ] y)

/-- 系16.16a の有理診断の微分像を係数拡大したものは拡大後の微分像に一致する。 -/
theorem expand_range (x : 𝕜 ⊗[ℚ] LinearMap.ker ((P.complex ℚ).d 1 2).hom) :
    x ∈ Set.range (AlgebraTensorModule.lTensor 𝕜 𝕜 (toClosed (P.complex ℚ))) ↔
    expandKer 𝕜 P x ∈ Set.range (toClosed (P.complex 𝕜)) := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_, (expand_toClosed 𝕜 P y).symm⟩
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := (expandV 𝕜 P).surjective y
    exact ⟨z,(expandKer 𝕜 P).injective ((expand_toClosed 𝕜 P z).trans hy)⟩

/-- 系16.16a の二つの一次類への射は同じ代表元で零になる。テンソル積の右完全性と
微分像の対応を使い、商の同型を構成するための同核条件を得る。 -/
theorem expand_zero_iff (x : 𝕜 ⊗[ℚ] LinearMap.ker ((P.complex ℚ).d 1 2).hom) :
    AlgebraTensorModule.lTensor 𝕜 𝕜 (classOf (P.complex ℚ) 1) x = 0 ↔
      classOf (P.complex 𝕜) 1 (expandKer 𝕜 P x) = 0 :=
  (exact_tensor 𝕜 (P.complex ℚ) x).trans ((expand_range 𝕜 P x).trans
    (exact_classOf (P.complex 𝕜) _).symm)

end SHIGURE.Diagnostic.Scalar
