import Formal.SHIGURE.Part5.Diagnostics.LawSum
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Fintype.Sigma

/-!
# 系16.16a　ラベル付きセルの係数拡大

## Implementation notes

可視セルの型はラベルに依存する。全ラベルにわたる直積に同じセルを仮定できないため、添字を直和型にまとめてから有限個の座標とテンソル積を交換する。
-/

open CategoryTheory TensorProduct
universe u v w z r
noncomputable section
namespace SHIGURE.Diagnostic.Scalar
variable (𝕜 : Type r) [Field 𝕜] [CharZero 𝕜]

variable {I : Type u} (J : I → Type v) [Finite I] [∀ i, Finite (J i)]

/-- 系16.16a の各次数の座標の係数拡大。有限性は定義16.1 のラベルと各可視セルから得る。 -/
def coords : 𝕜 ⊗[ℚ] (∀ i, J i → ℚ) ≃ₗ[𝕜] (∀ i, J i → 𝕜) := by
  classical
  letI := Fintype.ofFinite I
  letI (i : I) := Fintype.ofFinite (J i)
  exact AlgebraTensorModule.congr (LinearEquiv.refl 𝕜 𝕜)
      (LinearEquiv.piCurry ℚ (fun i (_ : J i) => ℚ)).symm ≪≫ₗ
    TensorProduct.piScalarRight ℚ 𝕜 𝕜 (Σ i, J i) ≪≫ₗ
    LinearEquiv.piCurry 𝕜 (fun i (_ : J i) => 𝕜)

/-- 系16.16a の係数拡大で純テンソルの各値を計算する。 -/
theorem coords_tmul (t : 𝕜) (x : ∀ i, J i → ℚ) (i : I) (j : J i) :
    coords 𝕜 J (t ⊗ₜ[ℚ] x) i j = (x i j : 𝕜) * t := by
  classical
  rw [coords, LinearEquiv.trans_apply, LinearEquiv.trans_apply, AlgebraTensorModule.congr_tmul,
    piScalarRight_apply, piScalarRightHom_tmul]
  exact Rat.smul_def _ _

end SHIGURE.Diagnostic.Scalar
