import Formal.SHIGURE.Part5.Diagnostics.CellHomology
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# 系16.16a　一次コホモロジーの完全列と係数拡大

## Implementation notes

定義16.1 の複体から `D⁰ → Z¹ → H¹ → 0` を取り出す。最初の射には
`ShortComplex.moduleCatToCycles` を使い、終域を `classOf` の定義域に合わせる。
これにより別の商空間や代表元の選択を介さず、テンソル積の右完全性を適用できる。
この段階では有限次元性を使わない。系16.16a の実数体・複素数体に共通する
標数零の体の構造から、係数拡大に必要な有理数体上の代数構造を得る。
-/

open TensorProduct

universe u v r
noncomputable section
namespace SHIGURE.Diagnostic.Scalar

section
variable {Λ : Type v} [Field Λ] (D : CochainComplex (ModuleCat.{u} Λ) ℤ)

/-- 系16.16a の一次閉元への微分。定義16.1 の複体条件から像の閉性を得る。 -/
def toClosed : D.X 0 →ₗ[Λ] LinearMap.ker (D.d 1 2).hom :=
  (D.sc' 0 1 2).moduleCatToCycles

/-- 系16.16a の `toClosed` の計算補題。次数零の元を定義16.1 の微分で評価する。 -/
theorem toClosed_apply (x : D.X 0) : (toClosed D x).val = D.d 0 1 x := rfl

/-- 系16.16a の係数拡大に使う完全性。定義16.1 の類の零性判定から従う。 -/
theorem exact_classOf : Function.Exact (toClosed D) (classOf D 1) := by
  intro z
  rw [classOf_eq_zero_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, Subtype.ext hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, congrArg Subtype.val hx⟩

end

variable (𝕜 : Type r) [Field 𝕜] [CharZero 𝕜] (D : CochainComplex (ModuleCat.{u} ℚ) ℤ)

/-- 系16.16a の有理複体の係数拡大。類への射の全射性を `classOf_surjective` で
解消し、テンソル積の右完全性により一次閉元での完全性を得る。 -/
theorem exact_tensor :
    Function.Exact (AlgebraTensorModule.lTensor 𝕜 𝕜 (toClosed D))
      (AlgebraTensorModule.lTensor 𝕜 𝕜 (classOf D 1)) :=
  lTensor_exact 𝕜 (exact_classOf D) (classOf_surjective D 1)

/-- 系16.16a の標数零の体への係数拡大後も、定義16.1 の `classOf` の全射性が保たれる。 -/
theorem surjective_tensor :
    Function.Surjective (AlgebraTensorModule.lTensor 𝕜 𝕜 (classOf D 1)) :=
  LinearMap.lTensor_surjective 𝕜 (classOf_surjective D 1)

end SHIGURE.Diagnostic.Scalar
