import Formal.SHIGURE.Part5.Transport.ScalarConstant
import Formal.SHIGURE.Part5.Transport.ScalarUnit

/-!
# 補題14.6a　制限と随伴の有理数モデル上での検査

## Implementation notes

定数 1 をもつ実現で余単位に 1/2 を渡す。この計算は、値を整数に限ることと
元の加群の作用を整数に制限することとの違いを示す。
-/

open CategoryTheory SHIGURE.SemanticChanges.TensorTheory
open scoped TensorProduct
noncomputable section
namespace SHIGURE.Transport.Multilinear.Constant

/-- 制限の関手に渡しても元の定数は変わらない。 -/
theorem restrict_one :
    ((restriction integers rational allowed).obj original).obj.designated () rfl = (1 : ℚ) :=
  rfl

/-- 余単位を係数 1/2 と実際の定数に適用すると 1/2 になる。 -/
theorem counit_half :
    letI : Algebra ℤ ℚ := rational.hom.toRingHom.toAlgebra
    ((adjunction integers allowed rational).counit.app original).hom.onSort false
      ((1 / 2 : ℚ) ⊗ₜ[ℤ] ((restriction integers rational allowed).obj original).obj.designated
        () rfl) = (1 / 2 : ℚ) := by
  have h := counit_apply integers allowed rational original false (1 / 2 : ℚ)
    (original.obj.designated () rfl)
  exact h.trans (mul_one (1 / 2 : ℚ))

end SHIGURE.Transport.Multilinear.Constant
