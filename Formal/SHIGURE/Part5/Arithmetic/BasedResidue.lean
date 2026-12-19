import Formal.SHIGURE.Part5.Arithmetic.BasedChange
import Formal.SHIGURE.Part5.Arithmetic.ResidueCriterion
import Mathlib.Data.Real.Basic

/-!
# 定理C.5　整数コホモロジーの実係数と素数冪係数による零判定

## Implementation notes

実係数と各素数冪係数の類を、定義16.1 の `classOf` で係数変更後の複体に取る。
商環の平坦性は仮定できないため、`extendCycle_zero_iff` で各複体の微分像を
個別に計算する。実係数での零性を使うと、この段階で内積を指定する必要がない。
-/

universe u
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (C : CochainComplex (ModuleCat.{u} ℤ) ℤ) (n : ℤ)
    (a : Module.Basis I ℤ (C.X (n-1))) (b : Module.Basis J ℤ (C.X n))
    (z : LinearMap.ker (C.d n (n+1)).hom)

/-- 定理C.5 のコホモロジーでの判定。付録 C.5 の隣接二項の有限整数基底と
任意の整数コサイクルを使う。素数と指数の条件は本文の `p^α ∥ g_n` であり、
添字の決定可能な等号は微分行列と補題C.4 の法の計算に使う。 -/
theorem class_zero_iff_real_and_prime_powers :
    classOf C n z = 0 ↔
      classOf (changeRing C ℝ) n (extendCycle C n ℝ z) = 0 ∧
      ∀ p α : ℕ, p.Prime → 0 < α → p ^ α ∣ modulus (differential C n a b) →
        ¬ p ^ (α + 1) ∣ modulus (differential C n a b) →
        classOf (changeRing C (ZMod (p ^ α))) n (extendCycle C n (ZMod (p ^ α)) z) = 0 := by
  rw [class_zero_iff_matrix C n a b, repair_iff_prime_powers _ _ ℝ]
  simp only [extendCycle_zero_iff C n a b]

/-- 定理C.5 の `g_n = 1` の場合。付録 C.5 の有限整数基底から計算した法が
1 なら、任意の整数コサイクルの類の消滅は実係数だけで判定できる。 -/
theorem class_zero_iff_real_of_modulus_one (h : modulus (differential C n a b) = 1) :
    classOf C n z = 0 ↔ classOf (changeRing C ℝ) n (extendCycle C n ℝ z) = 0 := by
  rw [class_zero_iff_matrix C n a b, repair_iff_of_one _ _ ℝ h,
    extendCycle_zero_iff C n a b]

end SHIGURE.IntegerRegulator
