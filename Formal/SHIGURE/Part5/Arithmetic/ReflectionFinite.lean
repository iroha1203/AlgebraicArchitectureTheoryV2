import Formal.SHIGURE.Part5.Arithmetic.ReflectionCriterion
import Formal.SHIGURE.Part5.Arithmetic.ReflectionBasis

/-!
# 定理16.29　二項の整数基底からの有限検査

## Implementation notes

比較に依存する整数核の基底を入力の二項の基底から構成し、同じ比較に対する判定に直接渡す。核を有理化した基底では整数生成性を失う可能性がある。
-/

open Matrix CategoryTheory
universe u
noncomputable section
namespace SHIGURE.IntegerRegulator.Reflection
open SHIGURE.Diagnostic

variable {U V W : Type*}
    [NormedAddCommGroup U] [NormedAddCommGroup V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ U] [InnerProductSpace ℝ V] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {C D : CochainComplex (ModuleCat.{u} ℤ) ℤ} (F : C ⟶ D) (n : ℤ)
    (i : (changeRing C ℝ).X (n-1) ≃ₗ[ℝ] U)
    (j : (changeRing C ℝ).X n ≃ₗ[ℝ] V)
    (k : (changeRing C ℝ).X (n+1) ≃ₗ[ℝ] W)
    (a : Module.Basis I ℤ (C.X (n-1))) (b : Module.Basis J ℤ (C.X n))
    {K : Type*} [Finite K] (c : Module.Basis K ℤ (D.X (n-1)))

/-- 定理16.29。指定された比較について有限個の基底対の第一成分を検査すればよい。
二つの整数複体の有限自由性は必要な次数の基底に限定した。 -/
theorem reflects_iff_finite_checks :
    Reflects F n ↔ ∀ l, let z := first F n (kernelBasis F n b c l)
      harmonicPart C n i j k z = 0 ∧
      ∀ p α : ℕ, p.Prime → 0 < α → p ^ α ∣ modulus (differential C n a b) →
        ¬ p ^ (α + 1) ∣ modulus (differential C n a b) →
        classOf (changeRing C (ZMod (p ^ α))) n (extendCycle C n (ZMod (p ^ α)) z) = 0 :=
  reflects_iff_checks F n i j k a b (kernelBasis F n b c)

omit [DecidableEq J] in
/-- 定理16.29。指定比較の核基底を構成して、整数像条件を直接判定する。 -/
theorem reflects_iff_finite_range :
    Reflects F n ↔
      ∀ l, (kernelBasis F n b c l).val.1 ∈ LinearMap.range (C.d (n-1) n).hom :=
  reflects_iff_basis F n (kernelBasis F n b c)

end SHIGURE.IntegerRegulator.Reflection
