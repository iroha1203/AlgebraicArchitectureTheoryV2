import Formal.SHIGURE.Part5.Arithmetic.BasedHarmonic
import Formal.SHIGURE.Part5.Arithmetic.BasedRecover

/-!
# 定理C.5　調和射影と各素数冪による整数判定

## Implementation notes

実係数と各素数冪への拡張に同じ整数コサイクルを送る。調和射影には任意の内積を使い、判定する法は指定整数基底の転置で計算する。合同解は各係数で別々に取れる。
-/

open Matrix CategoryTheory
universe u
noncomputable section
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic

variable {U V W : Type*}
    [NormedAddCommGroup U] [NormedAddCommGroup V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ U] [InnerProductSpace ℝ V] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (C : CochainComplex (ModuleCat.{u} ℤ) ℤ) (n : ℤ)
    (i : (changeRing C ℝ).X (n-1) ≃ₗ[ℝ] U)
    (j : (changeRing C ℝ).X n ≃ₗ[ℝ] V)
    (k : (changeRing C ℝ).X (n+1) ≃ₗ[ℝ] W)
    (a : Module.Basis I ℤ (C.X (n-1))) (b : Module.Basis J ℤ (C.X n))
    (z : LinearMap.ker (C.d n (n+1)).hom)

/-- 定理C.5 の同値。付録 C.5 の任意の内積と有限整数基底について、
元の整数微分に関する存在条件を調和射影と商環における実際の類で判定する。 -/
theorem integral_iff_harmonic_and_residues :
    (∃ x, (C.d (n-1) n).hom x = z.val) ↔
      harmonicPart C n i j k z = 0 ∧
      ∀ p α : ℕ, p.Prime → 0 < α → p ^ α ∣ modulus (differential C n a b) →
        ¬ p ^ (α + 1) ∣ modulus (differential C n a b) →
        classOf (changeRing C (ZMod (p ^ α))) n (extendCycle C n (ZMod (p ^ α)) z) = 0 := by
  rw [harmonicPart_zero_iff, ← class_zero_iff_real_and_prime_powers C n a b z,
    classOf_eq_zero_iff]
  rfl

/-- 定理C.5 で法が 1 のとき、判定には調和射影の零性のみが残る。 -/
theorem integral_iff_harmonic_of_one (h : modulus (differential C n a b) = 1) :
    (∃ x, (C.d (n-1) n).hom x = z.val) ↔ harmonicPart C n i j k z = 0 := by
  rw [harmonicPart_zero_iff, ← class_zero_iff_real_of_modulus_one C n a b z h,
    classOf_eq_zero_iff]
  rfl

/-- 定理C.5 の調和射影の零性と各素数冪で与えた解から、整数複体での修復を復元する。 -/
theorem recover_of_harmonic
    (s : ∀ p : (modulus (differential C n a b)).primeFactors,
      (changeRing C (ZMod (primePart (modulus (differential C n a b)) p))).X (n-1))
    (h : harmonicPart C n i j k z = 0)
    (hs : ∀ p, let R := ZMod (primePart (modulus (differential C n a b)) p)
      ((changeRing C R).d (n-1) n).hom (s p) = (extendCycle C n R z).val) :
    (C.d (n-1) n).hom (recoverCochain C n a b z s) = z.val :=
  recoverCochain_spec C n a b z s ((harmonicPart_zero_iff C n i j k z).mp h) hs

end SHIGURE.IntegerRegulator
