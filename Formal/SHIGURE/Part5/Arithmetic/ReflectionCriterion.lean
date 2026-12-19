import Formal.SHIGURE.Part5.Arithmetic.ReflectionImage
import Formal.SHIGURE.Part5.Arithmetic.BasedCriterion

/-!
# 定理16.29　元の比較に対する三条件の同値

## Implementation notes

検査には核の基底の第一成分を使う。比較を忘れると整数像の検査対象が変わるため、対から取り出した元を閉元とする証明でも同じ F と M を用いる。添字全体での同値には基底の有限性を要しない。
-/

open Matrix CategoryTheory
universe u
noncomputable section
namespace SHIGURE.IntegerRegulator.Reflection
open SHIGURE.Diagnostic

/-- 定理16.29 の対の核の基底の型。積の係数作用を比較複体のものにそろえる。 -/
abbrev PairBasis {R : Type*} [CommRing R] {C D : CochainComplex (ModuleCat.{u} R) ℤ}
    (F : C ⟶ D) (n : ℤ) (L : Type*) := Module.Basis L R (block F n).ker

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
    {L : Type*} (e : PairBasis F n L)

/-- 定理16.29 の条件2と条件3。定理C.5 を基底対の第一成分に個別に適用する。 -/
theorem basis_iff_checks :
    (∀ l, (e l).val.1 ∈ LinearMap.range (C.d (n-1) n).hom) ↔
    ∀ l, let z := first F n (e l)
      harmonicPart C n i j k z = 0 ∧
      ∀ p α : ℕ, p.Prime → 0 < α → p ^ α ∣ modulus (differential C n a b) →
        ¬ p ^ (α + 1) ∣ modulus (differential C n a b) →
        classOf (changeRing C (ZMod (p ^ α))) n (extendCycle C n (ZMod (p ^ α)) z) = 0 :=
  forall_congr' fun l => integral_iff_harmonic_and_residues C n i j k a b (first F n (e l))

/-- 定理16.29 の条件1と条件3。指定された比較 F の整数核基底 e について判定する。 -/
theorem reflects_iff_checks :
    Reflects F n ↔ ∀ l, let z := first F n (e l)
      harmonicPart C n i j k z = 0 ∧
      ∀ p α : ℕ, p.Prime → 0 < α → p ^ α ∣ modulus (differential C n a b) →
        ¬ p ^ (α + 1) ∣ modulus (differential C n a b) →
        classOf (changeRing C (ZMod (p ^ α))) n (extendCycle C n (ZMod (p ^ α)) z) = 0 :=
  (reflects_iff_basis F n e).trans (basis_iff_checks F n i j k a b e)

end SHIGURE.IntegerRegulator.Reflection
