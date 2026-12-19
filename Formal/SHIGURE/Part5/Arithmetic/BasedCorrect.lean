import Formal.SHIGURE.Part5.Arithmetic.BasedError
import Formal.SHIGURE.Part5.Arithmetic.BasedBound

/-!
# 定理C.5　誤差への補題C.4 の適用

## Implementation notes

誤差の閉性には次の項の無ねじれ性を使う。調和射影が零の閉元として復元式に渡し、補題C.4 の整数元が中国剰余定理の代表を補正することを示す。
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
    (s : ∀ p : (modulus (differential C n a b)).primeFactors,
      (changeRing C (ZMod (primePart (modulus (differential C n a b)) p))).X (n-1))
    (hs : ∀ p, let R := ZMod (primePart (modulus (differential C n a b)) p)
      ((changeRing C R).d (n-1) n).hom (s p) = (extendCycle C n R z).val)

include hs in
/-- 定理C.5 の誤差 y に対し、元の閉元の調和射影の零性から y の調和射影の零性を導く。
次の項の無ねじれ性は本文の有限自由性から従う。 -/
theorem correction_of_harmonic [Module.IsTorsionFree ℤ (C.X (n+1))]
    (h : harmonicPart C n i j k z = 0) :
    ∃ y : LinearMap.ker (C.d n (n+1)).hom,
      y.val = errorCochain C n a b z s ∧ harmonicPart C n i j k y = 0 ∧
      (C.d (n-1) n).hom (repairCochain C n a b y) =
        (modulus (differential C n a b) : ℤ) • y.val ∧
      recoverCochain C n a b z s = crtCochain C n a b s + repairCochain C n a b y := by
  let y : LinearMap.ker (C.d n (n+1)).hom :=
    ⟨errorCochain C n a b z s, errorCochain_closed C n a b z s hs⟩
  have hy := (harmonicPart_zero_iff C n i j k y).mpr
    (errorCochain_real C n a b z s hs y rfl ((harmonicPart_zero_iff C n i j k z).mp h))
  exact ⟨y, rfl, hy, (repair_of_harmonic C n i j k a b y hy).2.1,
    recoverCochain_eq C n a b z s y rfl⟩

end SHIGURE.IntegerRegulator
