import Formal.SHIGURE.Part5.Arithmetic.BasedMinimum
import Formal.SHIGURE.Part5.Arithmetic.RepairSign

/-!
# 補題C.4　調和射影からの修復と分母の上界

## Implementation notes

選択した内積を用いるのは調和射影の零性を判定するときだけである。法のスペクトル表示は指定整数基底での転置を使い、任意の内積の随伴で代用すると整数性を保証できない。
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

/-- 補題C.4。調和射影が零の整数コサイクルについて、標準内積の非零固有値の積を
法とし、整数多項式から作った整数元と有理修復が所定の等式と分母の上界を満たす。 -/
theorem repair_of_harmonic (h : harmonicPart C n i j k z = 0) :
    let A := differential C n a b
    (modulus A : ℝ) =
      detPrime ((Aᵀ * A).map (Int.castRingHom ℝ)) (transpose_mul_self_posSemidef A).1 ∧
    (C.d (n-1) n).hom (repairCochain C n a b z) = (modulus A : ℤ) • z.val ∧
    ((changeRing C ℚ).d (n-1) n).hom (rationalRepairCochain C n a b z) =
      (extendCycle C n ℚ z).val ∧
    ∀ l : I, ((a.baseChange ℚ).equivFun (rationalRepairCochain C n a b z) l).den ∣
      modulus A := by
  have hz := (harmonicPart_zero_iff C n i j k z).mp h
  exact ⟨modulus_eq_detPrime _, d_repairCochain C n a b z hz,
    d_rationalRepairCochain C n a b z hz, rationalRepairCochain_den_dvd C n a b z⟩

end SHIGURE.IntegerRegulator
