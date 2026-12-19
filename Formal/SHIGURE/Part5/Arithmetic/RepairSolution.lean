import Formal.SHIGURE.Part5.Arithmetic.RepairChange
import Formal.SHIGURE.Part5.Arithmetic.RepairRational
import Formal.SHIGURE.Part5.Arithmetic.RepairTest

/-!
# 補題C.4　像上の有理解

## Implementation notes

整数の埋め込みを持つ可換環の上で可解なら、元の整数ベクトルだけから分母を制御した有理解を与えられる。実数上の可解性はその特別な場合である。
-/

open Matrix Polynomial
noncomputable section
namespace SHIGURE.IntegerRegulator

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] (A : Matrix J I ℤ)

/-- 補題C.4 の像上での有理解。整数の埋め込みを持つ環で可解な右辺を使う。 -/
theorem rationalRepair_of_range (z : J → ℤ) {R : Type*} [CommRing R] [CharZero R]
    (h : ∃ x : I → R, A.map (Int.castRingHom R) *ᵥ x = fun j => (z j : R)) :
    A.map (Int.castRingHom ℚ) *ᵥ rationalRepair A z = (Int.castRingHom ℚ) ∘ z :=
  (rationalRepair_spec_iff A z).mpr (repair_of_range A z h)

namespace Example

/-- 例16.30 の右辺 1 では、整数解が存在しなくても補題C.4 の有理解は −1/2 となる。 -/
theorem half (i : Fin 1) : rationalRepair twice (fun _ => 1) i = -1 / 2 := by
  have h := congrFun ((rationalRepair_spec_iff twice _).mpr scaled_solution) i
  simp [Matrix.mulVec, dotProduct, twice] at h
  exact (eq_div_iff (by norm_num : (2 : ℚ) ≠ 0)).mpr (by
    rw [mul_comm, ← neg_inj, neg_neg, Subsingleton.elim i 0]
    exact h)

/-- 例16.30 の右辺 1 では、既約分母は 2 であり補題C.4 の上界 4 より小さい。 -/
theorem half_den (i : Fin 1) : (rationalRepair twice (fun _ => 1) i).den = 2 := by
  rw [half]
  apply Int.ofNat_inj.mp
  simpa using Rat.den_div_eq_of_coprime (a := -1) (b := 2) (by norm_num) (by decide)

end Example

end SHIGURE.IntegerRegulator
