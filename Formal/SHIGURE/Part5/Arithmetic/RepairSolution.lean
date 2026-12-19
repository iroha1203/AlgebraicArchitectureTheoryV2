import Formal.SHIGURE.Part5.Arithmetic.RepairChange
import Formal.SHIGURE.Part5.Arithmetic.RepairRational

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

end SHIGURE.IntegerRegulator
