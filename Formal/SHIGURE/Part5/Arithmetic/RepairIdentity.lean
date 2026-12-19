import Formal.SHIGURE.Part5.Arithmetic.RepairPolynomial
import Formal.SHIGURE.Part5.Arithmetic.RepairAnnihilate

/-!
# 補題C.4　整数行列の修復恒等式

## Implementation notes

転置を使った修復の公式を整数係数で証明する。階数と行列の形には追加の条件を設けない。
-/

open Matrix Polynomial
noncomputable section
namespace SHIGURE.IntegerRegulator

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] (A : Matrix J I ℤ)

/-- 補題C.4 の Q を終域の積に代入し、A の像で計算する。 -/
theorem gram_correction :
    gram A * aeval (gram A) (correction A) * A = (modulus A : ℤ) • A := by
  have e := congrArg (aeval (gram A)) (X_mul_correction A)
  rw [map_mul, aeval_X, map_sub, map_mul, aeval_C, aeval_C] at e
  rw [e, Matrix.sub_mul, Matrix.mul_assoc, annihilate, Matrix.mul_zero, sub_zero]
  rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]

/-- 補題C.4 の標準基底における行列恒等式。 -/
theorem repairMatrix_mul : A * repairMatrix A * A = (modulus A : ℤ) • A := by
  rw [repairMatrix_eq, ← Matrix.mul_assoc]
  exact gram_correction A

/-- 補題C.4 の整数修復を既に整数解がある場合に適用する。 -/
theorem repair_image (x : I → ℤ) :
    A *ᵥ repair A (A *ᵥ x) = (modulus A : ℤ) • (A *ᵥ x) := by
  rw [repair_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    repairMatrix_mul, Matrix.smul_mulVec]

end SHIGURE.IntegerRegulator
