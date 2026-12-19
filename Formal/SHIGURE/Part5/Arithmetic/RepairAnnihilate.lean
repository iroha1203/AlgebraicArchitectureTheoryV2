import Formal.SHIGURE.Part5.Arithmetic.Repair
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Data.Int.Star

/-!
# 補題C.4　零根を除いた特性多項式が微分像を消すこと

## Implementation notes

整数上で Cayley–Hamilton を使い、対称行列 P の二乗と P 自身を左から消す
行列が一致することから、零根に対応する冪を外す。実係数への拡張や固有基底の
選択を経ずに、整数の修復行列にそのまま掛けられる等式を得る。
-/

open Matrix Polynomial
namespace SHIGURE.IntegerRegulator

variable {I J K : Type*} [Fintype I] [Fintype J] [DecidableEq J]

/-- 補題C.4 の多項式の分解。有限正方整数行列の特性多項式を零根の冪と残りの因子に分ける。 -/
theorem reduced_mul_X_pow (P : Matrix J J ℤ) :
    reduced P * X ^ P.charpoly.rootMultiplicity 0 = P.charpoly := by
  rw [mul_comm]
  simpa only [reduced_eq, map_zero, sub_zero] using
    Polynomial.pow_mul_divByMonic_rootMultiplicity_eq P.charpoly 0

/-- 補題C.4 の有限整数行列 A に対し、左から P の正の冪を消すことと
A を消すことは同値。標準内積に対応する転置を用いる。 -/
theorem mul_gram_pow_succ_eq_zero_iff (A : Matrix J I ℤ) (B : Matrix K J ℤ) (n : ℕ) :
    B * gram A ^ (n + 1) = 0 ↔ B * A = 0 := by
  induction n with
  | zero =>
    simpa only [Nat.zero_add, pow_one, gram_eq, conjTranspose_eq_transpose_of_trivial] using
      Matrix.mul_self_mul_conjTranspose_eq_zero A B
  | succ n ih =>
    have ht : (gram A)ᴴ = gram A := by
      rw [conjTranspose_eq_transpose_of_trivial, gram_eq, transpose_mul, transpose_transpose]
    rw [← ih]
    simpa only [ht, Nat.succ_eq_add_one, pow_succ, ← Matrix.mul_assoc] using
      Matrix.mul_self_mul_conjTranspose_eq_zero (gram A) (B * gram A ^ n)

/-- 補題C.4 の行列恒等式のための消去補題。有限自由整数加群の微分の
行列 A に対し、零根を除いた特性多項式 p を P で評価すると A の像を消す。 -/
theorem annihilate (A : Matrix J I ℤ) :
    aeval (gram A) (reduced (gram A)) * A = 0 := by
  have h := congrArg (aeval (gram A)) (reduced_mul_X_pow (gram A))
  rw [map_mul, map_pow, aeval_X, Matrix.aeval_self_charpoly] at h
  apply (mul_gram_pow_succ_eq_zero_iff A _ ((gram A).charpoly.rootMultiplicity 0)).mp
  rw [pow_succ, ← Matrix.mul_assoc, h, Matrix.zero_mul]

end SHIGURE.IntegerRegulator
