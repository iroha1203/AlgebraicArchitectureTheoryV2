import Formal.SHIGURE.Part5.Arithmetic.RepairPolynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic

/-!
# 補題C.4　転置との積の非零固有値に対応する因子

## Implementation notes

長方形行列の積の順序を入れ替えると、特性多項式は X の冪を補って一致する。
この冪を含む零根の全重複度を除くことで、固有基底を選ばずに整数上で
非零固有値の重複度を保つ。実係数での固有値積との比較には、
整数の埋め込みが零根の重複度とモニック除算を保つことを使う。
-/

open Matrix Polynomial
namespace SHIGURE.IntegerRegulator

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

/-- 補題C.4 の `reduced` の比較に用いる補題。有限正方整数行列の特性多項式に
行数・列数に応じた任意の冪を掛けても、零根を除いた因子は変わらない。 -/
private theorem reduced_of_X_pow_mul_charpoly (B : Matrix J J ℤ) (n : ℕ) :
    (X ^ n * B.charpoly) /ₘ X ^ (X ^ n * B.charpoly).rootMultiplicity 0 = reduced B := by
  have h : (X ^ n * B.charpoly).rootMultiplicity 0 = n + B.charpoly.rootMultiplicity 0 := by
    rw [mul_comm, Nat.add_comm]
    simpa only [map_zero, sub_zero] using
      rootMultiplicity_mul_X_sub_C_pow (a := 0) (n := n) B.charpoly_monic.ne_zero
  apply (isRegular_X_pow ((X ^ n * B.charpoly).rootMultiplicity 0)).left.eq_iff.mp
  have factor (p : ℤ[X]) : X ^ p.rootMultiplicity 0 * (p /ₘ X ^ p.rootMultiplicity 0) = p := by
    simpa only [map_zero, sub_zero] using pow_mul_divByMonic_rootMultiplicity_eq p 0
  rw [factor, h, pow_add, mul_assoc, reduced_eq, factor]

/-- 補題C.4 の `reduced` の比較。整数基底で表した有限行列 A に対し、
標準内積の転置を用いた二つの積で、零根を除いた特性多項式が一致する。 -/
theorem reduced_gram [DecidableEq I] (A : Matrix J I ℤ) :
    reduced (gram A) = reduced (Aᵀ * A) := by
  rw [gram_eq, ← reduced_of_X_pow_mul_charpoly (A * Aᵀ) (Fintype.card I),
    Matrix.charpoly_mul_comm', reduced_of_X_pow_mul_charpoly]

/-- 補題C.4 の `reduced` を実固有値と比較する補題。有限正方整数行列 B の
実係数への拡張には、標数零による整数の埋め込みの単射性を用いる。 -/
theorem map_reduced_real (B : Matrix J J ℤ) :
    (reduced B).map (Int.castRingHom ℝ) =
      (B.map (Int.castRingHom ℝ)).charpoly /ₘ
        X ^ (B.map (Int.castRingHom ℝ)).charpoly.rootMultiplicity 0 := by
  rw [reduced_eq, map_divByMonic _ (monic_X.pow _), Polynomial.map_pow, map_X,
    Matrix.charpoly_map, eq_rootMultiplicity_map (Int.castRingHom ℝ).injective_int, map_zero]

end SHIGURE.IntegerRegulator
