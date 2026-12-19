import Formal.SHIGURE.Part5.Arithmetic.ScalarTwo

/-!
# 例C.8　整数倍の二項複体の非零固有値の積

## Implementation notes

整数倍の符号による場合分けを避け、補題C.4 の整数特性多項式から g₁ を計算する。
零倍では零根を除くと空積になるので、本文の非零条件は根の判定に用いる。
-/

open Polynomial
namespace SHIGURE.IntegerRegulator.Two

/-- 例C.8 の一成分の微分について、補題C.4 の P の特性多項式を求める。
この計算には整数 m の非零性は要らない。 -/
theorem charpoly_gram_scalar (m : ℤ) :
    (gram (scalar m)).charpoly = X - C (m ^ 2) := by
  rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq]
  simp [gram, scalar, Matrix.mul_apply, pow_two]

/-- 例C.8 の g₁。本文の m ≠ 0 から特性多項式の定数項が非零と分かる。 -/
theorem modulus_scalar (m : ℤ) (hm : m ≠ 0) : modulus (scalar m) = m.natAbs ^ 2 := by
  have h : ¬ IsRoot (X - C (m ^ 2)) 0 := by
    simp [IsRoot.def, hm]
  rw [modulus, constantTerm, reduced, charpoly_gram_scalar, rootMultiplicity_eq_zero h,
    pow_zero, divByMonic_one, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub,
    Int.natAbs_neg, Int.natAbs_pow]

/-- 例C.8 の η₀。本文の m ≠ 0 を `modulus_scalar` に使い、
指定基底の標準内積に対する `energyProduct_zero` で実数の積に移す。 -/
theorem energyProduct_scalar (m : ℤ) (hm : m ≠ 0) :
    (metric (scalar m)).energyProduct 0 = (m : ℝ) ^ 2 := by
  rw [energyProduct_zero, modulus_scalar m hm, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs,
    sq_abs]

end SHIGURE.IntegerRegulator.Two
