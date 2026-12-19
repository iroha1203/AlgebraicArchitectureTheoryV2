import Formal.SHIGURE.Part5.Arithmetic.RepairSpectrum
import Formal.SHIGURE.Part5.Arithmetic.RepairRank
import Formal.SHIGURE.Part5.Arithmetic.RepairTranspose

/-!
# 補題C.4　非零固有値の積と整数修復多項式の符号

## Implementation notes

本文の P = AAᵀ と gₙ を定める AᵀA を、零根の因子を取り除いた整数特性多項式で
比較する。実係数に移すと定数項の絶対値は半正定値性から非零固有値の積となる。
実数への埋め込みは次数を保つので、定数項の符号は本文の有理階数から決まる。
半正定値性には `ComplexOrder` で有効になる実数の `StarOrderedRing` を使う。
有限基底の添字の等号判定は特性多項式と固有値列の表示に使う。
-/

open Matrix Polynomial
open scoped ComplexOrder
namespace SHIGURE.IntegerRegulator

variable {I J : Type*} [Fintype I] [Fintype J] (A : Matrix J I ℤ)

/-- 補題C.4 の P の半正定値性。有限整数行列 A の実係数拡張に標準内積を使う。 -/
theorem gram_posSemidef :
    ((gram A).map (Int.castRingHom ℝ)).PosSemidef := by
  rw [gram_eq, Matrix.map_mul, Matrix.transpose_map, ← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_self_mul_conjTranspose _

/-- 補題C.4 の gₙ の計算に使う半正定値性。整数基底での A の転置は
標準内積に関する実係数拡張の随伴に移る。 -/
theorem transpose_mul_self_posSemidef :
    ((Aᵀ * A).map (Int.castRingHom ℝ)).PosSemidef := by
  rw [Matrix.map_mul, Matrix.transpose_map, ← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_conjTranspose_mul_self _

variable [DecidableEq J]

/-- 補題C.4 の定数項の実係数表示。有限整数行列 A に対し、次数は有理階数で、
非零固有値の積は標準内積による AᵀA のものである。 -/
theorem cast_constantTerm_eq_pow_mul_detPrime [DecidableEq I] :
    (constantTerm A : ℝ) = (-1 : ℝ) ^ (A.map (Int.castRingHom ℚ)).rank *
      detPrime ((Aᵀ * A).map (Int.castRingHom ℝ)) (transpose_mul_self_posSemidef A).1 := by
  have h := charpoly_constant _ (transpose_mul_self_posSemidef A).1
  dsimp only at h
  rw [← map_reduced_real, ← reduced_gram A, coeff_map,
    natDegree_map_eq_of_injective (Int.castRingHom ℝ).injective_int,
    natDegree_reduced_gram] at h
  rw [constantTerm_eq]
  exact h

/-- 補題C.4 の gₙ。有限整数行列 A から得た正整数 `modulus` が
標準内積の AᵀA の非零固有値の積に一致する。階数零の空積も含む。 -/
theorem modulus_eq_detPrime [DecidableEq I] :
    (modulus A : ℝ) =
      detPrime ((Aᵀ * A).map (Int.castRingHom ℝ)) (transpose_mul_self_posSemidef A).1 := by
  rw [modulus_eq, Nat.cast_natAbs, Int.cast_abs, cast_constantTerm_eq_pow_mul_detPrime,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (detPrime_pos _ (transpose_mul_self_posSemidef A))]

/-- 補題C.4 の a₀ の符号公式。有限整数行列 A の有理階数と正整数 gₙ から
零根を除いた特性多項式の定数項を復元する。 -/
theorem constantTerm_eq_pow_mul_modulus :
    constantTerm A = (-1 : ℤ) ^ (A.map (Int.castRingHom ℚ)).rank * modulus A := by
  classical
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
    modulus_eq_detPrime, cast_constantTerm_eq_pow_mul_detPrime]

/-- 補題C.4 の Q の符号を求めるための補題。有限整数行列 A に対し
`modulus_pos` で gₙ を消去できる。 -/
theorem sign_constantTerm_eq_pow :
    (constantTerm A).sign = (-1 : ℤ) ^ (A.map (Int.castRingHom ℚ)).rank := by
  apply mul_right_cancel₀ (show (modulus A : ℤ) ≠ 0 by exact_mod_cast (modulus_pos A).ne')
  rw [← constantTerm_eq_pow_mul_modulus, modulus_eq, Int.natCast_natAbs, Int.sign_mul_abs]

/-- 補題C.4 の Q の表示。有限整数行列 A に対し、定数項を除いて X で割った
整数多項式に、有理階数 r から得る符号 (−1)^(r+1) を掛ける。 -/
theorem correction_eq_pow_mul_divX :
    correction A = C ((-1 : ℤ) ^ ((A.map (Int.castRingHom ℚ)).rank + 1)) *
      (reduced (gram A)).divX := by
  rw [correction_eq, sign_constantTerm_eq_pow, pow_succ, mul_neg_one]

end SHIGURE.IntegerRegulator
