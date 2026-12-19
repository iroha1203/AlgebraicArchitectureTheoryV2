import Formal.SHIGURE.Part5.Arithmetic.Repair

/-!
# 補題C.4　整数修復の分母の正値性と多項式恒等式

## Implementation notes

零根の重複度だけ特性多項式を割ると、商の定数項は消えない。
分母と修復多項式の関係はこの定数項の絶対値と符号で表す。
こうすると階数や実固有値を計算せずに整数上の恒等式を得られ、階数零にも適用できる。
-/

open Matrix Polynomial
namespace SHIGURE.IntegerRegulator

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] (A : Matrix J I ℤ)

/-- 補題C.4 の分解に使う `reduced` の補題。有限正方整数行列の特性多項式は
モニックなので、零根の冪を取り除いた商の定数項は非零である。 -/
theorem reduced_coeff_zero_ne_zero (P : Matrix J J ℤ) : (reduced P).coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero]
  simpa only [reduced_eq, map_zero, sub_zero] using
    eval_divByMonic_pow_rootMultiplicity_ne_zero 0 P.charpoly_monic.ne_zero

/-- 補題C.4 の有限整数行列 A に対する定数項の非零性。
`gram A` に `reduced_coeff_zero_ne_zero` を適用する。 -/
theorem constantTerm_ne_zero : constantTerm A ≠ 0 :=
  reduced_coeff_zero_ne_zero (gram A)

/-- 補題C.4 の整数多項式から得る分母は正。A の有限整数行列表示だけを使う。 -/
theorem modulus_pos : 0 < modulus A :=
  Int.natAbs_pos.mpr (constantTerm_ne_zero A)

/-- 補題C.4 の `modulus` を多項式の定数項と照合するための符号公式。
有限整数行列 A の定数項に整数の絶対値の公式を適用する。 -/
theorem sign_mul_constantTerm : (constantTerm A).sign * constantTerm A = (modulus A : ℤ) :=
  Int.sign_mul_self_eq_natAbs (constantTerm A)

/-- 補題C.4 の修復多項式 Q の恒等式。有限整数行列 A に対し、
P で評価して右から A を掛けると、p を含む項を消去できる形にする。 -/
theorem X_mul_correction :
    X * correction A = C (modulus A : ℤ) - C (constantTerm A).sign * reduced (gram A) := by
  have h : X * (reduced (gram A)).divX = reduced (gram A) - C (constantTerm A) :=
    eq_sub_of_add_eq (X_mul_divX_add _)
  rw [correction_eq, mul_left_comm, h, map_neg, neg_mul, mul_sub, neg_sub,
    ← map_mul, sign_mul_constantTerm]

end SHIGURE.IntegerRegulator
