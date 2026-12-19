import Formal.SHIGURE.Part5.Arithmetic.RepairEmpty
import Formal.SHIGURE.Part5.Arithmetic.RepairRational
import Mathlib.Tactic.NormNum

/-!
# 補題C.4　整数複体の二倍写像

## Implementation notes

例16.30 の一成分の微分を使い、像にある整数と、実係数では像にあるが整数解が存在しない値を区別する。
-/

open Matrix Polynomial
noncomputable section
namespace SHIGURE.IntegerRegulator

namespace Example

/-- 例16.30 の一成分の微分。 -/
def twice : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ => -2

/-- 補題C.4 の P は一成分の対角行列。 -/
theorem gram_twice : gram twice = Matrix.diagonal (fun _ => 4) := by
  ext i j
  have h := Subsingleton.elim i j
  subst j
  rw [Matrix.diagonal_apply_eq]
  simp [gram_eq, Matrix.mul_apply, twice]

/-- 補題C.4 で零根を除いた多項式。 -/
theorem poly_twice : reduced (gram twice) = X - C 4 := by
  rw [gram_twice, reduced_eq, Matrix.charpoly_diagonal, Fintype.prod_unique]
  have e : ¬ IsRoot (X - C 4 : ℤ[X]) 0 := by norm_num [IsRoot.def]
  rw [rootMultiplicity_eq_zero e, pow_zero, divByMonic_one]

/-- 例16.30 の整数微分を使った補題C.4 の正整数の計算。 -/
theorem modulus_twice : modulus twice = 4 := by
  rw [modulus_eq, constantTerm_eq, poly_twice]
  norm_num

/-- 例16.30 の右辺を 2 に変えた場合の値 2 に対して整数解がある。 -/
theorem has_solution : ∃ x, twice *ᵥ x = fun _ => 2 := by
  refine ⟨fun _ => -1, ?_⟩
  funext j
  simp [Matrix.mulVec, dotProduct, twice]

/-- 例16.30 の値 1 に対して整数解がない。 -/
theorem no_solution : ¬ ∃ x, twice *ᵥ x = fun _ => 1 := by
  rintro ⟨x,h⟩
  have e := congrFun h 0
  simp only [Matrix.mulVec, dotProduct, twice, Fintype.sum_unique] at e
  omega

/-- 補題C.4 の整数多項式はこの一成分では定数 1 になる。 -/
theorem correction_twice : correction twice = 1 := by
  rw [correction_eq, constantTerm_eq, poly_twice]
  have e : (X - C 4 : ℤ[X]).divX = 1 := by
    apply mul_left_cancel₀ (X_ne_zero (R := ℤ))
    have eq := X_mul_divX_add (X - C 4 : ℤ[X])
    simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, map_neg] at eq
    rw [mul_one]
    exact add_right_cancel (eq.trans (sub_eq_add_neg _ _))
  rw [e, mul_one]
  norm_num

/-- 補題C.4 の実際の行列修復を例16.30 の右辺に適用する。 -/
theorem scaled_solution :
    twice *ᵥ repair twice (fun _ => 1) = (modulus twice : ℤ) • (fun _ => (1 : ℤ)) := by
  rw [repair_eq, repairMatrix_eq, correction_twice, map_one, Matrix.mul_one, modulus_twice]
  funext j
  norm_num [Matrix.mulVec, dotProduct, twice]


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


/-- 定理C.5 の法 1 の比較。整数基底が一元のとき、同じ右辺 1 は
恒等微分で修復できるが、零微分では修復できない。 -/
theorem modulus_one_solution_contrast :
    let A : Matrix (Fin 1) (Fin 1) ℤ := 1
    let B : Matrix (Fin 1) (Fin 1) ℤ := 0
    let z : Fin 1 → ℤ := fun _ => 1
    modulus A = 1 ∧ modulus B = 1 ∧ A *ᵥ repair A z = z ∧ ¬ ∃ x, B *ᵥ x = z := by
  refine ⟨modulus_one, modulus_zero, ?_, ?_⟩
  · rw [Matrix.one_mulVec, repair_one]
  · rw [zero_has_solution_iff]
    exact fun h => one_ne_zero (congrFun h 0)

end SHIGURE.IntegerRegulator
