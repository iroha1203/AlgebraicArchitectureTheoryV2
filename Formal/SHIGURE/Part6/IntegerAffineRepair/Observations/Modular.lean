import Formal.SHIGURE.Part6.IntegerAffineRepair.Observations.Rows

/-! # Recovering row values and congruences

Theorem 21.25, equivalence with the arithmetic observation tests.

## Implementation notes

The casting operation for ZMod gives a signed integer when the
modulus is zero and the standard nonnegative representative otherwise.
Using the natural value field alone would lose the sign of an exact
negative integer. All congruence formulas use the given integer
coefficient, so changing its sign does not change the test.
-/

namespace SHIGURE.Correction.Effective.Rows

open Matrix
universe j
variable {J : Type j} {n : ℕ} (O : Rows ℤ J n) (j : J)

/-- Agreement of one question with a chosen representative is exactly
the divisibility test in the extended system of Theorem 21.25. -/
theorem ask_cast_iff (v : Fin n → ℤ) (z : ℤ) :
    O.ask j v = (z : O.Answer j) ↔ O.m j ∣ (O.A *ᵥ v) j - z := by
  rw [ask_apply, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.natAbs_dvd]

/-- Kernel of one actual answer coordinate. -/
theorem ask_zero_iff (u : Fin n → ℤ) :
    O.ask j u = 0 ↔ O.m j ∣ (O.A *ᵥ u) j := by
  rw [ask_apply, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natAbs_dvd]

/-- Decode a single response in the coefficient ring, preserving its
sign when the observation is exact. -/
def liftAnswer (y : O.Answer j) : ℤ := ZMod.cast y

/-- Lifting and then reducing the response restores the original value. -/
theorem cast_liftAnswer (y : O.Answer j) : (O.liftAnswer j y : O.Answer j) = y :=
  ZMod.intCast_zmod_cast y

/-- The exact and residue versions of one fixed-response equation. -/
theorem ask_eq_iff (v : Fin n → ℤ) (y : O.Answer j) :
    O.ask j v = y ↔ O.m j ∣ (O.A *ᵥ v) j - O.liftAnswer j y := by
  rw [← O.ask_cast_iff, O.cast_liftAnswer]

/-- A zero modulus gives back the exact integer, including at negative inputs. -/
theorem lift_exact (h : O.m j = 0) (v : Fin n → ℤ) :
    O.liftAnswer j (O.ask j v) = (O.A *ᵥ v) j := by
  have he := (O.ask_eq_iff j v _).mp rfl
  exact (sub_eq_zero.mp (zero_dvd_iff.mp (dvd_trans (dvd_of_eq h.symm) he))).symm

/-- A nonzero modulus gives a finite cyclic answer type. -/
def finiteAnswer (h : O.m j ≠ 0) : Fintype (O.Answer j) :=
  letI : NeZero (O.m j).natAbs := ⟨Int.natAbs_ne_zero.mpr h⟩
  inferInstanceAs (Fintype (ZMod (O.m j).natAbs))

/-- The chosen representative lies in the usual interval for every
nonzero modulus. -/
theorem lift_residue (h : O.m j ≠ 0) (y : O.Answer j) :
    0 ≤ O.liftAnswer j y ∧ O.liftAnswer j y < (O.m j).natAbs := by
  letI : NeZero (O.m j).natAbs := ⟨Int.natAbs_ne_zero.mpr h⟩
  rw [liftAnswer, ZMod.cast_eq_val]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt y)⟩

end SHIGURE.Correction.Effective.Rows
