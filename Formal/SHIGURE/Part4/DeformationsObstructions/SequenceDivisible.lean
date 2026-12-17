import Mathlib.Data.Int.Basic

/-! # Divisibility by every power of two in Proposition 13.7 -/

namespace SHIGURE.Alternating

/-- For the integer recurrence and the numerators on D(3) in Proposition 13.7,
the exponent `|z|` already gives a divisor larger than the absolute value of `z`. -/
theorem vanish_int (z : ℤ) (h : ∀ k : ℕ, (2 : ℤ)^k ∣ z) : z = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h z.natAbs)
  rw [Int.natAbs_pow]
  exact Nat.lt_two_pow_self

end SHIGURE.Alternating
