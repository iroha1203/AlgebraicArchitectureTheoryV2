import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCubic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic

/-! # Discrete changes in Example 12.17

The pair solutions and the square-root criterion hold over every commutative ring.
The four coefficient rings of the example give different answers to this criterion.
-/

namespace SHIGURE.Mixed.Cubic
universe u

/-- Example 12.17. Every pair of discrete changes leaves at least one factor
of the cubic at the origin and satisfies the law with auxiliary coordinate zero. -/
theorem law_discrete (k : Type u) [CommRing k] (i j : Fin 3) :
    law (discrete k i j) = 0 := by
  revert i j
  simp [Fin.forall_fin_succ, law, discrete, axes]

/-- Example 12.17. Substitution in the law characterizes each possible choice of
the fourth coordinate when all three changes are made over a commutative ring. -/
theorem law_simultaneous_iff {k : Type u} [CommRing k] (y : k) :
    law (simultaneous y) = 0 ↔ y ^ 2 = -1 := by
  change (-1 : k) * 1 * 1 - y ^ 2 = 0 ↔ _
  rw [mul_one, mul_one, sub_eq_zero]
  exact eq_comm

/-- Example 12.17. The sole condition on the coefficient ring for the simultaneous
discrete change is the existence of a square root of minus one. -/
theorem exists_simultaneous_iff (k : Type u) [CommRing k] :
    (∃ y : k, law (simultaneous y) = 0) ↔ ∃ y : k, y ^ 2 = -1 :=
  exists_congr fun y => law_simultaneous_iff y

/-- Example 12.17. Integer squares are nonnegative, excluding a simultaneous solution. -/
theorem not_exists_simultaneous_int : ¬ ∃ y : ℤ, law (simultaneous y) = 0 := by
  rw [exists_simultaneous_iff]
  rintro ⟨y, hy⟩
  exact (ne_of_gt (lt_of_lt_of_le neg_one_lt_zero (sq_nonneg y))) hy

/-- Example 12.17. The same order obstruction persists over the reals. -/
theorem not_exists_simultaneous_real : ¬ ∃ y : ℝ, law (simultaneous y) = 0 := by
  rw [exists_simultaneous_iff]
  rintro ⟨y, hy⟩
  exact (ne_of_gt (lt_of_lt_of_le neg_one_lt_zero (sq_nonneg y))) hy

/-- Example 12.17. Checking the three squares in the field of order three
excludes a simultaneous solution. -/
theorem not_exists_simultaneous_zmod_three :
    ¬ ∃ y : ZMod 3, law (simultaneous y) = 0 := by
  rw [exists_simultaneous_iff]
  decide

/-- Example 12.17. The imaginary unit supplies the fourth coordinate over the complex numbers. -/
theorem exists_simultaneous_complex : ∃ y : ℂ, law (simultaneous y) = 0 :=
  ⟨Complex.I, (law_simultaneous_iff _).mpr Complex.I_sq⟩

end SHIGURE.Mixed.Cubic
