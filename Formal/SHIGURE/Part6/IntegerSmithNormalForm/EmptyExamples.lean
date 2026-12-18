import Formal.SHIGURE.Part6.IntegerSmithNormalForm.IntegerForm
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Solve

/-! # Zero and empty integer systems in Lemma 21.24

## Implementation notes

The zero matrix computation checks that both basis changes stay at the identity.
The tests for empty dimensions take arbitrary matrices of the given shape, so
they also cover the system with neither equations nor unknowns.
-/

namespace SHIGURE.Smith

open Matrix

variable {m n : ℕ}

/-- The zero case of (21.16) terminates with the empty chain and no operations. -/
theorem integerForm_zero (m n : ℕ) :
    integerForm (0 : Mat ℤ m n) = Form.ofZero _ 0 rfl := by
  change integerStrategy.reduce (0 : Mat ℤ m n) = Form.ofZero _ 0 rfl
  cases m with
  | zero => rw [Strategy.reduce]
  | succ m =>
    cases n with
    | zero => rw [Strategy.reduce]
    | succ n =>
      rw [Strategy.reduce]
      split
      · rfl
      · rename_i x _
        exact (x.property rfl).elim

/-- In Lemma 21.24 every row of a zero matrix tests the right-hand side for zero. -/
theorem zero_consistent_iff (n : ℕ) (b : Fin m → ℤ) :
    (integerForm (0 : Mat ℤ m n)).Consistent b ↔ b = 0 := by
  rw [← Form.exists_iff]
  simp [eq_comm]

/-- The free coordinates in (21.16) parametrize the entire domain exactly once. -/
theorem zero_solution_bijective (m n : ℕ) :
    Function.Bijective ((integerForm (0 : Mat ℤ m n)).solution 0) := by
  refine ⟨Form.solution_injective _ _, fun x => ?_⟩
  obtain ⟨_, t, ht⟩ := ((integerForm (0 : Mat ℤ m n)).solve_iff 0 x).mp (zero_mulVec x)
  exact ⟨t, ht.symm⟩

/-- With no equations, every vector occurs once in the computed family of solutions. -/
theorem empty_rows (A : Mat ℤ 0 n) (b : Fin 0 → ℤ) :
    (integerForm A).Consistent b ∧ Function.Bijective ((integerForm A).solution b) := by
  rw [show A = 0 by ext i; exact Fin.elim0 i, Subsingleton.elim b 0]
  exact ⟨(zero_consistent_iff n 0).mpr rfl, zero_solution_bijective 0 n⟩

/-- With no unknowns the solver returns the unique empty vector or detects a nonzero row. -/
theorem solve_empty_cols (A : Mat ℤ m 0) (b : Fin m → ℤ) :
    (integerForm A).solve b = if b = 0 then some 0 else none := by
  rw [show A = 0 by ext i j; exact Fin.elim0 j]
  split
  next hb =>
    cases h : (integerForm (0 : Mat ℤ m 0)).solve b with
    | none =>
      rw [Form.solve_none_iff, Form.exists_iff, zero_consistent_iff] at h
      exact (h hb).elim
    | some x => exact congrArg some (Subsingleton.elim x 0)
  next hb => rwa [Form.solve_none_iff, Form.exists_iff, zero_consistent_iff]

end SHIGURE.Smith
