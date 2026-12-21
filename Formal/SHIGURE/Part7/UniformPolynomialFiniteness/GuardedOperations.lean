import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Logic.Function.Iterate

/-! # The guarded operation of Proposition 24.7

## Implementation notes

With one operation, word length determines the entire action. We use function
iteration on integer pairs and project the second coordinate for the residual.
The guard and the operation are fixed throughout. Only the initial state varies.
-/

namespace SHIGURE.PolynomialDynamics.Guarded

/-- Proposition 24.7. Decrement a positive first coordinate. Once it becomes
nonpositive, set the second coordinate to one. -/
def step (p : ℤ × ℤ) : ℤ × ℤ :=
  if 0 < p.1 then (p.1 - 1, p.2) else (p.1, 1)

/-- Two consecutive states around the first violation for the initial state `(1,0)`. -/
theorem first_violation_one :
    step (1, 0) = (0, 0) ∧ step (step (1, 0)) = (0, 1) := by decide

/-- Proposition 24.7. At most `n` steps from `(n,0)` leave the residual zero. -/
theorem iterate_le (n r : ℕ) (hr : r ≤ n) :
    step^[r] (n, 0) = ((n : ℤ) - r, 0) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hp : 0 < (n : ℤ) - r := by omega
    simp only [step, hp, if_true, Prod.mk.injEq]
    exact ⟨by omega, trivial⟩

/-- The very next step takes the other branch and sets the residual to one. -/
theorem iterate_succ (n : ℕ) : step^[n + 1] (n, 0) = (0, 1) := by
  rw [Function.iterate_succ_apply', iterate_le n n le_rfl]
  simp [step]

/-- Proposition 24.7. Each candidate bound provides a specific counterexample. -/
theorem fails_at_next (B : ℕ) :
    (∀ r ≤ B, (step^[r] (B, 0)).2 = 0) ∧ (step^[B + 1] (B, 0)).2 = 1 :=
  ⟨fun r hr => congrArg Prod.snd (iterate_le B r hr), congrArg Prod.snd (iterate_succ B)⟩

/-- Proposition 24.7. No bound independent of the initial state makes the finite
test sufficient, even with the two affine branches and the guard fixed. -/
theorem no_uniform_bound :
    ¬ ∃ B : ℕ, ∀ p : ℤ × ℤ, (∀ r ≤ B, (step^[r] p).2 = 0) → ∀ r, (step^[r] p).2 = 0 := by
  rintro ⟨B, h⟩
  obtain ⟨h₀, h₁⟩ := fails_at_next B
  exact one_ne_zero (h₁.symm.trans (h (B, 0) h₀ (B + 1)))

end SHIGURE.PolynomialDynamics.Guarded
