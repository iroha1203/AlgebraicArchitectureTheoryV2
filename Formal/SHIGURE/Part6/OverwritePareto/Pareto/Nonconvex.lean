import Formal.SHIGURE.Part6.OverwritePareto.Pareto.Weights
import Mathlib.Tactic.Ring

/-! # A Pareto minimum missed by all positive weighted sums

## Implementation notes

The final example of §21.14 is stated in terms of the attainable
prices themselves. The frontier computation therefore uses the identity
as the price function. The obstruction to a positive scalarization is
algebraic and applies also to positive real weights.
-/

namespace SHIGURE.Overwrite.Pareto.Nonconvex

open scoped NNRat

/-- The three cost pairs in the example following Theorem 21.34. -/
def prices : List Price := [(0, 3), (2, 2), (3, 0)]

/-- §21.14. The exact frontier calculation retains all three points. -/
theorem frontier_prices : frontier id prices = prices := by
  decide +kernel

/-- §21.14. Every listed price, including the middle one, is Pareto minimal. -/
theorem minimal_prices (x : Price) (hx : x ∈ prices) : Minimal (· ∈ prices) x := by
  have h : x ∈ frontier id prices := frontier_prices.symm ▸ hx
  have listed (y : Price) : (∃ d ∈ prices, id d = y) ↔ y ∈ ({z | z ∈ prices} : Set Price) := by
    simp
  exact ((mem_frontier_iff listed).mp h).2

/-- §21.14. The two inequalities necessary for a minimum at the middle
price contradict positivity. Adding them would give four times the
weight sum at most three times that same sum. -/
theorem middle_impossible {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    {a b : R} (ha : 0 < a) (hb : 0 < b)
    (left : a * 2 + b * 2 ≤ b * 3) (right : a * 2 + b * 2 ≤ a * 3) : False := by
  have h : (a * 3 + b * 3) + (a + b) ≤ a * 3 + b * 3 := by
    calc
      _ = (a * 2 + b * 2) + (a * 2 + b * 2) := by ring
      _ ≤ _ := add_le_add right left
  exact (lt_add_of_pos_right _ (add_pos ha hb)).not_ge h

/-- §21.14. The rational optimizer cannot select the Pareto-minimal
price `(2,2)` for any permitted positive weights. -/
theorem middle_not_least {a b : ℚ≥0} (ha : 0 < a) (hb : 0 < b) :
    Minimal (· ∈ prices) ((2, 2) : Price) ∧
      ¬ ∀ y ∈ prices, total a b (2, 2) ≤ total a b y := by
  refine ⟨minimal_prices _ (by decide +kernel), fun h => ?_⟩
  have left := h (0, 3) (by decide +kernel)
  have right := h (3, 0) (by decide +kernel)
  simp only [total, mul_zero, zero_add, add_zero] at left right
  exact middle_impossible ha hb left right

/-- §21.14. The two executable searches differ on this example. -/
theorem middle_not_returned {a b : ℚ≥0} (ha : 0 < a) (hb : 0 < b) :
    ((2, 2) : Price) ∈ frontier id prices ∧ weighted a b id prices ≠ some (2, 2) := by
  rw [frontier_prices]
  exact ⟨(middle_not_least ha hb).1.1, fun e =>
    (middle_not_least ha hb).2 (weighted_some e).2⟩

end SHIGURE.Overwrite.Pareto.Nonconvex
