import Mathlib.Data.NNRat.Order
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-! # Pricing a finite selection of public readings

Setting 20.24 and Theorem 20.25.

## Implementation notes

Each permitted publication is charged once, including those which
append a shared value to both endpoints. The primary score is its
exact nonnegative rational cost. The second coordinate breaks ties
by the number of selected candidates, so even a free redundant reading
strictly increases the score.
-/

namespace SHIGURE.LocalVisibility.Supplement

open scoped NNRat

universe j
variable {J : Type j} (c : J → ℚ≥0)

/-- Total price of a selection of additional public readings. -/
def cost (s : Finset J) : ℚ≥0 := ∑ j ∈ s, c j

/-- The initial publication incurs no additional cost. -/
theorem cost_empty : cost c ∅ = 0 := Finset.sum_empty

/-- Enlarging a selection cannot reduce its exact nonnegative price. -/
theorem cost_mono : Monotone (cost c) :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => zero_le _)

/-- The ordered pair used in the complete finite search of Theorem 20.25. -/
def score (s : Finset J) : ℚ≥0 ×ₗ ℕ := toLex (cost c s, s.card)

/-- Comparing scores is comparing costs first, then cardinalities for ties. -/
theorem score_le_iff (s t : Finset J) :
    score c s ≤ score c t ↔ cost c s ≤ cost c t ∧ (cost c s = cost c t → s.card ≤ t.card) :=
  Prod.Lex.toLex_le_toLex'

/-- Proper supersets always have strictly worse scores, even at zero prices. -/
theorem score_strictMono : StrictMono (score c) :=
  fun _ _ h => Prod.Lex.toLex_lt_toLex'.mpr
    ⟨cost_mono c h.le, fun _ => Finset.card_lt_card h⟩

end SHIGURE.LocalVisibility.Supplement
