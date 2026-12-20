import Formal.SHIGURE.Part6.RepairObservation.Selected.Queries
import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Weighted
import Mathlib.Data.Fintype.BigOperators

/-! # Prices of the selector and bit questions

## Implementation notes

The final example in §21.10 attaches a separate finite nonnegative
price to each question. The price of a pair is used for lower bounds
on adaptive runs and the price of the full set for static schedules.
Strict positivity is needed only to compare the two optima.
-/

namespace SHIGURE.Query.Selected

open Decision
open scoped NNReal ENNReal

variable {m : ℕ}

/-- §21.10. The selector has price `s`, and the bit at `i` has price `c i`. -/
def charge (s : ℝ≥0) (c : Fin m → ℝ≥0) : Question m → ℝ≥0
  | none => s
  | some i => c i

/-- The maximum of the prices of the individual bits. -/
noncomputable def peak (c : Fin m → ℝ≥0) : ℝ≥0 := Finset.univ.sup c

/-- API for bounding the price of whichever bit is selected. -/
theorem le_peak (c : Fin m → ℝ≥0) (i : Fin m) : c i ≤ peak c :=
  Finset.le_sup (f := c) (Finset.mem_univ i)

/-- §21.10. Some particular input position has the maximum price. -/
theorem peak_attained (hm : 2 ≤ m) (c : Fin m → ℝ≥0) : ∃ i, peak c = c i := by
  obtain ⟨i, _, e⟩ := Finset.univ.exists_mem_eq_sup
    ⟨(⟨1, hm⟩ : Fin m), Finset.mem_univ _⟩ c
  exact ⟨i, e⟩

/-- §21.10. For at least two positive bit prices their sum strictly
exceeds the cost of the most expensive single bit. -/
theorem peak_lt_sum (hm : 2 ≤ m) {c : Fin m → ℝ≥0} (pos : ∀ i, 0 < c i) :
    peak c < ∑ i, c i := by
  obtain ⟨i, e⟩ := peak_attained hm c
  obtain ⟨j, ne⟩ := exists_other hm i
  rw [e]
  calc
    c i < ∑ k ∈ ({i, j} : Finset (Fin m)), c k := by
      rw [Finset.sum_pair ne.symm]
      exact lt_add_of_pos_right _ (pos j)
    _ ≤ ∑ k, c k := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by simp)

/-- The selector and a particular bit are two distinct questions. -/
theorem pair_price (s : ℝ≥0) (c : Fin m → ℝ≥0) (i : Fin m) :
    setCost (charge s c) {none, some i} = ((s + c i : ℝ≥0) : ℝ≥0∞) := by
  rw [setCost_eq_coe, Finset.sum_pair (show none ≠ some i by simp)]
  rfl

/-- The actual two-step run costs the selector plus the chosen bit. -/
theorem run_price (s : ℝ≥0) (c : Fin m → ℝ≥0) (i : Fin m) :
    runCost (charge s c) [none, some i] = ((s + c i : ℝ≥0) : ℝ≥0∞) := by
  rw [runCost_cons, runCost_cons, runCost_nil, add_zero, ENNReal.coe_add]
  rfl

/-- The complete schedule pays for all bits together with the selector. -/
theorem full_price (s : ℝ≥0) (c : Fin m → ℝ≥0) :
    setCost (charge s c) Finset.univ = ((s + ∑ i, c i : ℝ≥0) : ℝ≥0∞) := by
  rw [setCost_eq_coe, Fintype.sum_option]
  rfl

end SHIGURE.Query.Selected
