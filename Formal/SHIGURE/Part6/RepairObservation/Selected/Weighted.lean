import Formal.SHIGURE.Part6.RepairObservation.Selected.Adaptive
import Formal.SHIGURE.Part6.RepairObservation.Selected.Weight

/-! # Exact adaptive price of the selected bit

## Implementation notes

The upper bound in §21.10 charges the selector followed by the bit it
names. For the lower bound, choose a table whose single zero is at
a position of maximum price. At that input a correct procedure must
ask both the selector and that bit, possibly among repeated or extra
questions. Thus the exhibited worst price is also optimal.
-/

namespace SHIGURE.Query.Selected

open Decision
open scoped NNReal ENNReal

variable {m : ℕ}

/-- §21.10. Every actual run of the two-stage procedure costs at most
the selector plus one maximum-price bit. -/
theorem strategy_cost_le (s : ℝ≥0) (c : Fin m → ℝ≥0) :
    worstCost read (strategy m) (charge s c) ≤ ((s + peak c : ℝ≥0) : ℝ≥0∞) := by
  apply worstCost_le_iff.mpr
  intro x js z run
  rw [(run.unique (strategy_runs x)).1, run_price]
  exact ENNReal.coe_le_coe.mpr (add_le_add le_rfl (le_peak c x.1))

/-- A single run at the mixed table forces the price of a designated
bit as well as the selector. Repetitions can only increase this price. -/
theorem cost_forced (hm : 2 ≤ m) (s : ℝ≥0) (c : Fin m → ℝ≥0) (i : Fin m)
    {r : Rule (Reply (m := m)) Bool} (hc : Correct read valid r) :
    ((s + c i : ℝ≥0) : ℝ≥0∞) ≤ worstCost read r (charge s c) := by
  obtain ⟨js, z, run, _⟩ := hc (base i)
  rw [← pair_price]
  refine le_trans ?_ ((setCost_le_runCost (charge s c) js).trans
    (run.runCost_le_worstCost (charge s c)))
  exact Finset.sum_le_sum_of_subset_of_nonneg (run_forces hm i hc run) (by simp)

/-- §21.10. The selector-first procedure attains the exact claimed worst cost. -/
theorem strategy_cost (hm : 2 ≤ m) (s : ℝ≥0) (c : Fin m → ℝ≥0) :
    worstCost read (strategy m) (charge s c) = ((s + peak c : ℝ≥0) : ℝ≥0∞) := by
  apply le_antisymm (strategy_cost_le s c)
  obtain ⟨i, e⟩ := peak_attained hm c
  rw [e]
  exact cost_forced hm s c i (correct_strategy m)

/-- §21.10. No other correct adaptive procedure can improve the price,
even with free queries. -/
theorem adaptive_cost (hm : 2 ≤ m) (s : ℝ≥0) (c : Fin m → ℝ≥0) :
    adaptiveCost read valid (charge s c) = ((s + peak c : ℝ≥0) : ℝ≥0∞) := by
  refine le_antisymm (((correct_strategy m).adaptiveCost_le _).trans (strategy_cost_le s c)) ?_
  obtain ⟨i, e⟩ := peak_attained hm c
  rw [e]
  exact le_adaptiveCost fun _ hc => cost_forced hm s c i hc

end SHIGURE.Query.Selected
