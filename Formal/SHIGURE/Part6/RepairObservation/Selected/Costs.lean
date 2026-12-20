import Formal.SHIGURE.Part6.RepairObservation.Selected.Static
import Formal.SHIGURE.Part6.RepairObservation.Selected.Weighted

/-! # Exact static price and the strict adaptive advantage

## Implementation notes

The last example in §21.10 uses the static criterion of Proposition
21.16 without any new finiteness or positivity assumptions on the
selector price. The two optima use the same primitive queries and
decision problem. The complete fixed schedule pays the full sum,
whereas the adaptive rule pays at most the selector plus the maximum.
-/

namespace SHIGURE.Query.Selected

open Decision
open scoped NNReal ENNReal

variable {m : ℕ}

/-- §21.10. The fixed order covers all the questions without repetition. -/
theorem schedule_nodup (m : ℕ) : (schedule m).Nodup := by
  rw [schedule, List.nodup_cons]
  exact ⟨by simp, (List.nodup_finRange m).map (fun _ _ h => Option.some.inj h)⟩

/-- The static schedule reads the entire primitive question table. -/
theorem schedule_toFinset (m : ℕ) :
    (schedule m).toFinset = (Finset.univ : Finset (Question m)) := by
  ext j
  cases j <;> simp [schedule]

/-- §21.10. Every actual execution of the full static order incurs
the selector price plus the sum of all bit prices. -/
theorem schedule_charge (s : ℝ≥0) (c : Fin m → ℝ≥0) :
    runCost (charge s c) (schedule m) = ((s + ∑ i, c i : ℝ≥0) : ℝ≥0∞) := by
  rw [← full_price, ← schedule_toFinset m, setCost, List.sum_toFinset _ (schedule_nodup m)]
  rfl

/-- §21.10. The optimal static schedule must incur that full sum. -/
theorem static_cost (hm : 2 ≤ m) (s : ℝ≥0) (c : Fin m → ℝ≥0) :
    staticCost read valid (charge s c) = ((s + ∑ i, c i : ℝ≥0) : ℝ≥0∞) := by
  rw [← full_price]
  refine le_antisymm (minCost_le _ ((selects_finset_iff hm).mpr rfl)) (le_minCost ?_)
  intro t ht
  rw [(selects_finset_iff hm).mp ht]

/-- Weighted form of Proposition 21.16 in §21.10. The selector-first
procedure itself achieves the optimum and strictly beats the best
static price if every bit has positive cost. -/
theorem weighted_gap (hm : 2 ≤ m) (s : ℝ≥0) (c : Fin m → ℝ≥0) (pos : ∀ i, 0 < c i) :
    staticCost read valid (charge s c) = ((s + ∑ i, c i : ℝ≥0) : ℝ≥0∞) ∧
      worstCost read (strategy m) (charge s c) = ((s + Finset.univ.sup c : ℝ≥0) : ℝ≥0∞) ∧
      adaptiveCost read valid (charge s c) = worstCost read (strategy m) (charge s c) ∧
      adaptiveCost read valid (charge s c) < staticCost read valid (charge s c) := by
  rw [static_cost hm, strategy_cost hm, adaptive_cost hm]
  exact ⟨rfl, rfl, rfl, ENNReal.coe_lt_coe.mpr (add_lt_add_of_le_of_lt le_rfl
    (peak_lt_sum hm pos))⟩

end SHIGURE.Query.Selected
