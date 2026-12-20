import Formal.SHIGURE.Part6.OverwritePareto.Examples.Independent
import Formal.SHIGURE.Part6.OverwritePareto.Examples.Costs
import Formal.SHIGURE.Part6.OverwritePareto.Examples.Queries
import Formal.SHIGURE.Part6.OverwritePareto.Choice.Scope

/-! # Rechecking failure on the two independent faces of Example 21.33

## Implementation notes

The scopes use the same input family, oracle, prices and set of possible
answers. A concrete replacement stays permitted under inclusion. At input
zero the old failure answer becomes invalid, so even an adaptive rule
that was correct for the smaller scope cannot be reused unchanged.
-/

namespace SHIGURE.Ariadne.Overwrite.Independent
open Network SHIGURE.Overwrite Query.Decision
open scoped SHIGURE.Ariadne.Overwrite NNReal ENNReal

local notation "F" => ZMod 2
local notation "Values" => (fun K : Finset (Edge Unit) => K → F)
local notation "law" => (fun (K : Finset (Edge Unit)) (t : F) (a : K → F) =>
  Primitives.Laws (data F) K a t)
local notation "ok" => Choice.valid (V := Values) law
local notation "Q" => reading (data F) g

/-- Example 21.33. Concrete success satisfies the preservation part of
Theorem 21.32. The old failure at zero does not survive. -/
theorem recheck :
    (∀ t r, ok noneSet t (some r) → ok first t (some r)) ∧
      ok noneSet 0 none ∧ ¬ ok first 0 none := by
  refine ⟨fun _ _ h => Choice.preserve_repair (show noneSet ≤ first from Finset.empty_subset _)
    (fun _ _ _ _ e => e) h, (valid_noneSet_iff 0 none).mpr rfl, ?_⟩
  rw [valid_first_iff, answer_zero]
  exact fun h => by cases h

/-- Example 21.33. Reusing any formerly correct history rule on the
new scope returns an incorrect failure at the same input zero. -/
theorem old_rule_fails {r : Rule (fun _ : Unit => F) (Choice.Output Values)}
    (hc : Correct Q (ok noneSet) r) : ¬ Correct Q (ok first) r := by
  intro hc'
  obtain ⟨js, z, e, h⟩ := hc 0
  have hz := hc'.valid_of_runs e
  rw [(valid_noneSet_iff 0 z).mp h] at hz
  exact recheck.2.2 hz

/-- The empty permission set needs no readings because the first
face is inconsistent for every input. -/
theorem cost_noneSet :
    staticCost Q (ok noneSet) (fun _ => 1) = 0 ∧ adaptiveCost Q (ok noneSet) (fun _ => 1) = 0 :=
  costs_zero_of_common _ _ none fun t => (valid_noneSet_iff t none).mpr rfl

/-- The permitted first-edge repair at zero and the failure answer
at one cannot coincide. This includes every allowed subset. -/
theorem incompatible_first (z : Choice.Output Values) :
    ok first 0 z → ¬ ok first 1 z := by
  rw [valid_first_iff, valid_first_iff, answer_zero, answer_one]
  rintro rfl h
  cases h

/-- The decoder receives only the value from the untouched second
edge. It returns exactly the required pair or failure. -/
theorem first_answer (t : F) : ok first t (answer (Q () t)) := by
  rw [valid_first_iff, reading_g]

/-- Example 21.33. The actual history procedure attains cost one
and asks no further questions in either branch. -/
theorem correct_first :
    Correct Q (ok first) (readAndDecode answer) ∧
      worstCost Q (readAndDecode answer) (fun _ => 1) = 1 := by
  have hc := correct_readAndDecode Q answer first_answer
  refine ⟨hc, le_antisymm (worstCost_le_iff.mpr ?_) ?_⟩
  · intro t js z e
    rw [(e.unique (runs_readAndDecode Q answer t)).1, runCost_cons, runCost_nil, add_zero,
      ENNReal.coe_one]
  · simpa only [ENNReal.coe_one] using
      price_le_worstCost_of_incompatible Q (fun _ => 1) 0 1 incompatible_first hc

/-- Example 21.33. With the first edge permitted, the unit-price
reading becomes necessary for both static and adaptive procedures. -/
theorem cost_first :
    staticCost Q (ok first) (fun _ => 1) = 1 ∧ adaptiveCost Q (ok first) (fun _ => 1) = 1 := by
  simpa only [ENNReal.coe_one] using
    costs_of_single_reading Q (fun _ => 1) (valid := ok first)
      answer first_answer 0 1 incompatible_first

/-- The solvability inclusion is strict and both optimal costs
increase, isolating the missing hypothesis in Theorem 21.32. -/
theorem increase :
    Choice.solv (V := Values) law noneSet ⊂ Choice.solv (V := Values) law first ∧
      staticCost Q (ok noneSet) (fun _ => 1) < staticCost Q (ok first) (fun _ => 1) ∧
      adaptiveCost Q (ok noneSet) (fun _ => 1) < adaptiveCost Q (ok first) (fun _ => 1) := by
  rw [solv_noneSet, solv_first, cost_noneSet.1, cost_noneSet.2, cost_first.1, cost_first.2]
  exact ⟨Set.empty_ssubset.mpr (Set.singleton_nonempty _), zero_lt_one, zero_lt_one⟩

end SHIGURE.Ariadne.Overwrite.Independent
