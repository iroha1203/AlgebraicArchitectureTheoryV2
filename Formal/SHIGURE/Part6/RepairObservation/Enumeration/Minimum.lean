import Formal.SHIGURE.Part6.RepairObservation.Enumeration.Correct
import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Count
import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Weighted

/-! # Exact execution length and static minimum of finite enumeration

## Implementation notes

The generated rule has a fixed, duplicate-free schedule. This computes
the static minimum of Proposition 21.9(5) and gives the exact worst cost
of that particular rule under arbitrary nonnegative prices. An empty
problem also has an empty schedule. The comparison with other adaptive
procedures uses the separate linear argument of Theorem 21.6.
-/

namespace SHIGURE.Query.Enumeration

open Decision
open scoped NNReal ENNReal

universe u v w z
variable {U : Type u} {J : Type v} {A : J → Type w} {Z : Type z}
variable [DecidableEq J] [∀ j, DecidableEq (A j)]
variable {q : ∀ j, U → A j} {valid : U → Z → Prop} [∀ x, DecidablePred (valid x)]
variable {cols : List J} {us : List U} {zs : List Z} {js : List J}
variable {columns : ∀ j, j ∈ cols} {rows : ∀ x, x ∈ us} {all : ∀ z, z ∈ zs}
variable {r : Rule A Z}

/-- Proposition 21.9(5). The returned length is exactly the static minimum. -/
theorem solve_staticCount (e : solve q valid columns rows all = .inr (js, r)) :
    staticCount q valid = js.length := by
  obtain ⟨_, nodup, sel, least⟩ := solve_positive e
  unfold staticCount
  apply le_antisymm
  · rw [← List.toFinset_card_of_nodup nodup]
    exact minCount_le sel
  · exact le_minCount fun t ht => ENat.coe_le_coe.mpr (least t ht)

/-- API if no observations are needed. -/
theorem solve_nil (e : solve q valid columns rows all = .inr (js, r))
    (sel : Selects (observe q (∅ : Set J)) valid) : js = [] := by
  have le := (solve_positive e).2.2.2 ∅ (by rw [Finset.coe_empty]; exact sel)
  exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero le)

/-- Proposition 21.9(5). Empty input and common constant outputs lead
to actual rules with empty schedules. -/
theorem solve_zero (columns : ∀ j, j ∈ cols) (rows : ∀ x, x ∈ us)
    (all : ∀ z, z ∈ zs) (sel : Selects (observe q (∅ : Set J)) valid) :
    ∃ r, solve q valid columns rows all = .inr ([], r) ∧ Correct q valid r := by
  cases e : solve q valid columns rows all with
  | inl pair =>
    obtain ⟨x, f⟩ := pair
    obtain ⟨z, good⟩ := (selects_iff_common _ _).mp sel x
    obtain ⟨y, _, _, bad⟩ := (solve_negative e).2 z
    exact (bad (good y (observe_eq_iff.mpr fun j hj => False.elim hj))).elim
  | inr pair =>
    obtain ⟨js, r⟩ := pair
    obtain rfl := solve_nil e sel
    exact ⟨r, rfl, (solve_positive e).1⟩

/-- API for the constant failure responses when the fiber is entirely insoluble. -/
theorem solve_constant (q : ∀ j, U → A j) (columns : ∀ j, j ∈ cols)
    (rows : ∀ x, x ∈ us) (all : ∀ z, z ∈ zs) (z : Z) (good : ∀ x, valid x z) :
    ∃ r, solve q valid columns rows all = .inr ([], r) ∧ Correct q valid r :=
  solve_zero columns rows all ((selects_iff_common _ _).mpr fun _ => ⟨z, fun y _ => good y⟩)

/-- Every completed execution has exactly the selected schedule. -/
theorem solve_schedule (e : solve q valid columns rows all = .inr (js, r))
    {x : U} {ks : List J} {z : Z} (run : Runs q r x [] ks z) : ks = js := by
  obtain ⟨_, other, _, _⟩ := solve_runs e x
  exact (run.unique other).1

/-- Proposition 21.9(5). The reported length is the worst execution length,
including on empty input. -/
theorem solve_worstCount (e : solve q valid columns rows all = .inr (js, r)) :
    worstCount q r = js.length := by
  apply le_antisymm
  · exact worstCount_le_iff.mpr fun _ _ _ h => (solve_schedule e h) ▸ le_rfl
  · cases isEmpty_or_nonempty U with
    | inl h =>
      rw [solve_nil e ((selects_iff_common _ _).mpr fun x => isEmptyElim x)]
      exact bot_le
    | inr h =>
      obtain ⟨x⟩ := h
      obtain ⟨_, run, _, _⟩ := solve_runs e x
      exact run.length_le_worstCount

/-- API for the same procedure with nonnegative real query prices.
Its exact price is the sum over the returned set. -/
theorem solve_worstCost (e : solve q valid columns rows all = .inr (js, r))
    (c : J → ℝ≥0) : worstCost q r c = setCost c js.toFinset := by
  rw [setCost, List.sum_toFinset _ (solve_positive e).2.1]
  change worstCost q r c = runCost c js
  apply le_antisymm
  · apply worstCost_le_iff.mpr
    intro x ks z run
    rw [solve_schedule e run]
  · cases isEmpty_or_nonempty U with
    | inl h =>
      rw [solve_nil e ((selects_iff_common _ _).mpr fun x => isEmptyElim x)]
      exact bot_le
    | inr h =>
      obtain ⟨x⟩ := h
      obtain ⟨_, run, _, _⟩ := solve_runs e x
      exact run.runCost_le_worstCost c

end SHIGURE.Query.Enumeration
