import Formal.SHIGURE.Part6.RepairObservation.DecisionTree.Semantics

/-! # A lower bound for every adaptive procedure

## Implementation notes

Theorem 21.20 permits arbitrary repetitions, including zero-cost ones.
At a nonconstant state, choose a single input and follow its finite
execution until the first useful question. Induction on the length of
that execution, independently of the accumulated cost, shows that the
search cannot remain among predictable questions indefinitely.
-/

namespace SHIGURE.Query.DecisionTree

open Decision
open scoped NNReal ENNReal

universe u v w z
variable {U : Type u} {J : Type v} {A : J → Type w} {Z : Type z}
variable [∀ j, DecidableEq (A j)]
variable {q : ∀ j : J, U → A j} {p : U → Z} {s : Finset U} {r : Rule A Z}

/-- Theorem 21.20. A terminating run of a correct rule at a nonterminal
state must encounter a splitting question. Skipping the preceding
predictable questions cannot increase its bound on the whole state. -/
theorem first_split (c : J → ℝ≥0) (non : ¬ Uniform p s)
    (hc : Correct (restricted q s) (goal p s) r) {x : U} (hx : x ∈ s)
    {js : List J} {z : Z} (run : Runs q r x [] js z) :
    ∃ j, 1 < (replies q s j).card ∧
      splitCost q c s (value q p c) j ≤ worstCost (restricted q s) r c := by
  induction js generalizing r with
  | nil => exact (non (uniform_of_stop hc (runs_nil_iff.mp run))).elim
  | cons j js ih =>
    have d := (runs_cons_iff.mp run).1
    by_cases hs : 1 < (replies q s j).card
    · exact ⟨j, hs, splitCost_le_worst hc d hs c⟩
    have fixed : ∀ y ∈ s, y ∈ s ∧ q j y = q j x :=
      fun y hy => ⟨hy, uniform_of_not_split hs y hy x hx⟩
    obtain ⟨k, hk, le⟩ := ih (correct_after hc d fixed) ((runs_step_iff d).mp run)
    exact ⟨k, hk, le.trans (le_add_self.trans (add_worst_after_le hc d fixed ⟨x, hx⟩ c))⟩

/-- Theorem 21.20. The recurrence bounds the unrestricted adaptive
infimum from below, including when no useful question is available. -/
theorem bellman_le_value (q : ∀ j : J, U → A j) (c : J → ℝ≥0)
    (non : ¬ Uniform p s) : bellman q c s (value q p c) ≤ value q p c s := by
  apply le_adaptiveCost
  intro r hc
  obtain ⟨x, hx⟩ := nonempty_of_not_uniform non
  obtain ⟨js, run⟩ := correct_iff.mp hc x hx
  obtain ⟨_, hj, le⟩ := first_split c non hc hx run
  exact (bellman_le hj).trans le

/-- §21.10. A nonconstant state on which every question is predictable
has infinite value, even if all questions are free. -/
theorem value_eq_top_of_no_split (q : ∀ j : J, U → A j) (c : J → ℝ≥0)
    (non : ¬ Uniform p s) (h : ∀ j, ¬ 1 < (replies q s j).card) :
    value q p c s = ∞ :=
  top_unique ((bellman_eq_top c (value q p c) h).ge.trans (bellman_le_value q c non))

end SHIGURE.Query.DecisionTree
