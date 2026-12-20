import Formal.SHIGURE.Part6.RepairObservation.DecisionTree.Upper
import Formal.SHIGURE.Part6.RepairObservation.DecisionTree.Lower

/-! # Optimality of the finite search

## Implementation notes

Theorem 21.20 combines two independent directions. The computed value
bounds every competitor from below by induction over the remaining
depth and the first useful split lemma. Conversely, each finite score
has already been realized by a compiled history rule. Only the former
direction needs complete coverage of the columns, and only the latter
needs coverage of the rows.
-/

namespace SHIGURE.Query.DecisionTree

open Decision
open scoped NNReal ENNReal

universe u v w z k
variable {U : Type u} {J : Type v} {A : J → Type w} {Z : Type z} {K : Type k}
variable [DecidableEq U] [DecidableEq Z] [∀ j, DecidableEq (A j)]
variable [AddMonoid K] [LinearOrder K] [OrderBot K]
variable {q : ∀ j : J, U → A j} {p : U → Z} {s : Finset U} {us : List U} {js : List J}
variable {f : K →+ ℝ≥0} {c : J → K} {n : ℕ}

/-- §21.10. A minimum-score question is at most as expensive as the
recurrence when the child calculations provide lower bounds. -/
theorem search_step_le_bellman (hm : Monotone f) (cols : ∀ j, j ∈ js)
    (non : ¬ Uniform p s)
    (children : ∀ j, 1 < (replies q s j).card → ∀ y,
      interpret f (search q p c us js n (fiber q s j y)).1 ≤
        value q p (f ∘ c) (fiber q s j y)) :
    interpret f (search q p c us js (n + 1) s).1 ≤
      bellman q (f ∘ c) s (value q p (f ∘ c)) := by
  cases h : chooseSplit q c js s (search q p c us js n) with
  | none => exact le_top.trans (bellman_eq_top _ _ (chooseSplit_none cols h)).ge
  | some j =>
    rw [search_some non h]
    apply le_bellman
    intro i hi
    refine (interpret_mono hm (chooseSplit_min cols h hi)).trans ?_
    rw [interpret_price hm]
    exact splitCost_mono fun a _ => children i hi a

/-- Theorem 21.20. With enough depth, no correct adaptive rule beats the
finite calculation, including when the calculation reports failure. -/
theorem search_le_value (hm : Monotone f) (q : ∀ j : J, U → A j) (p : U → Z)
    (c : J → K) (us : List U) (cols : ∀ j, j ∈ js) (depth : s.card ≤ n) :
    interpret f (search q p c us js n s).1 ≤ value q p (f ∘ c) s := by
  induction n generalizing s with
  | zero =>
    rw [search_uniform (uniform_of_card_zero p depth)]
    exact (interpret_zero f).le.trans bot_le
  | succ n ih =>
    by_cases h : Uniform p s
    · rw [search_uniform h]
      exact (interpret_zero f).le.trans bot_le
    exact (search_step_le_bellman hm cols h
      (fun _ split a => ih (fiber_card_le depth split a))).trans (bellman_le_value _ _ h)

/-- Theorem 21.20. The score agrees exactly with the unrestricted
adaptive optimum for a table covering the current problem. -/
theorem search_eq_value (hm : Monotone f) (q : ∀ j : J, U → A j) (p : U → Z)
    (c : J → K) (rows : ∀ x ∈ s, x ∈ us) (cols : ∀ j, j ∈ js) (depth : s.card ≤ n) :
    interpret f (search q p c us js n s).1 = value q p (f ∘ c) s :=
  le_antisymm (search_le_value hm q p c us cols depth)
    (value_le_search hm q p c js n rows)

/-- Theorem 21.20. In the finite-value case the returned tree is correct,
attains the optimum and terminates within the explicit depth bound. -/
theorem search_optimal [DecidableEq J] (hm : Monotone f) (rows : ∀ x ∈ s, x ∈ us)
    (cols : ∀ j, j ∈ js) (depth : s.card ≤ n) (finite : value q p (f ∘ c) s < ∞) :
    Correct (restricted q s) (goal p s) (search q p c us js n s).2.compile ∧
      worstCost (restricted q s) (search q p c us js n s).2.compile (f ∘ c) =
        value q p (f ∘ c) s ∧
      ∀ x ∈ s, execute (search q p c us js n s).2.compile (fun j => q j x) [] n =
        some (p x) := by
  have e := search_eq_value hm q p c rows cols depth
  have bounded := lt_of_le_of_lt e.le finite
  obtain ⟨hc, le⟩ := search_sound hm rows bounded
  exact ⟨hc, le_antisymm (le.trans e.le) (hc.adaptiveCost_le _),
    fun _ hx => execute_search hm rows bounded hx⟩

end SHIGURE.Query.DecisionTree
