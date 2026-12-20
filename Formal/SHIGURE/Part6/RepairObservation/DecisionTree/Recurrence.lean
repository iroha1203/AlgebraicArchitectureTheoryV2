import Formal.SHIGURE.Part6.RepairObservation.DecisionTree.Optimal
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-! # Real-valued recurrence and optimal finite trees

## Implementation notes

Theorem 21.20 quantifies over arbitrary reply types and outputs. The
mathematical recurrence below chooses equality tests only to write finite
images and fibers. The proof uses the identity interpretation of real
weights, instantiating the same finite search later used with rational
weights. The result compares a recursively computed minimum directly to
the infimum over all correct history rules.
-/

namespace SHIGURE.Query.DecisionTree

open Decision
open scoped NNReal ENNReal

universe u v w z
variable {U : Type u} {J : Type v} {A : J → Type w} {Z : Type z}
variable [Finite J] {q : ∀ j : J, U → A j} {p : U → Z} {s : Finset U}

/-- Theorem 21.20, nonterminal case. The upper bound follows by selecting
a split of smallest computed price, using its optimal child trees.
The reverse inequality allows every terminating history rule. -/
theorem value_eq_bellman [∀ j, DecidableEq (A j)] (q : ∀ j : J, U → A j)
    (c : J → ℝ≥0) (non : ¬ Uniform p s) :
    value q p c s = bellman q c s (value q p c) := by
  classical
  letI := Fintype.ofFinite J
  let js := (Finset.univ : Finset J).toList
  have cols : ∀ j, j ∈ js := fun j => Finset.mem_toList.mpr (Finset.mem_univ j)
  have rows : ∀ x ∈ s, x ∈ s.toList := fun _ hx => Finset.mem_toList.mpr hx
  have hm : Monotone (AddMonoidHom.id ℝ≥0) := monotone_id
  refine le_antisymm ?_ (bellman_le_value q c non)
  refine (value_le_search hm q p c js (s.card + 1) rows).trans ?_
  apply search_step_le_bellman hm cols non
  intro j split a
  exact search_le_value hm q p c s.toList cols (fiber_card_le (Nat.le_succ s.card) split a)

open scoped Classical in
/-- Theorem 21.20. Full recurrence, with zero for an empty or constant
state, and the empty minimum equal to infinity. The finite maximum uses
the exact answer image, never an ambient response alphabet. -/
theorem value_recurrence (q : ∀ j : J, U → A j) (p : U → Z)
    (c : J → ℝ≥0) (s : Finset U) :
    value q p c s =
      if Uniform p s then 0
      else ⨅ j : {j // 1 < (replies q s j).card},
        (c j.val : ℝ≥0∞) + (replies q s j.val).sup
          (fun y => value q p c (fiber q s j.val y)) := by
  split
  · exact value_uniform q c ‹_›
  · exact value_eq_bellman q c ‹_›

/-- Theorem 21.20. A finite nonterminal value is attained by an actual
splitting question, with all its child values finite. -/
theorem exists_min_split [∀ j, DecidableEq (A j)] (c : J → ℝ≥0)
    (non : ¬ Uniform p s) (finite : value q p c s < ∞) :
    ∃ j, 1 < (replies q s j).card ∧
      value q p c s = splitCost q c s (value q p c) j ∧
      ∀ y ∈ replies q s j, value q p c (fiber q s j y) < ∞ := by
  haveI : Nonempty {j // 1 < (replies q s j).card} := by
    by_contra hn
    exact finite.ne (value_eq_top_of_no_split q c non (fun j hj => hn ⟨⟨j, hj⟩⟩))
  obtain ⟨j, ej⟩ := exists_eq_ciInf_of_finite
    (f := fun j : {j // 1 < (replies q s j).card} => splitCost q c s (value q p c) j.val)
  have e := (value_eq_bellman q c non).trans ej.symm
  refine ⟨j.val, j.property, e, ?_⟩
  rw [e] at finite
  intro y hy
  exact (ENNReal.add_lt_top.mp ((child_le_splitCost c (value q p c) hy).trans_lt finite)).2

/-- Theorem 21.20. A nonterminal state is impossible exactly when every
split has an impossible realized child. This includes an empty family of
splits and rules out even correct procedures with zero-cost repetitions. -/
theorem value_eq_top_iff_child [∀ j, DecidableEq (A j)] (c : J → ℝ≥0)
    (non : ¬ Uniform p s) :
    value q p c s = ∞ ↔
      ∀ j, 1 < (replies q s j).card →
        ∃ y ∈ replies q s j, value q p c (fiber q s j y) = ∞ := by
  constructor
  · intro h j split
    have ne := Finset.card_pos.mp (lt_trans Nat.zero_lt_one split)
    obtain ⟨y, hy, eq⟩ := splitCost_attained c (value q p c) ne
    refine ⟨y, hy, ?_⟩
    by_contra hfin
    have le : value q p c s ≤ splitCost q c s (value q p c) j :=
      (value_eq_bellman q c non).le.trans (bellman_le split)
    rw [eq] at le
    have lt : value q p c s < ∞ := le.trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.coe_lt_top, lt_top_iff_ne_top.mpr hfin⟩)
    exact lt.ne h
  · intro h
    by_contra hfin
    obtain ⟨j, split, _, children⟩ :=
      exists_min_split (q := q) c non (lt_top_iff_ne_top.mpr hfin)
    obtain ⟨y, hy, inf⟩ := h j split
    exact (children y hy).ne inf

open scoped Classical in
/-- Theorem 21.20. The finite optimum is attained by a tree with an
explicit evaluation budget of at most one query per candidate. -/
theorem exists_optimal_tree {c : J → ℝ≥0} (finite : value q p c s < ∞) :
    ∃ tree : Tree A Z, Correct (restricted q s) (goal p s) tree.compile ∧
      worstCost (restricted q s) tree.compile c = value q p c s ∧
      ∀ x ∈ s, execute tree.compile (fun j => q j x) [] s.card = some (p x) := by
  letI := Fintype.ofFinite J
  let js := (Finset.univ : Finset J).toList
  have cols : ∀ j, j ∈ js := fun j => Finset.mem_toList.mpr (Finset.mem_univ j)
  have rows : ∀ x ∈ s, x ∈ s.toList := fun _ hx => Finset.mem_toList.mpr hx
  have hm : Monotone (AddMonoidHom.id ℝ≥0) := monotone_id
  have proof := search_optimal (q := q) (p := p) (c := c) hm rows cols
    (le_refl s.card) finite
  exact ⟨_, proof⟩

end SHIGURE.Query.DecisionTree
