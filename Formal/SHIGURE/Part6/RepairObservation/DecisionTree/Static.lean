import Formal.SHIGURE.Part6.RepairObservation.DecisionTree.Setup

/-! # Static observation as a hitting-set problem

## Implementation notes

The separating edges of Theorem 21.20 are sets of query indices. Their
use in the general equivalence does not need any enumeration of the
alphabet. Only the computable test enumerates the selected finite set.
The observation on the candidate subtype uses the same typed product as
the group action in §20.4.
-/

namespace SHIGURE.Query.DecisionTree

open Decision
open scoped NNReal ENNReal

universe u v w z
variable {U : Type u} {J : Type v} {A : J → Type w} {Z : Type z}
variable {q : ∀ j : J, U → A j} {p : U → Z} {s : Finset U} {t : Set J}

/-- Theorem 21.20, static criterion. Theorem 20.4's fiber constancy holds
exactly when the chosen indices hit all disagreement edges. -/
theorem sufficient_iff_hits :
    Sufficient (observe (restricted q s) t) (fun x => p x.val) ↔ Hits q p s t := by
  constructor
  · intro h x hx y hy ne
    by_contra miss
    apply ne
    apply h (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)
    apply observe_eq_iff.mpr
    intro j hj
    by_contra hne
    exact miss ⟨j, hj, hne⟩
  · intro h x y e
    by_contra ne
    obtain ⟨j, hj, sep⟩ := h x.val x.property y.val y.property ne
    exact sep (observe_eq_iff.mp e j hj)

/-- API for selecting the concrete required output on the actual image. -/
theorem selects_iff_hits :
    Selects (observe (restricted q s) t) (goal p s) ↔ Hits q p s t :=
  (selects_eq_iff _ (fun x : s => p x.val)).trans sufficient_iff_hits

/-- API for extending an admissible set, preserving every previous hit. -/
theorem Hits.mono {t' : Set J} (h : Hits q p s t) (le : t ⊆ t') : Hits q p s t' := by
  intro x hx y hy ne
  obtain ⟨j, hj, sep⟩ := h x hx y hy ne
  exact ⟨j, le hj, sep⟩

/-- Theorem 21.20, static value. The minimum is computed over finite
hitting sets of the disagreement hypergraph. -/
theorem staticValue_eq (q : ∀ j : J, U → A j) (p : U → Z) (c : J → ℝ≥0) (s : Finset U) :
    staticValue q p c s = minCost c (fun t : Finset J => Hits q p s t) :=
  staticCost_eq_minCost _ _ c _ (fun _ => selects_iff_hits)

/-- Theorem 21.20. If no hitting set exists, the static minimum is infinite.
The converse uses finiteness of each individual price. -/
theorem staticValue_eq_top_iff (c : J → ℝ≥0) :
    staticValue q p c s = ∞ ↔ ¬ ∃ t : Finset J, Hits q p s t := by
  rw [staticValue_eq, minCost_eq_top_iff]

/-- Theorem 21.20. With finitely many questions, a feasible static problem
has a minimizing hitting set. -/
theorem staticValue_attained [Finite J] (c : J → ℝ≥0)
    (h : ∃ t : Finset J, Hits q p s t) :
    ∃ t : Finset J, Hits q p s t ∧ setCost c t = staticValue q p c s := by
  rw [staticValue_eq]
  exact exists_minCost c h

/-- Setting 21.19. The adaptive optimum always permits the best static schedule. -/
theorem value_le_staticValue (q : ∀ j : J, U → A j) (p : U → Z)
    (c : J → ℝ≥0) (s : Finset U) : value q p c s ≤ staticValue q p c s :=
  adaptiveCost_le_staticCost _ _ _

section Table

variable [∀ j, DecidableEq (A j)] [DecidableEq Z]

/-- Theorem 21.20. Check a finite selection by testing all candidate pairs. -/
def hitsTest (q : ∀ j : J, U → A j) (p : U → Z) (s : Finset U) (t : Finset J) : Bool :=
  decide (∀ x ∈ s, ∀ y ∈ s, p x ≠ p y → ∃ j ∈ t, q j x ≠ q j y)

/-- The static table test recognizes exactly the admissible sets. -/
theorem hitsTest_iff (t : Finset J) : hitsTest q p s t = true ↔ Hits q p s t := by
  rw [hitsTest, decide_eq_true_eq]
  rfl

end Table

end SHIGURE.Query.DecisionTree
