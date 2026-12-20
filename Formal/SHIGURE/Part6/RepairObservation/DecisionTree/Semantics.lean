import Formal.SHIGURE.Part6.RepairObservation.DecisionTree.Restriction
import Formal.SHIGURE.Part6.RepairObservation.DecisionTree.Tree

/-! # Cost of a first question

## Implementation notes

A general history rule need not split the candidates at each step.
The suffix comparison is therefore stated for any nonempty subset
giving a fixed answer, including the whole state. This lets us discard
a predictable question without increasing cost. At a genuine split the
same comparison is applied to a child attaining the maximum.
-/

namespace SHIGURE.Query.DecisionTree

open Decision
open scoped NNReal ENNReal

universe u v w z
variable {U : Type u} {J : Type v} {A : J → Type w} {Z : Type z}
variable {q : ∀ j : J, U → A j} {p : U → Z} {s t : Finset U} {r : Rule A Z}
variable {j : J} {a : A j}

/-- §21.10. A rule which starts by returning a final output can be
correct only at a terminal state. -/
theorem uniform_of_stop (hc : Correct (restricted q s) (goal p s) r)
    {z : Z} (d : r [] = some (.inr z)) : Uniform p s := by
  have eq (x : s) : p x.val = z := hc.valid_of_runs (x := x) (.stop d)
  exact fun x hx y hy => (eq ⟨x, hx⟩).trans (eq ⟨y, hy⟩).symm

/-- §21.10. Continue a correct procedure on candidates agreeing with its
first answer. A constant question permits taking the whole original set. -/
theorem correct_after (hc : Correct (restricted q s) (goal p s) r)
    (d : r [] = some (.inl j)) (fixed : ∀ x ∈ t, x ∈ s ∧ q j x = a) :
    Correct (restricted q t) (goal p t) (after r j a) := by
  apply correct_iff.mpr
  intro x hx
  obtain ⟨hs, ha⟩ := fixed x hx
  obtain ⟨js, run⟩ := correct_iff.mp hc x hs
  cases js with
  | nil => cases Option.some.inj (d.symm.trans (runs_nil_iff.mp run))
  | cons k ks =>
    have e : j = k := Sum.inl.inj (Option.some.inj (d.symm.trans (runs_cons_iff.mp run).1))
    subst k
    rw [← ha]
    exact ⟨ks, (runs_step_iff d).mp run⟩

/-- §21.10. Charge the first query even if it leaves the state unchanged.
The largest suffix cost is attained because the candidate set is finite. -/
theorem add_worst_after_le (hc : Correct (restricted q s) (goal p s) r)
    (d : r [] = some (.inl j)) (fixed : ∀ x ∈ t, x ∈ s ∧ q j x = a)
    (ht : t.Nonempty) (c : J → ℝ≥0) :
    (c j : ℝ≥0∞) + worstCost (restricted q t) (after r j a) c ≤
      worstCost (restricted q s) r c := by
  obtain ⟨x, hx, js, run, he⟩ := worst_attained (correct_after hc d fixed) ht c
  obtain ⟨hs, ha⟩ := fixed x hx
  have e : Runs q r x [] (j :: js) (p x) := by
    rw [runs_step_iff d, ha]
    exact run
  rw [he, ← runCost_cons]
  exact runCost_le_worst hs e c

variable [∀ j, DecidableEq (A j)]

/-- The term in the minimum for question `j` in Theorem 21.20. -/
noncomputable def splitCost (q : ∀ j : J, U → A j) (c : J → ℝ≥0)
    (s : Finset U) (V : Finset U → ℝ≥0∞) (j : J) : ℝ≥0∞ :=
  (c j : ℝ≥0∞) + (replies q s j).sup (fun y => V (fiber q s j y))

/-- Bounding each realized child bounds the price of the entire split. -/
theorem splitCost_mono {c : J → ℝ≥0} {V W : Finset U → ℝ≥0∞}
    (h : ∀ y ∈ replies q s j, V (fiber q s j y) ≤ W (fiber q s j y)) :
    splitCost q c s V j ≤ splitCost q c s W j :=
  add_le_add le_rfl (Finset.sup_mono_fun h)

/-- Every realized reply contributes the first charge and its continuation. -/
theorem child_le_splitCost (c : J → ℝ≥0) (V : Finset U → ℝ≥0∞) (ha : a ∈ replies q s j) :
    (c j : ℝ≥0∞) + V (fiber q s j a) ≤ splitCost q c s V j :=
  add_le_add le_rfl (Finset.le_sup (f := fun y => V (fiber q s j y)) ha)

/-- The worst child is attained, provided the question has a realized reply. -/
theorem splitCost_attained (c : J → ℝ≥0) (V : Finset U → ℝ≥0∞)
    (h : (replies q s j).Nonempty) :
    ∃ y ∈ replies q s j, splitCost q c s V j = (c j : ℝ≥0∞) + V (fiber q s j y) := by
  obtain ⟨y, hy, e⟩ := (replies q s j).exists_mem_eq_sup h (fun a => V (fiber q s j a))
  exact ⟨y, hy, congrArg ((c j : ℝ≥0∞) + ·) e⟩

/-- Theorem 21.20. The recurrence on nonterminal states, including the
empty minimum when there is no useful split. -/
noncomputable def bellman (q : ∀ j : J, U → A j) (c : J → ℝ≥0)
    (s : Finset U) (V : Finset U → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ j : {j // 1 < (replies q s j).card}, splitCost q c s V j.val

/-- API for bounding the result by one genuine split. -/
theorem bellman_le {c : J → ℝ≥0} {V : Finset U → ℝ≥0∞}
    (h : 1 < (replies q s j).card) : bellman q c s V ≤ splitCost q c s V j :=
  iInf_le (fun a : {j // 1 < (replies q s j).card} => splitCost q c s V a.val) ⟨j, h⟩

/-- API for lower bounds covering every split. -/
theorem le_bellman {c : J → ℝ≥0} {V : Finset U → ℝ≥0∞} {b : ℝ≥0∞}
    (h : ∀ j, 1 < (replies q s j).card → b ≤ splitCost q c s V j) :
    b ≤ bellman q c s V :=
  le_iInf fun j => h j.val j.property

/-- §21.10. The minimum over no splitting questions has value infinity. -/
theorem bellman_eq_top (c : J → ℝ≥0) (V : Finset U → ℝ≥0∞)
    (h : ∀ j, ¬ 1 < (replies q s j).card) : bellman q c s V = ∞ :=
  top_unique (le_bellman fun j hj => (h j hj).elim)

/-- Theorem 21.20, lower bound at a genuine first split. Select the
worst realized reply and use the continued rule as a competitor there. -/
theorem splitCost_le_worst (hc : Correct (restricted q s) (goal p s) r)
    (d : r [] = some (.inl j)) (split : 1 < (replies q s j).card) (c : J → ℝ≥0) :
    splitCost q c s (value q p c) j ≤ worstCost (restricted q s) r c := by
  have ne := Finset.card_pos.mp (lt_trans Nat.zero_lt_one split)
  obtain ⟨y, hy, eq⟩ := splitCost_attained c (value q p c) ne
  have fixed : ∀ x ∈ fiber q s j y, x ∈ s ∧ q j x = y := fun _ hx => mem_fiber.mp hx
  rw [eq]
  exact (add_le_add le_rfl ((correct_after hc d fixed).adaptiveCost_le c)).trans
    (add_worst_after_le hc d fixed (fiber_nonempty hy) c)

end SHIGURE.Query.DecisionTree
