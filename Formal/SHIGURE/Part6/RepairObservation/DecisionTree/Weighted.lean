import Formal.SHIGURE.Part6.RepairObservation.DecisionTree.Search
import Formal.SHIGURE.Part6.RepairObservation.DecisionTree.Semantics

/-! # Comparing finite search scores with real weights

## Implementation notes

The proof of Theorem 21.20 works uniformly for real and rational prices.
A monotone additive map to the nonnegative reals transports each finite
score. Mathlib's `WithTop.map` preserves the distinct failure value.
This lets the search use exact rational comparisons all the way through,
including when some branches fail.
-/

namespace SHIGURE.Query.DecisionTree

open scoped NNReal ENNReal

universe u v w z k
variable {K : Type k} [AddMonoid K]

/-- API for interpreting a search score in the complete order used by §21.10. -/
noncomputable def interpret (f : K →+ ℝ≥0) (x : WithTop K) : ℝ≥0∞ :=
  WithTop.map f x

/-- API for a finite price. -/
theorem interpret_coe (f : K →+ ℝ≥0) (x : K) :
    interpret f (x : WithTop K) = (f x : ℝ≥0∞) := rfl

/-- API for the cost of a terminal state. -/
theorem interpret_zero (f : K →+ ℝ≥0) : interpret f 0 = 0 :=
  map_zero f.withTopMap

/-- API for the cost of a failed search. -/
theorem interpret_top (f : K →+ ℝ≥0) : interpret f ⊤ = ∞ := rfl

/-- Theorem 21.20. Exact interpretation distinguishes failure from any
finite price. -/
theorem interpret_eq_top_iff {f : K →+ ℝ≥0} {x : WithTop K} :
    interpret f x = ∞ ↔ x = ⊤ := by
  induction x with
  | top => exact iff_of_true rfl rfl
  | coe a => exact iff_of_false ENNReal.coe_ne_top WithTop.coe_ne_top

/-- API for charging a first question and the remaining branch. -/
theorem interpret_add (f : K →+ ℝ≥0) (x y : WithTop K) :
    interpret f (x + y) = interpret f x + interpret f y :=
  WithTop.map_add f x y

variable [LinearOrder K] {f : K →+ ℝ≥0}

/-- API preserving a comparison made by the finite search. -/
theorem interpret_mono (hm : Monotone f) : Monotone (interpret f) :=
  hm.withTop_map

variable [OrderBot K]

/-- API for taking a finite maximum, also when the reply set is empty. -/
theorem interpret_sup (hm : Monotone f) {B : Type*} (ys : Finset B)
    (g : B → WithTop K) :
    interpret f (ys.sup g) = ys.sup (fun y => interpret f (g y)) := by
  have hb : interpret f ⊥ = ⊥ :=
    bot_unique (((interpret_mono hm) (bot_le (a := (0 : WithTop K)))).trans
      (interpret_zero f).le)
  exact Finset.comp_sup_eq_sup_comp_of_is_total (interpret f) (interpret_mono hm) hb

variable {U : Type u} {J : Type v} {A : J → Type w} {Z : Type z}
variable [∀ j, DecidableEq (A j)]

/-- Theorem 21.20. Interpreting the machine score of a split computes
the same operation as in the real-valued recurrence. -/
theorem interpret_price (hm : Monotone f) (q : ∀ j : J, U → A j) (c : J → K)
    (s : Finset U) (next : Finset U → WithTop K × Tree A Z) (j : J) :
    interpret f (price q c s next j) =
      splitCost q (f ∘ c) s (fun t => interpret f (next t).1) j := by
  rw [price, interpret_add, interpret_coe, interpret_sup hm]
  rfl

/-- API for a single branch of the selected split. Its cost together
with the first question is at most the computed score. -/
theorem child_cost_le (hm : Monotone f) {q : ∀ j : J, U → A j} {s : Finset U}
    (c : J → K) (next : Finset U → WithTop K × Tree A Z) {j : J} {a : A j}
    (ha : a ∈ replies q s j) :
    (f (c j) : ℝ≥0∞) + interpret f (next (fiber q s j a)).1 ≤
      interpret f (price q c s next j) := by
  rw [interpret_price hm]
  exact child_le_splitCost (f ∘ c) (fun t => interpret f (next t).1) ha

end SHIGURE.Query.DecisionTree
