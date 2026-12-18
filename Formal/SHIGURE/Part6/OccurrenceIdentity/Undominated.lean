import Mathlib.Order.Preorder.Finite
import Mathlib.Order.RelClasses

/-! # Finite enumeration of undominated candidates in Theorem 17.11

## Implementation notes

The two comparisons in Theorem 17.11 act on whole candidates. Filtering
the original list retains every realizing family, even when several have
the same score. Selecting a single least score could miss incomparable
minimal scores in the componentwise order. Only strict comparison needs
to be decidable, so the algorithm never compares candidates for equality.
The proof uses the partial order induced by strict dominance locally.
-/

namespace SHIGURE.Occurrence

universe u v

variable {X : Type u} (lt : X → X → Prop) [DecidableRel lt] (xs : List X)

/-- Theorem 17.11 uses two finite scans to test each candidate against all
eligible competitors, with `lt y x` meaning that `y` strictly improves on `x`. -/
def undominated : List X :=
  xs.filter fun x => xs.all fun y => decide (¬ lt y x)

/-- Soundness and completeness of `undominated` require only the decision
procedure for strict comparison, even for an empty input list. -/
theorem mem_undominated (x : X) :
    x ∈ undominated lt xs ↔ x ∈ xs ∧ ∀ y ∈ xs, ¬ lt y x := by
  simp only [undominated, List.mem_filter, List.all_eq_true, decide_eq_true_eq]

/-- Relate the executable test in Theorem 17.11 to `MinimalFor` when the
comparison implements the strict order on tuples or on costs. -/
theorem mem_undominated_iff_minimalFor {α : Type v} [Preorder α] (score : X → α)
    (cmp : ∀ x y, lt x y ↔ score x < score y) (x : X) :
    x ∈ undominated lt xs ↔ MinimalFor (· ∈ xs) score x := by
  rw [mem_undominated, minimalFor_iff_forall_lt]
  exact and_congr_right fun _ =>
    ⟨fun h _ hlt hy => h _ hy ((cmp _ _).mpr hlt),
      fun h _ hy hlt => h ((cmp _ _).mp hlt) hy⟩

/-- For either strict order in Theorem 17.11, each input candidate is
retained by `undominated` or strictly improved by a retained candidate. -/
theorem exists_undominated_le (irr : ∀ x, ¬ lt x x)
    (tr : ∀ x y z, lt x y → lt y z → lt x z) (x : X) (hx : x ∈ xs) :
    ∃ y ∈ undominated lt xs, y = x ∨ lt y x := by
  letI : IsStrictOrder X lt := { irrefl := irr, trans := tr }
  letI := partialOrderOfSO lt
  obtain ⟨y, hyx, hy⟩ := xs.finite_toSet.exists_le_minimal hx
  exact ⟨y, (mem_undominated lt xs y).mpr ⟨hy.1, fun _ hz => hy.not_lt hz⟩, hyx⟩

/-- The nonempty case of the finite search in Theorem 17.11 always
returns a candidate under the strict order laws, without totality. -/
theorem exists_undominated (irr : ∀ x, ¬ lt x x)
    (tr : ∀ x y z, lt x y → lt y z → lt x z) (h : xs ≠ []) :
    ∃ x, x ∈ undominated lt xs := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil xs h
  obtain ⟨y, hy, _⟩ := exists_undominated_le lt xs irr tr x hx
  exact ⟨y, hy⟩

end SHIGURE.Occurrence
