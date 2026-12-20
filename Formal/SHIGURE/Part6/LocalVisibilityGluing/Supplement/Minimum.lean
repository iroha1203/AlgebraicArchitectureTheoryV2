import Formal.SHIGURE.Part6.LocalVisibilityGluing.Supplement.Cost
import Mathlib.Order.Minimal

/-! # Minimum price and inclusion minimality

Theorem 20.25, comparison with all sufficient subsets.

## Implementation notes

A price guarantee alone would allow adding redundant zero-cost
readings. We prove inclusion minimality using the cardinality tie
breaker. The empty-selection theorem also covers a nonempty menu in
which every reading is free.
-/

namespace SHIGURE.LocalVisibility.Supplement

open scoped NNRat
universe j
variable {J : Type j} (P : Finset J → Prop) (c : J → ℚ≥0)

/-- Passing sets with minimum price and, among ties, least cardinality. -/
def Optimal (s : Finset J) : Prop :=
  P s ∧ ∀ t, P t → score c s ≤ score c t

namespace Optimal

variable {P c} {s : Finset J} (h : Optimal P c s)
include h

/-- Every returned optimum is itself a sufficient selection. -/
theorem sufficient : P s := h.1

/-- Theorem 20.25. No other sufficient selection has smaller price. -/
theorem minimum_cost (t : Finset J) (ht : P t) : cost c s ≤ cost c t :=
  ((score_le_iff c s t).mp (h.2 t ht)).1

/-- Among all selections of the same price the returned set has least size. -/
theorem minimum_card (t : Finset J) (ht : P t) (he : cost c s = cost c t) :
    s.card ≤ t.card :=
  ((score_le_iff c s t).mp (h.2 t ht)).2 he

/-- A price optimum with the stated tie-breaking rule is inclusion-minimal. -/
theorem minimal : Minimal P s := by
  apply minimal_iff_forall_lt.mpr
  exact ⟨h.1, fun t ht hp => (score_strictMono c ht).not_ge (h.2 t hp)⟩

/-- If the initial data suffice, every optimal output is empty at cost zero. -/
theorem empty (h₀ : P ∅) : s = ∅ ∧ cost c s = 0 := by
  have hs : s = ∅ := Finset.Subset.antisymm (h.minimal.2 h₀ (Finset.empty_subset _))
    (Finset.empty_subset _)
  exact ⟨hs, hs.symm ▸ cost_empty c⟩

end Optimal
end SHIGURE.LocalVisibility.Supplement
