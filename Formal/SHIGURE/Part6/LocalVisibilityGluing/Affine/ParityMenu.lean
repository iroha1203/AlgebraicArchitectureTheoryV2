import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Computation
import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Integer

/-! # Optimization with two disjoint congruence classes

Proposition 20.26, an integer example.

## Implementation notes

On the two patches of `parity`, the only additional shared reading
either gives the coordinate or keeps it hidden. In both cases the
initial readings are constant, and the local equations impose no
constraints. The two outputs thus test precisely the matching step.
-/

namespace SHIGURE.LocalVisibility.Affine.Examples

open Matrix Smith
open scoped NNRat

/-- A candidate for the same integer system with or without a shared row. -/
abbrev parityMenu (read : Bool) : Menu parity (Fin 1) where
  b₀ _ := 1
  q₀ _ := 1
  initialLocal _ := 0
  initialShared _ := 0
  b _ _ := 1
  q _ _ := 1
  extraLocal _ _ := 0
  extraShared _ _ := if read then 1 else 0

/-- The integer matrix test passes exactly when we read the shared
coordinate. Either omission leads to a false public match. -/
theorem parity_good_iff (read : Bool) (s : Finset (Fin 1)) :
    (parityMenu read).Good s ↔ read = true ∧ 0 ∈ s := by
  constructor
  · intro h
    by_contra hbad
    apply parity_never_matches parityOrigin
    apply (parity.shared.faithful_iff _ _).mp h.2
    intro d
    apply ((parityMenu read).shared_eq_iff s d _ _).mpr
    refine ⟨Matrix.zero_mulVec _ |>.trans (Matrix.zero_mulVec _).symm, ?_⟩
    intro j hj
    have off : read ≠ true := fun hr => hbad ⟨hr, Subsingleton.elim j (0 : Fin 1) ▸ hj⟩
    simp only [Data.u, parityMenu, if_neg off, Matrix.zero_mulVec]
  · rintro ⟨rfl, hs⟩
    constructor
    · intro i
      apply (visible_iff _ _).mpr
      intro x y _
      have hx : parity.e i x = 0 := parity_law i x
      have hy : parity.e i y = 0 := parity_law i y
      exact hx.trans hy.symm
    · apply (parity.shared.faithful_iff _ _).mpr
      intro x hx d
      have he := (((parityMenu true).shared_eq_iff s d _ _).mp (hx d)).2 0 hs
      simpa only [Data.u, parityMenu, if_true, Matrix.one_mulVec] using he

/-- The integer solver actually returns the one candidate in both answers
even though the two lattices have no common point. -/
theorem parity_selected (c : Fin 1 → ℚ≥0) :
    ∃ a, (parityMenu true).integerCompletion c = .inl a ∧
      a.reduced = {0} ∧ a.least = {0} := by
  have eq : ∀ t, (parityMenu true).Good t → t = {0} := by
    intro t ht
    have h₀ := ((parity_good_iff true t).mp ht).2
    ext j
    rw [Subsingleton.elim j 0]
    exact iff_of_true h₀ (Finset.mem_singleton_self _)
  cases h : (parityMenu true).integerCompletion c with
  | inl a => exact ⟨a, rfl, eq _ a.minimal.1, eq _ a.optimal.sufficient⟩
  | inr b =>
    have no := ((parityMenu true).integerCompletion_failure_iff c).mp ⟨b, h⟩
    exact (no ⟨{0}, (parity_good_iff _ _).mpr ⟨rfl, Finset.mem_singleton_self _⟩⟩).elim

/-- A useless additional shared row always gives the failure branch. -/
theorem parity_rejected (c : Fin 1 → ℚ≥0) :
    ∃ b, (parityMenu false).integerCompletion c = .inr b := by
  rw [Menu.integerCompletion_failure_iff]
  exact fun ⟨s, hs⟩ => Bool.false_ne_true ((parity_good_iff _ s).mp hs).1

end SHIGURE.LocalVisibility.Affine.Examples
