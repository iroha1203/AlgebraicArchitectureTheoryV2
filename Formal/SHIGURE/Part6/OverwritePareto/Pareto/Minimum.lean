import Formal.SHIGURE.Part6.OverwritePareto.Pareto.Costs

/-! # The minimum observation cost for a fixed scope

## Implementation notes

Equation (21.22) is the same static optimum as in Setting 21.19, with
rational costs embedded into the extended reals. A finite optimum is
represented by the original rational price of a chosen sufficient set.
This lets the subsequent Pareto comparison use exact arithmetic
throughout and discard infeasible scopes.
-/

namespace SHIGURE.Overwrite.Pareto

open Query Query.Decision Query.DecisionTree
open scoped NNRat NNReal ENNReal

universe u i w e z
variable {U : Type u} {J : Type i} {A : J → Type w} {S : Type e} {Z : S → Type z}

/-- The observation cost `m(S)` of (21.22), including infinity for no sufficient set. -/
noncomputable def minimum (q : ∀ j, U → A j) (valid : ∀ s, U → Z s → Prop)
    (c : J → ℚ≥0) (s : S) : ℝ≥0∞ :=
  staticCost q (valid s) (realWeight ∘ c)

/-- Theorem 21.34. The cost pairs left after minimizing within each
scope. Only finite minima have a rational second coordinate. -/
def reduced (q : ∀ j, U → A j) (valid : ∀ s, U → Z s → Prop)
    (w : S → ℚ≥0) (c : J → ℚ≥0) : Set Price :=
  {x | ∃ s, w s = x.1 ∧ minimum q valid c s = extend x.2}

variable {q : ∀ j, U → A j} {valid : ∀ s, U → Z s → Prop}
variable {c : J → ℚ≥0} {w : S → ℚ≥0} {s : S} {t : Finset J}

/-- Equation (21.22) expressed directly as the infimum of selected column sums. -/
theorem minimum_eq (q : ∀ j, U → A j) (valid : ∀ s, U → Z s → Prop)
    (c : J → ℚ≥0) (s : S) :
    minimum q valid c s =
      ⨅ t : {t : Finset J // Selects (observe q t) (valid s)}, extend (rationalCost c t.val) := by
  simp only [extend_cost]
  rfl

/-- Theorem 21.34. An infeasible scope has infinite observation price and conversely. -/
theorem minimum_eq_top_iff :
    minimum q valid c s = ∞ ↔ ¬ ∃ t : Finset J, Selects (observe q t) (valid s) :=
  minCost_eq_top_iff

/-- API for comparing the optimum with the exact price of any sufficient set. -/
theorem minimum_le (c : J → ℚ≥0) (hs : Selects (observe q (t : Set J)) (valid s)) :
    minimum q valid c s ≤ extend (rationalCost c t) := by
  rw [extend_cost]
  exact minCost_le _ hs

/-- API for certifying a computed minimizer using only rational comparisons. -/
theorem minimum_of_le (hs : Selects (observe q (t : Set J)) (valid s))
    (least : ∀ u : Finset J, Selects (observe q u) (valid s) →
      rationalCost c t ≤ rationalCost c u) :
    minimum q valid c s = extend (rationalCost c t) := by
  refine le_antisymm (minimum_le c hs) (le_minCost ?_)
  intro u hu
  rw [← extend_cost]
  exact extend_le.mpr (least u hu)

variable [Finite J]

/-- Equation (21.22). Finitely many available questions guarantee an
actual sufficient minimizer whenever the scope is feasible. -/
theorem exists_minimum (c : J → ℚ≥0) (h : ∃ t : Finset J, Selects (observe q t) (valid s)) :
    ∃ t : Finset J, Selects (observe q t) (valid s) ∧
      minimum q valid c s = extend (rationalCost c t) := by
  obtain ⟨t, ht, e⟩ := exists_minCost (realWeight ∘ c) h
  exact ⟨t, ht, e.symm.trans (extend_cost _ _).symm⟩

/-- Theorem 21.34. Each finite minimum in the reduced family is attained. -/
theorem reduced_subset : reduced q valid w c ⊆ attainable q valid w c := by
  rintro x ⟨s, hw, hm⟩
  have h : ∃ t : Finset J, Selects (observe q t) (valid s) := by
    by_contra hn
    exact ENNReal.coe_ne_top (hm.symm.trans (minimum_eq_top_iff.mpr hn))
  obtain ⟨t, ht, e⟩ := exists_minimum c h
  exact ⟨s, t, ht, Prod.ext hw (extend_injective (e.symm.trans hm))⟩

/-- Theorem 21.34. Every sufficient pair is bounded below by a reduced
pair at the same scope. -/
theorem exists_reduced_le {x : Price} (hx : x ∈ attainable q valid w c) :
    ∃ y, y ≤ x ∧ y ∈ reduced q valid w c := by
  obtain ⟨s, t, ht, rfl⟩ := hx
  obtain ⟨u, _, e⟩ := exists_minimum c (q := q) (valid := valid) (s := s) ⟨t, ht⟩
  exact ⟨(w s, rationalCost c u), ⟨le_rfl, extend_le.mp (e.ge.trans (minimum_le c ht))⟩,
    s, rfl, e⟩

end SHIGURE.Overwrite.Pareto
