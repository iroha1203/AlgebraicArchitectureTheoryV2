import Formal.SHIGURE.Part6.RepairObservation.Strata.Optimum

/-! # Finite optimum or insufficient full menu

## Implementation notes

The cost is realized by a finite sufficient set unless the entire menu
fails. Upward closure of static sufficiency identifies that exceptional
case exactly, also when there are no names or the known input is empty.
-/

noncomputable section

namespace SHIGURE.RepairCharts

open Query Query.Decision

variable {J : Type*} [Fintype J]

/-- For a finite menu, an empty minimum is equivalent to failure on the
full set of observations. -/
private theorem top_iff {X Z : Type*} {A : J → Type*} (q : ∀ j, X → A j)
    (valid : X → Z → Prop) :
    staticCount q valid = ⊤ ↔ ¬ Selects (observe q Set.univ) valid := by
  rw [staticCount, minCount_eq_top_iff]
  constructor
  · intro h hs
    exact h ⟨Finset.univ, selects_mono hs fun j _ => Finset.mem_univ j⟩
  · rintro h ⟨s, hs⟩
    exact h (selects_mono hs (Set.subset_univ _))

/-- A finite optimum is an attained size bounded by the number of names,
including when an individual answer has many coordinates. -/
private theorem attained (P : Finset J → Prop) :
    minCount P = ⊤ ∨
      ∃ s, P s ∧ s.card ≤ Fintype.card J ∧ minCount P = (s.card : ℕ∞) := by
  by_cases h : ∃ s, P s
  · obtain ⟨s, hs, e⟩ := exists_minCount h
    exact .inr ⟨s, hs, s.card_le_univ, e.symm⟩
  · exact .inl (minCount_eq_top_iff.mpr h)

namespace Equations

variable {I N P H Ω : Type*} {D : J → Type*}
  {k : Type*} [Field k] [Fintype N] [Fintype H]
  (E : Equations k I N P H Ω) (row : ∀ j, D j → Ω)

/-- The decision optimum is infinite exactly when a soluble input exists
and even asking all questions cannot decide the problem. -/
theorem decision_infinite :
    (E.costs row).1 = ⊤ ↔ E.Feasible ∧
      ¬ Selects (observe (E.ask row) Set.univ) E.decision := by
  change adaptiveCount (E.ask row) E.decision = ⊤ ↔ _
  have he : staticCount (E.ask row) E.decision =
      adaptiveCount (E.ask row) E.decision :=
    E.problem.decision_staticCount (E.question row) E.shape
  rw [← he, top_iff]
  exact ⟨fun h => ⟨Classical.byContradiction fun hn => h (E.no_reference row _ hn).1, h⟩,
    fun h => h.2⟩

/-- The numerical optimum is infinite exactly when a soluble input exists
and the full menu cannot supply a common numerical output on each fiber. -/
theorem numerical_infinite :
    (E.costs row).2 = ⊤ ↔ E.Feasible ∧
      ¬ Selects (observe (E.ask row) Set.univ) E.numerical := by
  change adaptiveCount (E.ask row) E.numerical = ⊤ ↔ _
  have he : staticCount (E.ask row) E.numerical =
      adaptiveCount (E.ask row) E.numerical :=
    E.problem.numerical_staticCount (E.question row) E.shape
  rw [← he, top_iff]
  exact ⟨fun h => ⟨Classical.byContradiction fun hn => h (E.no_reference row _ hn).2.1, h⟩,
    fun h => h.2⟩

/-- The range of both optimum values in Theorem 21.12 with witnesses for
all finite values. -/
theorem cost_range :
    ((E.costs row).1 = ⊤ ∨ ∃ s : Finset J, (E.profile row).decides s ∧
      s.card ≤ Fintype.card J ∧ (E.costs row).1 = (s.card : ℕ∞)) ∧
    ((E.costs row).2 = ⊤ ∨ ∃ s : Finset J, (E.profile row).corrects s ∧
      s.card ≤ Fintype.card J ∧ (E.costs row).2 = (s.card : ℕ∞)) := by
  rw [E.costs_minimum]
  exact ⟨attained _, attained _⟩

end Equations

end SHIGURE.RepairCharts
