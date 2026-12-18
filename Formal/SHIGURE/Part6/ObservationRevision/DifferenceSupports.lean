import Formal.SHIGURE.Part6.ObservationRevision.DifferenceRecords

/-! # The two minimal supports of Example 19.13

## Implementation notes

All selections have a common zero completion. Proposition 19.2 therefore
lets us test necessity using only the two insufficient singletons. This
avoids enumerating the subsets of the three records and keeps the integer
completions unrestricted. Inclusion minimality then follows from the
incomparability of the two sufficient selections.
-/

namespace SHIGURE.Observation.DifferenceRecords

/-- Counterexample for Example 19.13. With just η fixed at zero, the
readings ξ = ω = 1 satisfy the trusted subtraction rule. -/
theorem eta_insufficient : ¬ data.Supports question true {1} := by
  intro h
  let x : Fin 3 → ℤ := fun i => if i = 1 then 0 else 1
  have hw : world x ∈ (data.select {1}).Comp := (mem_iff _ _).mpr
    ⟨rfl, by rintro i (rfl : i = 1); rfl⟩
  exact (by decide : (1 : ℤ) ≠ 0)
    ((question_iff _).mp (((data.supports_iff _ _ _).mp h).2 _ hw))

/-- Example 19.13, support criterion for any selection of the three
records. The zero completion supplies consistency for every selection. -/
theorem supports_iff (S : Set (Fin 3)) :
    data.Supports question true S ↔ 2 ∈ S ∨ (0 ∈ S ∧ 1 ∈ S) := by
  have mono {A B : Set (Fin 3)} (h : A ⊆ B) :
      data.Supports question true A → data.Supports question true B :=
    value_of_subset _ _ question _ (Candidates.target_ne true) (data.adds h).subset
      (consistent.mono (data.adds (Set.subset_univ B)).subset)
  constructor
  · intro h
    by_cases h₂ : 2 ∈ S
    · exact .inl h₂
    have either : ∀ i ∈ S, i = 0 ∨ i = 1 := by
      intro i hi
      have cases₃ : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
      exact (cases₃ i).imp_right fun e => e.resolve_right fun he => h₂ (he ▸ hi)
    right
    constructor
    · by_contra h₀
      apply eta_insufficient (mono _ h)
      exact fun i hi => (either i hi).resolve_left fun he => h₀ (he ▸ hi)
    · by_contra h₁
      apply xi_insufficient (mono _ h)
      exact fun i hi => (either i hi).resolve_right fun he => h₁ (he ▸ hi)
  · rintro (h₂ | ⟨h₀, h₁⟩)
    · exact mono (Set.singleton_subset_iff.mpr h₂) omega_support
    · apply (data.supports_iff _ _ _).mpr
      refine ⟨consistent.mono (data.adds (Set.subset_univ _)).subset, fun w hw => ?_⟩
      have hz := ((mem_iff _ _).mp hw).2
      exact (question_iff w).mpr ((hz 0 h₀).trans (hz 1 h₁).symm)

/-- Example 19.13. For the fixed subtraction rule and the equality of ξ
and η, these are all the inclusion-minimal supports of Theorem 19.11. -/
theorem minimal_iff (S : Set (Fin 3)) :
    Minimal (data.Supports question true) S ↔ S = {2} ∨ S = {0, 1} := by
  have pair : data.Supports question true {0, 1} :=
    (supports_iff _).mpr (.inr (Set.pair_subset_iff.mp Set.Subset.rfl))
  constructor
  · intro h
    rcases (supports_iff S).mp h.1 with h₂ | h₀₁
    · exact .inl (h.eq_of_superset omega_support (Set.singleton_subset_iff.mpr h₂))
    · exact .inr (h.eq_of_superset pair (Set.pair_subset_iff.mpr h₀₁))
  · rintro (rfl | rfl)
    · refine ⟨omega_support, fun T ht hsub => ?_⟩
      rcases (supports_iff T).mp ht with h₂ | h₀₁
      · exact Set.singleton_subset_iff.mpr h₂
      · exact False.elim ((by decide : (0 : Fin 3) ≠ 2) (hsub h₀₁.1))
    · refine ⟨pair, fun T ht hsub => ?_⟩
      rcases (supports_iff T).mp ht with h₂ | h₀₁
      · exact False.elim ((by decide : (2 : Fin 3) ∉ ({0, 1} : Set (Fin 3))) (hsub h₂))
      · exact Set.pair_subset_iff.mpr h₀₁

end SHIGURE.Observation.DifferenceRecords
