import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceDiagram

/-! # Principal opens and their coordinate rings in Example 12.8 -/

namespace SHIGURE.Alternating

/-- The denominator read from the two closed points recovers the entire region. -/
theorem domain_code (A : Cech.Region U) : A.val = domain (code A) := by
  by_cases h₃ : point 3 ∈ A.val
  · rw [code, if_pos h₃]
    exact contains_three A h₃
  by_cases h₂ : point 2 ∈ A.val
  · rw [code, if_neg h₃, if_pos h₂]
    exact contains_two A h₂
  rw [code, if_neg h₃, if_neg h₂]
  refine Set.Subset.antisymm ?_ (bottom A)
  rw [← meet]
  intro x hx
  obtain ⟨S, _, hS⟩ := A.property
  rw [hS] at hx h₂ h₃
  constructor
  · by_contra hn
    apply h₂
    refine Set.mem_iInter₂.mpr fun i hi => ?_
    by_cases e : i = 0
    · exact (hn (by simpa [U, e] using Set.mem_iInter₂.mp hx i hi)).elim
    · simpa [U, e] using at_two.2
  · by_contra hn
    apply h₃
    refine Set.mem_iInter₂.mpr fun i hi => ?_
    by_cases e : i = 0
    · simpa [U, e] using at_three.1
    · exact (hn (by simpa [U, e] using Set.mem_iInter₂.mp hx i hi)).elim

/-- The coordinates on each region localize the integers at its defining denominator. -/
theorem coord_localization (A : Cech.Region U) : IsLocalization.Away (code A) (Coord A) :=
  localization (code A)

end SHIGURE.Alternating
