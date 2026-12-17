import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceRegion

/-! # Principal denominators for each region in the diagram -/

noncomputable section
namespace SHIGURE.Alternating


open Cech
open scoped Classical

/-- The region containing the prime above three must be the first open. -/
theorem contains_three (A : Region U) (h : point 3 ∈ A.val) : A.val = domain 2 := by
  obtain ⟨A,S,⟨i,hi⟩,rfl⟩ := A
  change point 3 ∈ ⋂ j ∈ S, U j at h
  have e (j : Fin 2) (hj : j ∈ S) : U j = domain 2 := by
    by_cases a : j = 0
    · exact if_pos a
    exact (at_three.2 (by simpa [U,a] using Set.mem_iInter₂.mp h j hj)).elim
  ext x
  change x ∈ (⋂ j ∈ S, U j) ↔ _
  rw [Set.mem_iInter₂]
  exact ⟨fun hx => e i hi ▸ hx i hi,fun hx j hj => (e j hj).symm ▸ hx⟩

/-- The region containing the prime above two must be the second open. -/
theorem contains_two (A : Region U) (h : point 2 ∈ A.val) : A.val = domain 3 := by
  obtain ⟨A,S,⟨i,hi⟩,rfl⟩ := A
  change point 2 ∈ ⋂ j ∈ S, U j at h
  have e (j : Fin 2) (hj : j ∈ S) : U j = domain 3 := by
    by_cases a : j = 0
    · exact (at_two.1 (by simpa [U,a] using Set.mem_iInter₂.mp h j hj)).elim
    exact if_neg a
  ext x
  change x ∈ (⋂ j ∈ S, U j) ↔ _
  rw [Set.mem_iInter₂]
  exact ⟨fun hx => e i hi ▸ hx i hi,fun hx j hj => (e j hj).symm ▸ hx⟩

/-- The denominator of a region can be read off its underlying set. -/
def code (A : Region U) : ℤ :=
  if point 3 ∈ A.val then 2 else if point 2 ∈ A.val then 3 else 6

/-- All the localizations embed into the rational numbers. -/
instance codeNeZero (A : Region U) : NeZero (code A) := by
  constructor
  simp only [code]
  split_ifs <;> decide

/-- Inclusion reverses divisibility of denominators. -/
theorem code_dvd {A B : Region U} (h : A ≤ B) : code B ∣ code A := by
  by_cases a : point 3 ∈ A.val
  · simp [code,a,h a]
  by_cases b : point 2 ∈ A.val
  · have e : point 3 ∉ B.val := by rw [contains_two B (h b)]; exact at_three.2
    simp [code,a,b,h b,e]
  rw [code,code,if_neg a,if_neg b]
  split_ifs <;> decide

end SHIGURE.Alternating
