import Formal.SHIGURE.Part4.DeformationsObstructions.SequencePoints
import Formal.SHIGURE.Part4.DeformationsObstructions.CechCoverVertex

/-! # The ordered intersection diagram in (13.5)

## Implementation notes

Name each region by a denominator detected by its points over two and
three. Working with actual open subsets keeps all inclusions and avoids
choosing a presentation for an intersection. The resulting denominators
divide one another in the direction of the restriction maps.
 -/

noncomputable section
namespace SHIGURE.Alternating


open Cech

/-- Give the two principal opens the order used to take the difference. -/
def U (i : Fin 2) := if i = 0 then domain 2 else domain 3

/-- The corresponding union is all of Spec ℤ. -/
theorem whole_eq : whole U = Set.univ := by
  rw [← covers]
  ext x
  change (x ∈ ⋃ i, U i) ↔ _
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨i,hi⟩
    by_cases h : i = 0
    · exact Or.inl (by simpa [U,h] using hi)
    · exact Or.inr (by simpa [U,h] using hi)
  · exact fun h => h.elim (fun a => ⟨0,a⟩) (fun a => ⟨1,a⟩)

/-- The only ordered pair. -/
def edge : Simplex (Fin 2) 1 := (OrderIso.refl (Fin 2)).toOrderEmbedding

/-- Restricting to that pair gives exactly D(6). -/
theorem intersection : (overlap U edge).val = domain 6 := by
  rw [← meet]
  ext x
  exact ⟨fun h => ⟨h 0,h 1⟩,fun h i => by
    rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl|rfl
    · exact h.1
    · exact h.2⟩

/-- The overlap is contained in every region. -/
theorem bottom (A : Region U) : domain 6 ⊆ A.val := by
  obtain ⟨A,S,_,rfl⟩ := A
  rw [← meet]
  intro x hx
  refine Set.mem_iInter₂.mpr fun i _ => ?_
  by_cases h : i = 0
  · simpa [U,h] using hx.1
  · simpa [U,h] using hx.2

/-- Every region is nonempty since the point above five is in the overlap. -/
theorem inhabited (A : Region U) : A.val.Nonempty :=
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  ⟨point 5,bottom A at_five⟩

end SHIGURE.Alternating
