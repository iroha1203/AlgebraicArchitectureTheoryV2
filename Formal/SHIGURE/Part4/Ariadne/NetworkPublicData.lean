import Formal.SHIGURE.Part4.Ariadne.NetworkRowsEquivalence
import Formal.SHIGURE.Part4.Ariadne.NetworkRowsArrows
import Formal.SHIGURE.Part4.Ariadne.AffineGenerationMembers

/-! # The two closed regions of Example 11.14 -/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower Quiver

/-- Each face retains both sides, including its fixed edge. -/
def present (i : Bool) : Name → Bool
  | .e | .b => true
  | .a | .c | .ry => i
  | .rx => !i

/-- The first and second members of the cover, indexed by their faces. -/
def region (i : Bool) : Closed cells where
  vertices := Set.univ
  edges := {d | present i (name d)}
  faces := {i}
  triples := ∅
  edge _ _ := ⟨trivial,trivial⟩
  face := by
    intro f hf
    change f = i at hf
    subst f
    cases i
    · exact ⟨trivial,trivial,⟨⟨trivial,rfl⟩,rfl⟩,trivial,rfl⟩
    · exact ⟨trivial,trivial,⟨⟨⟨⟨⟨trivial,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,trivial,rfl⟩
  triple _ h := h.elim

/-- The two regions cover the original six names. -/
theorem regions_cover : Closed.Covers region where
  vertices _ := ⟨false,trivial⟩
  edges d := by
    change ∃ i, present i (name d) = true
    cases name d <;> first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩
  faces i := ⟨i,rfl⟩
  triples i := i.elim

/-- Only the always allowed e and the candidate b are shared. -/
theorem common (d : Edge (SingleObj Name)) :
    d ∈ (region false).edges ∩ (region true).edges ↔ name d = .e ∨ name d = .b := by
  change present false (name d) = true ∧ present true (name d) = true ↔ _
  cases name d <;> simp [present]

/-- At each member the outside is precisely the other member. -/
theorem outside_region (i : Bool) (d : Edge (SingleObj Name)) :
    d ∈ Partition.external region {i} ↔ d ∈ (region (!i)).edges := by
  rw [Partition.mem_external_singleton_iff]
  constructor
  · rintro ⟨j,h,g⟩
    cases i <;> cases j <;> first | exact g | exact (h rfl).elim
  · exact fun h => ⟨!i, by cases i <;> decide, h⟩

end SHIGURE.Ariadne.Network
