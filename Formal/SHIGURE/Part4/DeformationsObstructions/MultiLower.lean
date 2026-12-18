import Formal.SHIGURE.Part4.DeformationsObstructions.MultiPairLine
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiTripleLine
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiProjection

/-! # All surviving coordinates of the two quotients of Theorem 12.16 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open TrivSqZeroExt
open scoped DualNumber
variable (k : Type u) [CommRing k]
variable {k}

/-- The first quotient forgets just the pair correction. -/
theorem lower_pair (a b c d i j l m : k) :
    (pairTop k).project (pack₂ a b c d) = (pairTop k).project (pack₂ i j l m) ↔
      a = i ∧ b = j ∧ c = l := by
  rw [TopLine.project_eq]
  change (∃ t, pack₂ 0 0 0 t + pack₂ i j l m = pack₂ a b c d) ↔ _
  simp only [pack₂_add,pack₂_eq,zero_add]
  constructor
  · rintro ⟨_,rfl,rfl,rfl,_⟩
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨d-m,rfl,rfl,rfl,sub_add_cancel _ _⟩

/-- Q₂ remembers the three pair corrections separately and drops the
last correction. The order of the coordinates is 0, 1, 2, 3, 12, 13, 23. -/
theorem lower_triple (a b c d e f g h i j l m n p q r : k) :
    (tripleTop k).project (pack₃ a b c d e f g h) =
      (tripleTop k).project (pack₃ i j l m n p q r) ↔
      a = i ∧ b = j ∧ c = l ∧ d = m ∧ e = n ∧ f = p ∧ g = q := by
  rw [TopLine.project_eq]
  change (∃ t, pack₃ 0 0 0 0 0 0 0 t + pack₃ i j l m n p q r = pack₃ a b c d e f g h) ↔ _
  simp only [pack₃_add,pack₃_eq,zero_add]
  constructor
  · rintro ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,_⟩
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨h-r,rfl,rfl,rfl,rfl,rfl,rfl,rfl,sub_add_cancel _ _⟩

end SHIGURE.Mixed
