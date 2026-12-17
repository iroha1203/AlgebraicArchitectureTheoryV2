import Formal.SHIGURE.Part4.Ariadne.LoopInputRepair
import Formal.SHIGURE.Part4.Ariadne.ClassifyDifference
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.SetTheory.Cardinal.Finite

/-! # Repairs before subdivision in Example 11.17

## Implementation notes

Fixing the sole vertex makes the vertical arrows in every reidentification
square identities. The actual operations therefore determine a canonical
representative of each component, even without a base repair.
-/

noncomputable section
namespace SHIGURE.Ariadne.DoubleLoop
open CategoryTheory

variable (S : Set design.Candidate)

/-- Example 11.17. The fixed vertex determines every component of a reidentification. -/
theorem hom_subsingleton (A B : Repairs S) : Subsingleton (A ⟶ B) := by
  constructor
  intro f g
  exact Reident.ext fun x => (f.fixed x trivial).trans (g.fixed x trivial).symm

/-- Example 11.17. The squares at the fixed vertex force equality of both loop operations. -/
theorem nonempty_hom_iff_eq (A B : Repairs S) : Nonempty (A ⟶ B) ↔ A = B := by
  constructor
  · rintro ⟨f⟩
    apply Repair.ext
    funext e
    have h := f.square e
    have pinned : ∀ x, f.app x = 1 := fun x => f.fixed x trivial
    simp only [pinned] at h
    change A.op e ≫ 𝟙 _ = 𝟙 _ ≫ B.op e at h
    rwa [Category.comp_id, Category.id_comp] at h
  · rintro rfl
    exact ⟨𝟙 A⟩

/-- Example 11.17. Each existing repair has trivial automorphism group. -/
def uniqueAut (A : Repairs S) : Unique (Aut A) where
  default := 1
  uniq f := Aut.ext ((hom_subsingleton S A A).allEq f.hom _)

/-- Example 11.17. Every component has exactly one repair before subdivision. -/
def componentsEquiv : Components diagram design S ≃ Repairs S where
  toFun := Quotient.lift id fun A B h =>
    (nonempty_hom_iff_eq S A B).mp (Groupoid.isIsomorphic_iff_nonempty_hom.mp h)
  invFun := Repair.component
  left_inv q := Quotient.inductionOn q fun _ => rfl
  right_inv _ := rfl

/-- Example 11.17. Permitting the required shift leaves the reflection parameter free. -/
theorem object_counts : Nat.card (Repairs ∅) = 0 ∧ Nat.card (Repairs Set.univ) = 3 := by
  letI : IsEmpty (Repairs ∅) := empty
  exact ⟨Nat.card_of_isEmpty, (Nat.card_congr (answers Set.univ trivial)).trans (Nat.card_zmod 3)⟩

/-- Example 11.17. The original vertex is fixed in both rows of the table. -/
theorem class_counts :
    Nat.card (Components diagram design ∅) = 0 ∧
    Nat.card (Components diagram design Set.univ) = 3 := by
  rw [Nat.card_congr (componentsEquiv ∅), Nat.card_congr (componentsEquiv Set.univ)]
  exact object_counts

end SHIGURE.Ariadne.DoubleLoop
