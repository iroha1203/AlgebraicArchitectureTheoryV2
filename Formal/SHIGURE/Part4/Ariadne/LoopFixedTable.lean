import Formal.SHIGURE.Part4.Ariadne.LoopFixedArrows
import Formal.SHIGURE.Part4.Ariadne.LoopDivideClasses

/-! # The three columns of Example 11.17 -/

noncomputable section
namespace SHIGURE.Ariadne.DoubleLoop
open AffineTower Quiver

open CategoryTheory

/-- Count objects and isomorphism classes of one entry. -/
def counts (C : Type*) [Category C] : Nat × Nat :=
  (Nat.card C, Nat.card (Quotient (isIsomorphicSetoid C)))

/-- The three inputs in the order of the table. -/
def row (S : Set design.Candidate) :=
  (counts (Repairs S),counts (Expanded S),counts (Pinned S))

/-- Pinning preserves the objects, but removes all nonidentity comparisons. -/
theorem pinned_counts (S : Set design.Candidate) :
    counts (Pinned S) = (Nat.card (Expanded S),Nat.card (Expanded S)) :=
  Prod.ext (Nat.card_congr (sameObjects S))
    (Nat.card_congr ((pinnedClasses S).trans (sameObjects S)))

/-- No input solves the empty scope. At full permission the last column
retains all nine classes because the middle vertex is fixed. -/
theorem loop_table :
    row ∅ = ((0,0),(0,0),(0,0)) ∧ row Set.univ = ((3,3),(9,3),(9,9)) := by
  unfold row
  rw [pinned_counts,pinned_counts,expanded_counts.1,expanded_counts.2]
  exact ⟨Prod.ext (Prod.ext object_counts.1 class_counts.1)
      (Prod.ext (Prod.ext expanded_counts.1 expanded_class_counts.1) rfl),
    Prod.ext (Prod.ext object_counts.2 class_counts.2)
      (Prod.ext (Prod.ext expanded_counts.2 expanded_class_counts.2) rfl)⟩

end SHIGURE.Ariadne.DoubleLoop
