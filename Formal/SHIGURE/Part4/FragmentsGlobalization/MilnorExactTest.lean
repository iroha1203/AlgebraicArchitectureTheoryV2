import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorExact
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorProductTest

/-! # A visible total class in the right term of (13.2) -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex CountableTower CountableTower.Tower
namespace Test

/-- The compatible constant first column with zero second component. -/
def visible (i : ℤ) : Closed (totalComplex levels stay) i :=
  ⟨_,(contrast i).1⟩

/-- Projecting the class at any stage gives the nonzero unit class.
Thus this class cannot come from the derived-limit term on the left. -/
theorem detected (i : ℤ) :
    ¬ ∃ y, left levels stay i y = project _ i (visible i) := by
  intro e
  have h := (right_zero levels stay i _).mp ((exact_total levels stay i _).mpr e)
  have k : homologyMap (totalFst levels stay) i (project _ i (visible i)) = 0 := h
  rw [project_map] at k
  have a : project _ _ (ones i) = 0 := k
  apply nonzero i 0
  rw [a,map_zero]
  rfl

end Test

end SHIGURE.Milnor
