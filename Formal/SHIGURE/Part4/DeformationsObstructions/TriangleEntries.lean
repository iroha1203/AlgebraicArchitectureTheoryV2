import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleClosed
import Mathlib.Tactic.FinCases

/-! # The three independent entries of an alternating array (Example 12.14) -/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open TopologicalSpace Opposite SiteCech
namespace Cohomology

/-- Fill the three edges 01, 02, 12 in this order, extending by alternating signs. -/
def fill (x y z : ZMod 2) : Array1 :=
  ![![0,x,y],![-x,0,z],![-y,-z,0]]

/-- Every assignment of the three entries gives an actual ordered cocycle. -/
theorem fill_closed (x y z : ZMod 2) : delta nerve M 1 (table (fill x y z)) = 0 := by
  rw [closed_iff]
  constructor
  · intro i
    fin_cases i <;> rfl
  · intro j i
    fin_cases i <;> fin_cases j
    · exact (neg_zero : -(0 : ZMod 2) = 0).symm
    · exact (neg_neg x).symm
    · exact (neg_neg y).symm
    · rfl
    · exact (neg_zero : -(0 : ZMod 2) = 0).symm
    · exact (neg_neg z).symm
    · rfl
    · rfl
    · exact (neg_zero : -(0 : ZMod 2) = 0).symm

/-- The three entries determine the entire ordered cocycle. -/
theorem recover (a : Array1) (h : delta nerve M 1 (table a) = 0) :
    fill (a 0 1) (a 0 2) (a 1 2) = a := by
  obtain ⟨d,r⟩ := alternating a h
  funext i j
  fin_cases i <;> fin_cases j
  · exact (d 0).symm
  · rfl
  · rfl
  · exact (r 0 1).symm
  · exact (d 1).symm
  · rfl
  · exact (r 0 2).symm
  · exact (r 1 2).symm
  · exact (d 2).symm

end Cohomology

end SHIGURE.Triangle
