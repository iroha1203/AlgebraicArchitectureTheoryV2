import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleEntries
import Mathlib.Tactic.Abel

/-! # The signed sum in (12.8) (Example 12.14) -/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open TopologicalSpace Opposite SiteCech
namespace Cohomology

/-- The linear expression in the edge order 01, 02, 12. -/
def total : Array1 →+ ZMod 2 where
  toFun a := a 0 1 - a 0 2 + a 1 2
  map_zero' := by change (0 : ZMod 2) - 0 + 0 = 0; abel
  map_add' a b := by
    change (a 0 1 + b 0 1) - (a 0 2 + b 0 2) + (a 1 2 + b 1 2) = _
    abel

/-- The sum kills every degree-zero differential. -/
theorem kills (x : C 0) : total (table.symm (delta nerve M 0 x)) = 0 := by
  obtain ⟨a,rfl⟩ := (write_bijective 0 single).surjective x
  rw [differences,table.symm_apply_apply]
  change a ![1] - a ![0] - (a ![2] - a ![0]) + (a ![2] - a ![1]) = 0
  abel

/-- The normalized primitive on the three vertices. -/
def primitive (a : Array1) : C 0 := write 0 (fun s => a 0 (s 0))

/-- If the sum vanishes, the last edge is the difference of the first two. -/
theorem last (a : Array1) (h : total a = 0) : a 0 2 - a 0 1 = a 1 2 := by
  change a 0 1 - a 0 2 + a 1 2 = 0 at h
  rw [← neg_sub,eq_neg_of_add_eq_zero_left h,neg_neg]

end Cohomology

end SHIGURE.Triangle
