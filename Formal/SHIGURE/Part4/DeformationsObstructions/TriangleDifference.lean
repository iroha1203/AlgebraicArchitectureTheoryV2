import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleAction

/-! # The difference of any two distinct lifts (Example 12.14) -/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open TopologicalSpace Opposite Conormal SiteCech.Kernel
variable (s : (((law eta).generated J).quotient J).obj (op W))

/-- Subtracting distinct solutions in the first thickening gives precisely η. -/
theorem difference (x y : solutions s) (h : y ≠ x) :
    y.val - x.val = infinitesimal := by
  have m := ((exactly_two s x).2 y).resolve_left h
  rw [m,translation,add_sub_cancel_left]

/-- There are genuinely different lifts of every section in this example. -/
theorem distinct_lifts : ∃ x y : solutions s, x ≠ y ∧ y.val - x.val = infinitesimal := by
  obtain ⟨x⟩ := lifts eta s
  have h := (exactly_two s x).1
  exact ⟨x,_,Ne.symm h,difference s _ _ h⟩

/-- The image of the residual in the thickening is nonzero. -/
theorem infinitesimal_ne : infinitesimal ≠ 0 := by
  intro h
  obtain ⟨x,y,n,a⟩ := distinct_lifts 0
  exact n (Subtype.ext (sub_eq_zero.mp (a.trans h)).symm)

end SHIGURE.Triangle
