import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorProduct
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorColumnTest

/-! # A nonzero family of cohomology classes in (13.2) -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex CountableTower CountableTower.Tower
namespace Test

/-- The unit cocycle at every stage. -/
def ones (i : ℤ) : Closed (productComplex levels stay) i := by
  refine ⟨(fun _ => (1 : ℤ)),?_⟩
  change (productComplex levels stay).d i (i+1) _ = 0
  rw [productComplex_d]
  exact differential _ _

/-- The zero cocycle contributes no class at any stage. -/
theorem zero_coordinate (i : ℤ) (n : ℕ) :
    read levels stay i (project _ _ (0 : Closed (productComplex levels stay) i)) n = 0 := by
  rw [map_zero,map_zero]
  rfl

/-- The coordinate of the unit is nonzero even before proving the product isomorphism. -/
theorem nonzero (i : ℤ) (n : ℕ) :
    read levels stay i (project _ _ (ones i)) n ≠ 0 := by
  rw [read_project,Ne,project_zero _ _ (i-1) (sub_add_cancel i 1)]
  rintro ⟨x,h⟩
  have zero (a b : ℤ) (e : a+1 = b) : (levels n).d a b = 0 := by
    subst b
    exact CochainComplex.of_d _ _ (fun _ => Limits.zero_comp) _
  rw [zero _ _ (sub_add_cancel i 1)] at h
  exact Int.zero_ne_one h

end Test

end SHIGURE.Milnor
