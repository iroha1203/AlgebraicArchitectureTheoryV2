import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleClass
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleImage

/-! # A nonzero class which is never a specified obstruction (Example 12.14) -/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open TopologicalSpace Opposite SiteCech
namespace Cohomology

/-- The class singled out by the three entries (1,0,0). -/
def witness : H nerve M 1 := classOf nerve M 1 (generator 1)

/-- The chosen isomorphism sends this class to one. -/
theorem witness_value : iso witness = 1 :=
  (read_class (generator 1)).trans (generator_value 1)

/-- In particular the class is nonzero. -/
theorem nonzero : witness ≠ 0 := by
  intro h
  exact zero_ne_one ((map_zero iso).symm.trans ((congrArg iso h).symm.trans witness_value))

/-- The same class lies outside the image of the actual connecting map of Theorem 12.13. -/
theorem outside : witness ∉ ((law eta).connecting J (sheaf Ring) nerve).range := by
  rw [eta_image.2]
  rintro ⟨x,h⟩
  exact nonzero h.symm

end Cohomology

end SHIGURE.Triangle
