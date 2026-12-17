import Formal.SHIGURE.Part4.DeformationsObstructions.TotalQuasi
import Formal.SHIGURE.Part4.DeformationsObstructions.TotalExactTest
import Formal.SHIGURE.Part4.DeformationsObstructions.TotalLow

/-! # The actual comparison on the alternating integer grid -/

noncomputable section
namespace SHIGURE.Totalization
open CategoryTheory
universe w

namespace Test

/-- Every degree of the comparison induces an isomorphism for this grid. -/
theorem comparison_quasi : QuasiIso (augment (AddMonoidHom.id _)).comparison :=
  (augment _).quasi good

/-- A degree-two global face has value one at the last position only. -/
theorem unit_face : (augment (AddMonoidHom.id _)).comparison.f 2 (1 : ℤ) =
    ((0 : ℤ),(0 : ℤ),(1 : ℤ)) := rfl

/-- The three total equations have a solution for a zero prescribed defect. -/
theorem solved : stripes.total.d 1 2 ((0 : ℤ),(0 : ℤ)) =
    - (augment (AddMonoidHom.id _)).comparison.f 2 (0 : ℤ) := by
  rw [Augmentation.equation]
  exact ⟨(neg_zero : -(0 : ℤ) = 0).symm,rfl,rfl⟩

/-- The same maps cannot solve a nonzero prescribed face. -/
theorem obstructed (b a : ℤ) : stripes.total.d 1 2 (b,a) ≠
    - (augment (AddMonoidHom.id _)).comparison.f 2 (1 : ℤ) := by
  intro h
  have e := ((augment _).equation b a (1 : ℤ)).mp h
  exact (by decide : (0 : ℤ) ≠ -1) e.1

end Test

end SHIGURE.Totalization
