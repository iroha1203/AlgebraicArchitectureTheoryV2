import Formal.SHIGURE.Part4.DeformationsObstructions.ThickGrading
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickTensorTest

/-! # The endpoint sign at degree minus one (Section 12.4) -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver

namespace Test

/-- Read the shifted differential at the negation edge, on the unit change. -/
def shiftedValue : ℤ :=
  let C := signs.cellular (compareWith backward) loopLayout Set.univ linear_agrees
  let z : ULift.{0} (signs.allowed (compareWith backward) loopLayout Set.univ) :=
    (term C 1).hom ((lowerDegrees C).d (-1) 0 ((term C 0).inv (ULift.up integral)))
  z.down.val negativeLoop

/-- The prescribed grading uses the positive endpoint difference. -/
theorem positive_sign : shiftedValue = 2 := by
  let C := signs.cellular (compareWith backward) loopLayout Set.univ linear_agrees
  have h := read_d C 0 1 (ULift.up integral)
  change (term C 1).hom ((lowerDegrees C).d (-1) 0 ((term C 0).inv (ULift.up integral))) =
    C.d 0 1 (ULift.up integral) at h
  have eqn := congrArg (fun z : ULift.{0}
    (signs.allowed (compareWith backward) loopLayout Set.univ) => z.down.val negativeLoop) h
  exact eqn.trans unitVertex_d0

/-- Inserting the sign for an odd cochain shift would change this example. -/
theorem not_negative : shiftedValue ≠ -2 := by rw [positive_sign]; decide

end Test

end SHIGURE.AffineReduction
