import Formal.SHIGURE.Part4.DeformationsObstructions.SquareMarkedValue

/-! # The signed class of the local rotations on the four-cycle -/

noncomputable section
namespace SHIGURE.Rotation.Square
open Cech

variable (m : ℕ) [NeZero m]

/-- The semantic cohomology coordinate induced by the coefficient comparison
and the signed sum on the equation side. -/
def semanticSigned : H (Graph.presentation m U).semantic 1 ≃+ ZMod m :=
  (cohomologyIso (Graph.comparison (label m) cover) 1).addCommGroupIsoToAddEquiv.trans
    (signed m)

/-- The comparison sends the specified semantic class to the class of value minus one. -/
theorem semantic_value :
    semanticSigned m (Graph.localData (label m) cover).semanticLifts.specified = -1 :=
  (congrArg (signed m) (Graph.comparison_class (label m) cover)).trans (equation_value m)

/-- The rotations obtained from the source-normalized readings realize this obstruction. -/
theorem localState_value :
    semanticSigned m
      ((Graph.localData (label m) cover).semanticLifts.obstruction (localState m)) = -1 := by
  rw [← (Graph.localData (label m) cover).semanticLifts.compute (localState m)]
  exact semantic_value m

end SHIGURE.Rotation.Square
