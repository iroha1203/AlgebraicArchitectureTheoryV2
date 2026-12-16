import Formal.SHIGURE.Part4.Ariadne.CarriedData
import Formal.SHIGURE.Part4.Ariadne.ThirdComparison

/-! # The recorded change family actually produces the three-element example -/

noncomputable section
namespace SHIGURE.Ariadne.ThreeExample
open CategoryTheory ActionRule
attribute [local instance] ActionRule.output

/-- Supply the original identity repair and the specified change at the target. -/
def changeAtTarget : Carried.Recorded frame layout ∅ :=
  includeRecord _ _ _ _ (affineRecord shift repair.solve)

/-- The label of this very object is the shift used in the forbidden-edge example. -/
theorem change_label : Carried.shift changeAtTarget = shift := rfl

/-- Extracting the physical repair gives back the original one. -/
theorem change_repair :
    (recordedRecovery frame layout ∅).functor.obj changeAtTarget = repair := by
  exact (congrArg Solution.realize (solve_affineRecord shift repair.solve)).trans
    repair.realize_solve

/-- No presentation data are lost when passing to the general triple. -/
theorem change_record : Carried.triple changeAtTarget = record :=
  congrArg (fun a : Repair frame layout ∅ => a.moveRecord shift) change_repair

/-- The new physical operation has the required transported value. -/
theorem change_displayed :
    (Carried.triple changeAtTarget).shownDiagram.data.op edge = tau := by
  rw [change_record, displayed]

/-- The forbidden operation has not retained its value in the original coordinates. -/
theorem change_violates_old :
    (Carried.triple changeAtTarget).shownDiagram.data.op edge ≠ selection.base edge := by
  rw [change_record]
  exact violates_old

end SHIGURE.Ariadne.ThreeExample
