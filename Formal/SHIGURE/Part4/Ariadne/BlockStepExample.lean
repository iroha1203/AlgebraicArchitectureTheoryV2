import Formal.SHIGURE.Part4.Ariadne.BlockStepData
import Formal.SHIGURE.Part4.Ariadne.AssemblyEdgeTest

/-! # Reading a subfamily of a repeated finite cover -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample Assembly BlockStep
universe u
variable (k : Type u) [Field k]

/-- On the double cover either copy detects a change of public value. -/
theorem selecting_detects (j : Bool) (a b : k) :
    let F := BlockStep.select (fun _ : Bool => repeatedChart k) Set.univ (fun _ : Unit => j)
    F.obj (repeatGlue k a) = F.obj (repeatGlue k b) ↔ a = b := by
  intro F
  constructor
  · intro h
    have eq := congrArg (fun t : Glue (fun _ : Unit => repeatedChart k) Set.univ =>
      (repeatedChart k).value (t.point ()) ⟨loopName true, trivial⟩) h
    have e := (repeat_value k a (loopName true)).symm.trans
      (eq.trans (repeat_value k b (loopName true)))
    exact congrArg (scalarLabel k vertex) e
  · rintro rfl
    rfl

end SHIGURE.Ariadne.ReferenceExample
