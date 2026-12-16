import Formal.SHIGURE.Part4.Ariadne.RestrictApplication
import Formal.SHIGURE.Part4.Ariadne.RepairLoopExample

/-! # A nonidentity Chapter 8 comparison with both edges forbidden -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample
universe u
variable {G : Type u} [CommGroup G]

/-- The empty fixed part imposes no condition on faces. -/
theorem free_fixed (g : G) : freeLayout.P.Fixed (frame g) := fun _ h => False.elim h

/-- A nontrivial loop action is detected at the free vertex of the completed diagram,
even though all candidate operations are required to stay unchanged. -/
theorem completion_detected (g : G) (hg : g ≠ 1) :
    (completeRepair (frame 1) freeLayout ∅ (free_fixed (1 : G))).map (loopAction g) ≠ 𝟙 _ := by
  intro h
  apply hg
  exact congrArg (fun f => f.fst.iso.hom.app (Shape.vertex cells vertex)) h

end SHIGURE.Ariadne.ReferenceExample
