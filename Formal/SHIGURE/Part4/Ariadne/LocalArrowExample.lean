import Formal.SHIGURE.Part4.Ariadne.LocalArrowData
import Formal.SHIGURE.Part4.Ariadne.RepairLoopExample

/-! # Actual local symmetries on the two loops in (11.6) -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample
universe u
variable (G : Type u) [CommGroup G]

/-- The face retains both loops and the free vertex. -/
def localStatic : LocalRepair (frame (1 : G)) freeLayout.P boundary where
  lift := (staticRepair G).lift
  op := (staticRepair G).op
  over := (staticRepair G).over
  factor := (staticRepair G).factor
  face f := (staticRepair G).face f.val
  fixed := (staticRepair G).fixed
  outside _ _ := rfl

/-- A simultaneous translation is compatible with both loops. -/
def localShift (g : G) : LocalReident (localStatic G) (localStatic G) where
  app x := (loopAction g).app x.val
  fixed _ h := False.elim h
  square e := (loopAction g).square e.val

/-- Distinct translations remain distinguishable despite having the same endpoints. -/
theorem localShift_injective : Function.Injective (localShift G) := by
  intro g h e
  exact congrArg (fun f : LocalReident (localStatic G) (localStatic G) =>
    arrow (f.app ⟨vertex, trivial⟩)) e

/-- A nonidentity symmetry does not coincide with the identity translation. -/
theorem localShift_ne (g : G) (h : g ≠ 1) : localShift G g ≠ localShift G 1 :=
  fun e => h (localShift_injective G e)

end SHIGURE.Ariadne.ReferenceExample
