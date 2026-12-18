import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionArrows
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionStageTest
import Formal.SHIGURE.Part4.Ariadne.RepairExample

/-! # The actual second-loop repair survives restriction in Construction 13.4 -/

noncomputable section
namespace SHIGURE.Exhaustion
universe u v w t r z
open Ariadne Ariadne.CellExample Ariadne.ReferenceExample
namespace Test

/-- The nonzero correction requires the full permission for this
layout. The resulting repair is recovered from the tower with its
original lifts, even when the first stage omits the three-cell. -/
theorem repaired {G : Type*} [CommGroup G] (g : G) (hg : g ≠ 1) :
    IsEmpty (Repair (frame g) layout ∅) ∧
    ∃ A : Repairs loopCover layout (frame g),
      (Exhaustion.repair loopCover layout (frame g)).symm A = ReferenceExample.repair g ∧
      ∀ i (e : (loopCover.part i).edges),
        (A.val i).lift e.val = (ReferenceExample.repair g).lift e.val ∧
        (A.val i).op e.val = (ReferenceExample.repair g).op e.val := by
  let E := Exhaustion.repair loopCover layout (frame g)
  exact ⟨no_repair g hg,E (ReferenceExample.repair g),E.symm_apply_apply _,
    read_repair loopCover layout (ReferenceExample.repair g)⟩

end Test

end SHIGURE.Exhaustion
