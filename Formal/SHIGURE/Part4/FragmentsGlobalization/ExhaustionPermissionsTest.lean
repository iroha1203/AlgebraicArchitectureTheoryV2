import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionPermissions
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionPermittedArrows
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionStageTest
import Formal.SHIGURE.Part4.Ariadne.RepairExample

/-! # The permission test on the second loop -/

noncomputable section
namespace SHIGURE.Exhaustion
universe u v w t r z
open CategoryTheory Ariadne Ariadne.CellExample Ariadne.ReferenceExample

namespace Test
variable {G : Type*} [CommGroup G] (g : G)

/-- Full permission retains the actual repair in the tower. -/
theorem permitted : Nonempty (Permitted loopCover layout Set.univ (frame g)) :=
  ⟨projectPermitted loopCover layout Set.univ (ReferenceExample.repair g)⟩

/-- Removing permission eliminates every such local family. -/
theorem forbidden (h : g ≠ 1) : IsEmpty (Permitted loopCover layout ∅ (frame g)) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨A,_⟩ := (permitted_bijective loopCover layout ∅ (frame g)).surjective x
  exact (no_repair g h).false A

/-- The identity on the example is recovered from the restricted arrows. -/
theorem recover_identity :
    let A := ReferenceExample.repair g
    let e := permittedArrows loopCover layout Set.univ A A
    e.symm (e (𝟙 A)) = 𝟙 A :=
  Equiv.symm_apply_apply _ _

end Test

end SHIGURE.Exhaustion
