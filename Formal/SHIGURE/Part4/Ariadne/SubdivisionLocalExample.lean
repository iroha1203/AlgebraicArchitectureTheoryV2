import Formal.SHIGURE.Part4.Ariadne.SubdivisionLocalData
import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapePermissionExample
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFactorIdentity
import Formal.SHIGURE.Part4.Ariadne.ReferenceDefectExample

/-! # Two overlapping pieces in Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CellExample ReferenceExample Factor
universe w

/-- A nonzero first label belongs to the whole two-loop system
but is impossible on the first loop alone, despite the common vertex. -/
theorem local_parameter (G : Type w) [CommGroup G] [Nontrivial G] :
    let H := ReferenceExample.frame (1 : G)
    let F := unitFactor H (loop true)
    ∃ a : F.Mid, a ∈ F.parameter (Closed.whole cells) ∧
      a ∉ F.parameter ReferenceExample.firstLoop := by
  intro H F
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let a : F.Mid := coordinate vertex g
  refine ⟨a, ?_, ?_⟩
  · rw [F.parameter_full _ (by trivial)]
    trivial
  · rw [F.parameter_zero _ loop_outside.2.1]
    intro ha
    exact hg (congrArg ((ReferenceExample.selection G).act (x := vertex))
      (show a = 0 from ha))

end SHIGURE.Ariadne.Subdivision
