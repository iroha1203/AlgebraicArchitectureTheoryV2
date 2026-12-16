import Formal.SHIGURE.Part4.Ariadne.ConnectValue
import Formal.SHIGURE.Part4.Ariadne.ConnectExample

/-! # A nonzero class killed by the connecting map of Theorem 11.6 -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample
universe u
variable {G : Type u} [CommGroup G]

/-- Compare two different choices with an identical pair. Their images
are equal because both compute the very same global defect class. -/
theorem constantLoops_connect_kernel (g h : G) (hne : g ≠ h) :
    Gap.overlapClass (constantLoops g) (constantLoops h) ≠ 0 ∧
      Connect.connecting freeLayout.P _ _ (frame (1 : G)) doubleWhole
        (Gap.overlapClass (constantLoops g) (constantLoops h)) = 0 := by
  have e : freeLayout.P.Fixed (frame (1 : G)) := fun _ h => False.elim h
  have a := round_trip (1 : G)
  refine ⟨(constantLoops_ne g h hne).1, ?_⟩
  rw [Connect.value _ _ doubleWhole e a,
    ← Connect.value (constantLoops g) (constantLoops g) doubleWhole e a]
  exact constantLoops_connect_zero g

end SHIGURE.Ariadne.ReferenceExample
