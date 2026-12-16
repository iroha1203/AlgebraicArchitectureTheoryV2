import Formal.SHIGURE.Part4.Ariadne.OmegaData
import Formal.SHIGURE.Part4.Ariadne.ConnectTest

/-! # Projection of loop classes to (11.7) -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample
universe u
variable {G : Type u} [CommGroup G]

/-- The zero class of two identical repairs remains zero in the quotient. -/
theorem projected_same (g : G) :
    Omega.project freeLayout.P _ _ (frame (1 : G))
      (Gap.overlapClass (constantLoops g) (constantLoops g)) = 0 := by
  rw [constantLoops_zero, map_zero]

/-- A nonzero class to test the kernel identification on the same cover. -/
theorem loop_kernel_ne_bot (g h : G) (hne : g ≠ h) :
    (Connect.connecting freeLayout.P _ _ (frame (1 : G)) doubleWhole).hom.ker ≠ ⊥ := by
  obtain ⟨hu, hz⟩ := constantLoops_connect_kernel g h hne
  intro e
  have m : Gap.overlapClass (constantLoops g) (constantLoops h) ∈
      (Connect.connecting freeLayout.P _ _ (frame (1 : G)) doubleWhole).hom.ker := hz
  rw [e] at m
  exact hu m

end SHIGURE.Ariadne.ReferenceExample
