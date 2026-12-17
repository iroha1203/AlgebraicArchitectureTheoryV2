import Formal.SHIGURE.Part4.DeformationsObstructions.SquareGlobal

/-! # Removing the closing step restores a global state -/

noncomputable section
namespace SHIGURE.Rotation.Square
open Graph Cech

variable (m : ℕ) [NeZero m]

/-- When every edge label vanishes the identity family is a global state. -/
def identityFamily : graph.State (fun _ => (0 : ZMod m)) Set.univ := by
  refine ⟨fun _ => 1,fun _ _ _ _ => ?_⟩
  rw [mul_one]
  exact atZero_injective (atZero_one.trans (atZero_turn _).symm)

/-- For two positions the actual closing step already prevents any solution. -/
theorem two_positions : ¬Nonempty (graph.State (label 2) Set.univ) :=
  impossible (by decide)

end SHIGURE.Rotation.Square
