import Formal.SHIGURE.Part4.DeformationsObstructions.SquareMarkedResult

/-! # Testing the modulus condition on the specified class -/

noncomputable section
namespace SHIGURE.Rotation.Square
open Graph Cech
namespace Test

/-- Modulus one would erase the actual obstruction. -/
theorem disappears : (lifts 1).specified = 0 := by
  apply (signed 1).injective
  rw [equation_value,map_zero]
  decide

/-- With two positions both orientations represent the nonzero residue. -/
theorem persists : (lifts 2).specified ≠ 0 := (nonzero_classes (m := 2) (by decide)).2.1

end Test
end SHIGURE.Rotation.Square
