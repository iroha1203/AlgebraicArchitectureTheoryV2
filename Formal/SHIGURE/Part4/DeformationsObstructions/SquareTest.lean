import Formal.SHIGURE.Part4.DeformationsObstructions.SquareData

/-! # The closing intersection and a missing diagonal -/

noncomputable section
namespace SHIGURE.Rotation.Square
open Graph Cech

/-- The last and first edge meet at the vertex zero. -/
theorem closing : Sum.inl 0 ∈ (overlap U (pair (show (0 : Fin 4) < 3 by decide))).val := by
  intro i
  rw [vertex_iff]
  change (0 : Fin 4) = (if i = 0 then 0 else 3) ∨ 0 = (if i = 0 then 0 else 3) + 1
  split <;> decide

/-- Opposite edges have no common vertex. -/
theorem diagonal (v : Fin 4) : ¬(Sum.inl v ∈ U 0 ∧ Sum.inl v ∈ U 2) := by
  rw [vertex_iff,vertex_iff]
  revert v
  decide

end SHIGURE.Rotation.Square
