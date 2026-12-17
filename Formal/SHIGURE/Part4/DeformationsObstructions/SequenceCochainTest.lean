import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceChoices
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceCochain
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceClass

/-! # The overlap coordinate detects the nontrivial choice -/

noncomputable section
namespace SHIGURE.Alternating


open Cech
namespace Test

/-- The zero cochain has zero projected value. -/
theorem zero_projects : project (readEdge 0) = 0 := by rw [map_zero,map_zero]

/-- The chosen difference has nonzero projected value. -/
theorem nonzero_projects : project (readEdge (lifts.difference choices)) ≠ 0 := by
  change project (six (linear (cut code_edge.dvd) (lifts.difference choices edge))) ≠ 0
  rw [actual_gap]
  exact nonzero

end Test

end SHIGURE.Alternating
