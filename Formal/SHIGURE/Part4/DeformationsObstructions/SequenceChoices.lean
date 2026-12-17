import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceDiagram
import Formal.SHIGURE.Part4.DeformationsObstructions.CechLiftDifference

/-! # The prescribed pair of lifts as actual Čech choices -/

noncomputable section
namespace SHIGURE.Alternating


open Cech

/-- Interpret the two solutions on their own actual regions. -/
def choices : lifts.Choices := fun s =>
  if h : s 0 = 0 then restrict (cut (code_first s h).symm.dvd) first
  else restrict (cut (code_second s h).symm.dvd) second

/-- Converting the overlap back to its named ring preserves the translation. -/
theorem actual_gap :
    linear (cut code_edge.dvd) (lifts.difference choices edge) = difference := by
  change linear _ (gap
    (restrict (cut (code_dvd (face_le U edge 0))) (choices (face edge 0)))
    (restrict (cut (code_dvd (face_le U edge 1))) (choices (face edge 1)))) = _
  simp only [choices,dif_neg (show face edge 0 0 ≠ 0 from by decide),
    dif_pos (show face edge 1 0 = 0 from rfl)]
  rfl

end SHIGURE.Alternating
