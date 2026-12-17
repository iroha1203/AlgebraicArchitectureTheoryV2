import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceChoices
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceCechIso
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceOrder
import Formal.SHIGURE.Part4.DeformationsObstructions.CechLiftGlobal

/-! # The specified class in Example 12.8 and (13.5) -/

noncomputable section
namespace SHIGURE.Alternating


open Cech

/-- Compute the choice-independent class by the two actual protocol solutions. -/
theorem specified_value : cechIso lifts.specified = marked := by
  rw [lifts.compute choices,Lifts.obstruction,cech_class]
  change project (six (linear (cut code_edge.dvd) (lifts.difference choices edge))) = _
  rw [actual_gap]
  rfl

/-- The obstruction remains nonzero in the Čech group itself. -/
theorem specified_ne : lifts.specified ≠ 0 := by
  intro h
  exact nonzero (by rw [← specified_value,h,map_zero])

/-- The actual specified class, before reading its initial value, has order three. -/
theorem specified_order : addOrderOf lifts.specified = 3 := by
  rw [← addOrderOf_injective cechIso.toAddMonoidHom cechIso.injective]
  change addOrderOf (cechIso lifts.specified) = _
  rw [specified_value,order]

/-- No choice of local lifts agrees on the overlap. -/
theorem incompatible (p : lifts.Choices) : ¬ lifts.Matches p :=
  fun h => specified_ne (lifts.matching_iff.mpr ⟨p,h⟩)

end SHIGURE.Alternating
