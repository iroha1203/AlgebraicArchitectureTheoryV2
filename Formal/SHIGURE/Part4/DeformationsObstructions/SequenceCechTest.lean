import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceCechResult
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceStrict

/-! # Checks of strict matching and the obstruction in Example 12.8 -/

noncomputable section
namespace SHIGURE.Alternating


open Cech
namespace Test

/-- Three copies of the specified class vanish in actual cohomology. -/
theorem triple_zero : (3 : ℕ) • lifts.specified = 0 := by
  apply cechIso.injective
  rw [map_nsmul,specified_value,killed,map_zero]

/-- Two copies still do not cancel. -/
theorem twice_ne : (2 : ℕ) • lifts.specified ≠ 0 := by
  intro h
  have e := triple_zero
  rw [show 3 = 2 + 1 from rfl,add_smul,h,zero_add,one_smul] at e
  exact specified_ne e

/-- The Čech obstruction precludes integer solutions independently of direct elimination. -/
theorem no_solution : ¬ Nonempty (Lifts ℤ) := fun h => specified_ne (global_iff.mpr h)

end Test

end SHIGURE.Alternating
