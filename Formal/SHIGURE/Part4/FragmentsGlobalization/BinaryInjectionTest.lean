import Formal.SHIGURE.Part4.FragmentsGlobalization.BinaryMarked
import Formal.SHIGURE.Part4.FragmentsGlobalization.BinaryCohomology

/-! # Positive and negative tests for removing denominators -/

noncomputable section
namespace SHIGURE.Binary
universe u v w t r z


open Alternating CountableTower Protocol.Prefix
namespace Test

/-- The two specified cohomology classes have exactly the same image. -/
theorem same :
    Binary.inclusion (cechIso lifts.specified) = cohomology (classMap alternating) := by
  rw [cohomology_apply,agrees]

/-- The zero class admits a zero representative. -/
theorem zero : Represents 0 0 := by
  refine ⟨0,?_⟩
  change ((0 : ℤ_[2]) : ℚ_[2]) = ((0 : ℚ) : ℚ_[2]) - ((0 : ℚ) : ℚ_[2])
  simp

/-- The specified difference does not. -/
theorem no_zero : ¬ Represents (Protocol.cocycle.val 0) 0 := by
  intro h
  exact Binary.nonzero ((Binary.unique uncorrected h).trans (map_zero _))

end Test

end SHIGURE.Binary
