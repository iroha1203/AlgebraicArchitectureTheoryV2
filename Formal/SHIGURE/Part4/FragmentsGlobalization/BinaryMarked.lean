import Formal.SHIGURE.Part4.FragmentsGlobalization.BinaryInjection
import Formal.SHIGURE.Part4.FragmentsGlobalization.BinaryAlternating
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolMarked

/-! # The image of the specified torsor of Proposition 13.7 -/

noncomputable section
namespace SHIGURE.Binary
universe u v w t r z


open Alternating CountableTower

/-- The right-minus-left difference needs no dyadic correction. -/
theorem uncorrected : Represents (Protocol.cocycle.val 0) (total alternating) := by
  refine ⟨0,?_⟩
  rw [Binary.value,Protocol.marked_class.2.1]
  change (-1 / 3 : ℚ_[2]) = ((-1 / 3 : ℚ) : ℚ_[2]) - ((0 : ℚ) : ℚ_[2])
  norm_num

/-- Equations (13.5) and (13.6) agree for the torsor with its specified origins. -/
theorem agrees :
    inclusion (cechIso lifts.specified) = Binary.project (total alternating) := by
  rw [Protocol.marked_class.1]
  exact inclusion_apply uncorrected

end SHIGURE.Binary
