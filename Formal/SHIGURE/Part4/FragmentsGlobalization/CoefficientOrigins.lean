import Formal.SHIGURE.Part4.FragmentsGlobalization.CoefficientDescent
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolMarked

/-! # The actual local origins compute the connecting morphism -/

noncomputable section
namespace SHIGURE.Coefficient
universe u v w t r z
open CategoryTheory HomologicalComplex Exhaustion Protocol
open Alternating

open CountableTower Protocol.Prefix

/-- Both local solutions, in precisely the order used in the coefficient sequence. -/
def pair (n : ℕ) : Local := (first.val n,second.val n)

/-- Their image is the difference read from the represented torsor. -/
theorem image : each gap pair = Protocol.cocycle.val := by
  rw [Protocol.cocycle_eq]
  rfl

/-- Both preservation equations have the same right hand side. -/
theorem diagonal_value : diff Local pair = each diagonal alternating := by
  have u := (solution _).mp first.property
  have v := (solution _).mp second.property
  funext n
  apply Prod.ext
  · change diff (away 2) first.val n = (alternating n : away 2)
    rw [u]
    simp [input,alternating,apply_ite]
  · change diff (away 3) second.val n = (alternating n : away 3)
    rw [v]
    simp [input,alternating,apply_ite]

/-- The class in (13.5) maps to the same designated class in (13.6). -/
theorem specified : descend (cechIso lifts.specified) = classMap alternating := by
  rw [Protocol.marked_class.1,descend_apply]
  exact value _ pair alternating image diagonal_value

end SHIGURE.Coefficient
