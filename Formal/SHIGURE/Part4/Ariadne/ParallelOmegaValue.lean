import Formal.SHIGURE.Part4.Ariadne.ParallelOmegaOverlap
import Formal.SHIGURE.Part4.Ariadne.ParallelOmegaRegions
import Formal.SHIGURE.Part4.Ariadne.ParallelRelativeClass
import Formal.SHIGURE.Part4.Ariadne.OmegaValue

/-! # The two obstruction values in Example 11.18 -/

noncomputable section
namespace SHIGURE.Ariadne.ParallelEdges
open AffineTower Quiver

open Piece
variable (v : Bool → F)
local notation "R" => ops v
local notation "D" => selection R R
local notation "W" => LocalKernel.complex fixed overlap (diagram v)
local notation "E" => LocalKernel.C1 fixed overlap D
local notation "U" => region false
local notation "V" => region true

/-- Taking the quotient by both restriction images leaves the common translation. -/
def omegaLine : Omega.ObstructionGroup fixed U V (diagram v) ≃+ F :=
  (QuotientAddGroup.quotientAddEquivOfEq (changes_zero v)).trans
    (QuotientAddGroup.quotientBot.trans (overlapLine v))

/-- Passing to the quotient leaves the value of the overlap class unchanged. -/
theorem omega_project (q : (W).homology 1) :
    omegaLine v (Omega.project fixed U V (diagram v) q) = overlapLine v q := rfl

/-- The signed difference also survives in the integration obstruction. -/
theorem omega_value :
    omegaLine v (Omega.obstruction (plan v false) (plan v true)) = v true - v false :=
  (omega_project v _).trans (overlap_value v)

/-- Theorem 11.6 sends the actual local difference to the specified
global defect, with the same value in the two coordinates. -/
theorem comparison :
    let q := Omega.obstruction (plan v false) (plan v true)
    let z := (Omega.equivalence fixed U V (diagram v) cover q).val
    z = Connect.defectClass fixed (diagram v) (law v) (coherent v) ∧
      relativeLine v z = omegaLine v q := by
  intro q z
  have h : z = Connect.defectClass fixed (diagram v) (law v) (coherent v) :=
    Omega.obstruction_value (plan v false) (plan v true) cover (law v) (coherent v)
  exact ⟨h,(congrArg (relativeLine v) h).trans
    ((relative_obstruction v).trans (omega_value v).symm)⟩

end SHIGURE.Ariadne.ParallelEdges
