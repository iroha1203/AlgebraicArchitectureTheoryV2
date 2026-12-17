import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapeLayout
import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapeExample
import Formal.SHIGURE.Part4.Ariadne.PieceExample

/-! # An old loop shared and the other split in Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open Quiver
universe u v r s
variable {V : Type u} [Quiver.{v} V] (e : Edge V) {K : Cells.{u,v,r,s} V}

open CellExample

/-- Keep the first loop fixed and leave the second always allowed. -/
def sample : Layout cells where
  P := ReferenceExample.firstLoop
  candidates := ∅
  outside _ h := False.elim h

/-- Only one of the two parallel loops is eligible. -/
theorem eligible (b : Bool) : loop b ∈ sample.always ↔ b = true := by
  cases b
  · exact iff_of_false (fun h => h.1 rfl) Bool.false_ne_true
  · exact ⟨fun _ => rfl, fun _ => ⟨Ne.symm Bool.false_ne_true, fun h => h⟩⟩

/-- The new vertex lies in the whole presentation but not on the
shared first loop. Neither fresh edge is a candidate or fixed. -/
theorem loop_outside :
    Node.mid ∈ (part (loop true) (Closed.whole cells)).vertices ∧
    Node.mid ∉ (part (loop true) ReferenceExample.firstLoop).vertices ∧
    first (loop true) ∈ (layout (loop true) sample).always ∧
    second (loop true) ∈ (layout (loop true) sample).always :=
  ⟨trivial, free (loop true) sample ((eligible true).mpr rfl)⟩

end SHIGURE.Ariadne.Subdivision
