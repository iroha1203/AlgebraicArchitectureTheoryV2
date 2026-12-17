import Formal.SHIGURE.Part4.DeformationsObstructions.FreeCellsGlobal

/-! # One fixed and one free integer coordinate -/

noncomputable section
namespace SHIGURE.Ariadne.FreeCells
open CategoryTheory Opposite Piece
universe u v w t r
variable {L : Type u} (A : L → Type v) [∀ i, AddCommGroup (A i)]
  (P : Set L)


namespace Test

/-- Fix the first coordinate and assign the unit to the other. -/
def unit : Global (fun _ : Bool => ℤ) {false} :=
  fill.{0,0,0} (fun _ : Bool => ℤ) {false} (fun _ => 1)

/-- The fixed entry is forced to vanish. -/
theorem fixed : unit.val false = 0 :=
  congrFun (show cut (fun _ : Bool => ℤ) {false} unit.val = 0 from unit.property) ⟨false,rfl⟩

/-- Dropping the fixed entry does not erase the other. -/
theorem retained : unit.val true ≠ 0 := by
  have e : unit.val true = 1 := dif_pos (by decide : true ∉ ({false} : Set Bool))
  exact e.trans_ne one_ne_zero

end Test

end SHIGURE.Ariadne.FreeCells
