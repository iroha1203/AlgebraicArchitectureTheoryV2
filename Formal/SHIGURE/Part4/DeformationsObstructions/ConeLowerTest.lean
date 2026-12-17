import Formal.SHIGURE.Part4.DeformationsObstructions.ConeSum

/-! # An integer correction on a supported edge -/

noncomputable section
namespace SHIGURE.Cech.Cone
open CategoryTheory Opposite
universe u v w t r
variable {I : Type u} [LinearOrder I] {n : ℕ} {i : I}

namespace Test

/-- Unit displacement along the one ordered edge. -/
def unitEdge : Row (Set.univ : Set (Fin 2)) ℤ 1 := fun _ _ => 1

/-- The cochain vanishes at the contracting vertex and retains the
full edge label at the later vertex. -/
theorem correction :
    let x := lower (show (0 : Fin 2) ∈ Set.univ from trivial) unitEdge
    x (point 0) (fun _ => trivial) = 0 ∧ x (point 1) (fun _ => trivial) = 1 := by
  exact ⟨lower_of_eq _ _ _ _ rfl,lower_of_lt _ _ _ _ (by decide)⟩

/-- Taking the ordered difference recovers the unit, not its negative. -/
theorem orientation :
    let y := d (lower (show (0 : Fin 2) ∈ Set.univ from trivial) unitEdge)
    let p := pair (show (0 : Fin 2) < 1 by decide)
    y p (fun _ => trivial) = 1 ∧ y p (fun _ => trivial) ≠ -1 := by
  dsimp only
  rw [d_zero]
  decide

end Test

end SHIGURE.Cech.Cone
