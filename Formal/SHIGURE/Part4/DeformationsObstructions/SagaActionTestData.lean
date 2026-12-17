import Formal.SHIGURE.Part4.DeformationsObstructions.SagaActionKernel
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaReadingTest

/-! # Testing relation descent on the constant period-two diagram -/

noncomputable section
namespace SHIGURE.Saga
open CategoryTheory Opposite
universe u v w t r s
variable {C : Type u} [Category.{v} C]

namespace Test
variable (C : Type u) [Category.{v} C]

/-- Every operation now reads as one full period. The equations themselves do not change. -/
def period : Reading (collapse C) (parity C) := { label C with
  read := fun _ _ => (2 : ℤ)
  read_map := fun _ _ => rfl }

/-- The comparison with the constant zero lift is equivariant for these readings. -/
def silent : Actions (period C) where
  X := (Functor.const Cᵒᵖ).obj Unit
  Y := (parity C).coeff ⋙ forget Ab
  β _ _ := 0
  natural _ _ := map_zero _
  words _ := { vadd := fun _ x => x, zero_vadd := fun _ => rfl, add_vadd := fun _ _ _ => rfl }
  shifts A := inferInstanceAs (AddAction ((parity C).Ring A) ((parity C).Ring A))
  word_map _ _ _ := rfl
  shift_map _ _ _ := map_add _ _ _
  trivial _ _ _ _ := rfl
  move _ x y := ⟨0, Subsingleton.elim (show Unit from x) y⟩
  orbit A y := by
    change (parity C).Ring A at y
    change Function.Bijective fun q : (parity C).Ring A => q + y
    exact (Equiv.addRight y).bijective
  generator A _ _ := by
    change (0 : (parity C).Ring A) = (period C).chi A _ + 0
    rw [add_zero]
    exact ((parity C).symbolic_zero A () ()).symm

end Test

end SHIGURE.Saga
