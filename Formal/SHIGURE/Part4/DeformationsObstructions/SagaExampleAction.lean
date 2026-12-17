import Formal.SHIGURE.Part4.DeformationsObstructions.SagaExampleData
import Mathlib.Algebra.Group.Action.Hom

/-! # Actual translations and the independent lift action -/

noncomputable section
namespace SHIGURE.Saga
open CategoryTheory Opposite
universe u v w t r s
variable {C : Type u} [Category.{v} C]

namespace IntegerTest
open Cech Cech.Test

/-- Reading an integer displacement in the equation quotient. -/
def value (A : Diagramᵒᵖ) : ℤ →+* observations.Ring A := Ideal.Quotient.mk _

/-- The original action adds the total displacement to an integer state. -/
def actions : Actions reading where
  X := (Functor.const _).obj ℤ
  Y := observations.coeff ⋙ forget Ab
  β A := value A
  natural f x := observations.cut_mk f x
  words _ := AddAction.compHom ℤ total
  shifts A := inferInstanceAs (AddAction (observations.Ring A) (observations.Ring A))
  word_map _ g x := by
    change ℤ at x
    change total g + x = total (FreeAbelianGroup.map id g) + x
    rw [FreeAbelianGroup.map_id]
    rfl
  shift_map _ _ _ := map_add _ _ _
  trivial _ g h x := by
    change ℤ at x
    change total g + x = x
    rw [show total g = 0 from h,zero_add]
  move _ x y := by
    change ℤ at x y
    refine ⟨FreeAbelianGroup.of (y - x),?_⟩
    change total (FreeAbelianGroup.of (y - x)) + x = y
    rw [total,FreeAbelianGroup.lift_apply_of,id_eq,sub_add_cancel]
  orbit A y := by
    change observations.Ring A at y
    change Function.Bijective fun q : observations.Ring A => q + y
    exact (Equiv.addRight y).bijective
  generator A d x := by
    change ℤ at x d
    change value A (total (FreeAbelianGroup.of d) + x) = value A d + value A x
    rw [map_add,total,FreeAbelianGroup.lift_apply_of,id_eq]

end IntegerTest

end SHIGURE.Saga
