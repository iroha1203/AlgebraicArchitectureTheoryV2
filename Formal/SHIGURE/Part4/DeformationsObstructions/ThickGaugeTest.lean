import Formal.SHIGURE.Part4.DeformationsObstructions.ThickGaugeComp
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickSquare
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickDefectTest

/-! # Actual squares over the two loops modulo four (Section 12.4) -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver

namespace Test
open SquareZero

/-- The coefficient of the repeated translation is nonzero. -/
theorem nonzero : (1 : ℤ) ⊗ₜ[ℤ] two ≠ 0 := by
  intro h
  exact invisible.2 ((congrArg (insert modTwo ℤ) h).trans (map_zero _))

/-- The loop module of the comparison test is free. -/
local instance squareFree : ∀ x, Module.Free ℤ (signs.A x) :=
  fun _ => inferInstanceAs (Module.Free ℤ ℤ)

/-- A change is always intertwined with itself by the identity. -/
theorem self_square (h : (signs.tensor (Kernel modTwo)).Values) :
    signs.Intertwines modTwo (doubled.changeBy h) (doubled.changeBy h)
      (signs.gaugeId modTwo) :=
  signs.intertwines_id modTwo _

/-- Translation on the identity loop cannot be achieved by conjugation. -/
theorem no_square (b : signs.Gauge modTwo) :
    ¬ signs.Intertwines modTwo doubled.family
      (doubled.changeBy (fun _ => (1 : ℤ) ⊗ₜ[ℤ] two)) b := by
  rw [← doubled.change_zero,doubled.intertwines_iff,zero_add]
  intro h
  have e := congrFun h (⟨(),(),false⟩ : Edge Unit)
  let v : ℤ ⊗[ℤ] Kernel modTwo := signs.gauges modTwo b ()
  change (1 : ℤ) ⊗ₜ[ℤ] two = v - (LinearEquiv.refl ℤ ℤ).rTensor (Kernel modTwo) v at e
  have k : (LinearEquiv.refl ℤ ℤ).rTensor (Kernel modTwo) v = v := by
    induction v with
    | zero => exact map_zero _
    | tmul => rfl
    | add a b ha hb => rw [map_add,ha,hb]
  rw [k,sub_self] at e
  exact nonzero e

end Test

end SHIGURE.AffineReduction
