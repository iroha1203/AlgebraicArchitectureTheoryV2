import Formal.SHIGURE.Part4.DeformationsObstructions.ThickTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickCellTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickEquation
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickClosed

/-! # A nonzero face discrepancy invisible after reduction -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver

namespace Test
open SquareZero

/-- The same path is compared to itself by translation by two. -/
def offset : (signs.extend (ZMod 4)).C2 (compareWith forward) :=
  fun _ => insert modTwo ℤ ((1 : ℤ) ⊗ₜ[ℤ] two)

/-- All linear operations lift with zero translation. The face law holds
over the smaller algebra because the specified comparison reduces to zero. -/
def doubled : signs.Source modTwo (compareWith forward) offset where
  original _ := realize _ _ 0
  law := by
    intro i a
    exact (congrArg (· + signs.word _ (fun _ => realize _ _ 0) forward a)
      invisible.1).trans (zero_add _)
  lift e := ⟨realize _ _ 0, by rw [reduces_iff,realize_zero,realize_zero,map_zero]⟩

/-- The loop module is free of rank one. -/
local instance loopFree : ∀ x, Module.Free ℤ (signs.A x) :=
  fun _ => inferInstanceAs (Module.Free ℤ ℤ)

/-- With identical paths the defect is exactly the nonzero infinitesimal. -/
theorem actual : doubled.defect () ≠ 0 := by
  intro h
  have d := doubled.defect_apply ()
  rw [h,map_zero] at d
  apply invisible.2
  exact (add_sub_cancel_right (offset ()) (signs.word _ doubled.family forward 0)).symm.trans d.symm

/-- Changing the actual operations on both sides cannot repair this comparison. -/
theorem impossible (h : (signs.tensor (Kernel modTwo)).Values) :
    ¬ signs.Law (compareWith forward) (ZMod 4) offset (doubled.changeBy h) := by
  rw [doubled.repair_iff (fun _ => rfl)]
  intro e
  have f := congrFun e ()
  have z : (signs.tensor (Kernel modTwo)).d1 (compareWith forward) h () = 0 :=
    sub_self _
  rw [z,Pi.neg_apply,eq_comm,neg_eq_zero] at f
  exact actual f

end Test

end SHIGURE.AffineReduction
