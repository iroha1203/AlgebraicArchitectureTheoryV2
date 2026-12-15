import Formal.SHIGURE.Part4.HomologicalFoundations.SquareTorsor

/-!
# Transport of the derivation action in Theorem 12.2

Use the equivalence in both directions so that no base point needs
to be selected on either side. This also preserves the subtraction
operation of the original torsor.
-/

noncomputable section
namespace SHIGURE.MarkedLift

variable {G X Y : Type*} [AddGroup G] (T : AddTorsor G X) (e : X ≃ Y)

/-- Transport the given action and subtraction across the equivalence of fibers. -/
def transport : AddTorsor G Y where
  nonempty := T.nonempty.map e
  vadd g y := e (T.vadd g (e.symm y))
  vsub y z := T.vsub (e.symm y) (e.symm z)
  zero_vadd y := by
    change e ((0 : G) +ᵥ e.symm y) = y
    rw [zero_vadd, Equiv.apply_symm_apply]
  add_vadd g h y := by
    change e ((g + h) +ᵥ e.symm y) = e (g +ᵥ e.symm (e (h +ᵥ e.symm y)))
    rw [Equiv.symm_apply_apply, add_vadd]
  vsub_vadd' y z := by
    change e ((e.symm y -ᵥ e.symm z : G) +ᵥ e.symm z) = y
    rw [vsub_vadd, Equiv.apply_symm_apply]
  vadd_vsub' g y := by
    change e.symm (e (g +ᵥ e.symm y)) -ᵥ e.symm y = g
    rw [Equiv.symm_apply_apply, vadd_vsub]

/-- Reading the transported action returns exactly the original translation. -/
theorem transport_vadd (g : G) (y : Y) :
    e.symm ((transport T e).vadd g y) = T.vadd g (e.symm y) :=
  e.symm_apply_apply _

end SHIGURE.MarkedLift
