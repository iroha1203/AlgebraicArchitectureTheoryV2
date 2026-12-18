import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleEncode
import Mathlib.Data.Fin.VecNotation

/-! # Ordered pairs and the differential in scalar coordinates (Example 12.14)

## Implementation notes

Keep all nine ordered pairs. The equality between opposite entries
and the vanishing of diagonal entries are consequences of the cocycle
equation on repeated labels. Starting with three coordinates would
require a separate normalization result for the given nerve.
-/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open TopologicalSpace Opposite SiteCech
namespace Cohomology

/-- Scalar arrays in the three labels of the cover. -/
abbrev Array1 := Fin 3 → Fin 3 → ZMod 2

/-- Uncurry the array using the two positions. -/
def arrayEquiv : Array1 ≃+ ((Fin 2 → Fin 3) → ZMod 2) where
  toFun a s := a (s 0) (s 1)
  invFun z i j := z ![i,j]
  left_inv _ := rfl
  right_inv z := funext fun _ =>
    congrArg z (funext (Fin.forall_fin_two.mpr ⟨rfl,rfl⟩))
  map_add' _ _ := rfl

/-- Cochain of all ordered pairs, repetitions included. -/
def table : Array1 ≃+ C 1 := arrayEquiv.trans pairs

/-- Applying the cochain to one actual pair. -/
theorem table_apply (a : Array1) (s : Fin 2 → Fin 3) :
    table a s = constant (region s) (a (s 0) (s 1)) := rfl

/-- The degree-zero differential has the sign of (12.7). -/
theorem differences (a : (Fin 1 → Fin 3) → ZMod 2) :
    delta nerve M 0 (write 0 a) = table (fun i j => a ![j] - a ![i]) := by
  funext s
  rw [delta_zero,component_write,component_write,table_apply]
  have h (i : Fin 2) : Nerve.face s i = ![Nerve.face s i 0] := by
    funext j
    rw [show j = 0 by omega]
    rfl
  rw [h 0,h 1,map_sub]
  rfl

end Cohomology

end SHIGURE.Triangle
