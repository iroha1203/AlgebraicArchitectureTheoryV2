import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Data.ZMod.Basic

/-! # The actual nonflat characteristic-two point

The original characteristic-two map and its nonflatness proof are available
without the unrelated represented-stack and nilpotent-lifting examples.

Implementation notes: the three declarations, including their signatures,
bodies and declaration docstrings, are moved unchanged from SchemeGeometryExamples.
That module imports this leaf and continues to expose the same public names.
-/

namespace SHIGURE.StackGeometry
open AlgebraicGeometry CategoryTheory
noncomputable section

/-- The ordinary closed characteristic-two point of the integer spectrum. -/
def characteristicTwoPoint : Spec (CommRingCat.of (ZMod 2)) ⟶ Spec (CommRingCat.of ℤ) :=
  Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2)))

/-- A flat integer module cannot be the characteristic-two ring: multiplication by two must be injective. -/
private theorem zmodTwo_not_flat : ¬ Module.Flat ℤ (ZMod 2) := by
  intro h
  letI := h
  have hreg := Module.Flat.isSMulRegular_of_isRegular (M := ZMod 2)
    ((isRegular_iff_ne_zero).2 (show (2 : ℤ) ≠ 0 by decide))
  have hh : (1 : ZMod 2) = 0 := hreg (by decide : (2 : ℤ) • (1 : ZMod 2) = (2 : ℤ) • 0)
  exact one_ne_zero hh

/-- The actual characteristic-two point is not flat over the integer spectrum. -/
theorem characteristicTwoPoint_not_flat : ¬ Flat characteristicTwoPoint := by
  intro h
  have hr : (Int.castRingHom (ZMod 2)).Flat :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).mp h
  exact zmodTwo_not_flat ((RingHom.flat_algebraMap_iff).mp hr)

end

end SHIGURE.StackGeometry
