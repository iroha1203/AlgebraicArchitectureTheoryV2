import Formal.SHIGURE.Part4.DeformationsObstructions.ThickReference
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickDefectTest
import Formal.SHIGURE.Part4.Ariadne.CellDiagramWhole

/-! # Prescribed lifts and a fixed face modulo four (Section 12.4) -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver

namespace Test
open SquareZero

/-- Fix both loops, including their common comparison face. -/
def region := Closed.whole (compareWith forward)

/-- The chosen linear lifts restrict to the entire fixed part. -/
def specified : signs.Prescribed modTwo (compareWith forward) region doubled.original :=
  fun i => doubled.lift i.val

/-- A zero comparison makes the two identical words agree. -/
theorem fixed_zero :
    signs.FixedLaw modTwo (compareWith forward) region doubled.original 0 specified :=
  fun _ _ _ => zero_add _

/-- A comparison invisible after reduction can still violate the fixed law. -/
theorem fixed_fails :
    ¬ signs.FixedLaw modTwo (compareWith forward) region doubled.original offset specified := by
  intro h
  have eqn := h () trivial 0
  exact invisible.2 (add_right_cancel (eqn.trans (zero_add _).symm))

/-- The reference construction preserves all prescribed maps even when
the reduced operation does not determine a unique lift. -/
theorem realized :
    ∃ S : signs.Source modTwo (compareWith forward) 0,
      S.original = doubled.original ∧ ∀ i : region.edges, S.family i.val = (specified i).val := by
  apply signs.reference modTwo _ region doubled.original 0 specified
  · exact ZMod.castHom_surjective (by decide : 2 ∣ 4)
  · intro i x
    change reduce modTwo _ 0 + _ = _
    rw [map_zero,zero_add]
    rfl

end Test

end SHIGURE.AffineReduction
