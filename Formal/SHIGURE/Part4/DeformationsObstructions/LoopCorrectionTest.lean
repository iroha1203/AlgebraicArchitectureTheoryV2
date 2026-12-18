import Formal.SHIGURE.Part4.DeformationsObstructions.LoopGluing
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopDiagramTest

/-! # A failed and a successful correction in Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory Cech
namespace Test
open SHIGURE.Banded.Test

/-- The repeated cover has an actual global object with identity
local identifications. -/
def same : Identification permutations () := fun _ => 𝟙 base

/-- Reading the ratio of the local identifications supplies a correction. -/
theorem exists_change : ∃ a : Family permutations, Ordered swaps a := by
  obtain ⟨a,h,_⟩ := from_global swaps same
  refine ⟨a,(ordered_iff _ _).mpr ?_⟩
  rw [h]
  exact same.coherent

/-- Leaving the transitions unchanged fails the very same ordered test. -/
theorem fails : ¬ Ordered swaps 1 := by
  intro h
  have he : correct swaps 1 = swaps := by
    funext s
    change swaps s ≫ 𝟙 _ = _
    rw [Category.comp_id]
  let A := piece repeated 0
  have e := (all_iff swaps 1).mp h A 0 1 2 (inside A 0) (inside A 1) (inside A 2)
  rw [← formula,he] at e
  exact nontrivial A e

end Test

end SHIGURE.Banded.Loop
