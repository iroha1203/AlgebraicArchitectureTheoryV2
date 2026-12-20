import Formal.SHIGURE.Part6.OverwritePareto.Examples.Parallel

/-! # Additive corrections on the parallel network of Example 21.29

## Implementation notes

An additive reply has one entry per permitted edge. Extend it by zero
to the other edges. Its differential is the same column restriction as
in (21.19), but its right hand side is the full original defect from
Construction 21.1, since no reference translation is discarded.
-/

namespace SHIGURE.Ariadne.Overwrite.Parallel
open Query.Decision Network
open scoped SHIGURE.Ariadne.Overwrite NNReal ENNReal
variable (R : Type*) [CommRing R]

/-- The actual additive equation (21.1) for any allowed correction scope. -/
def additive (S : Finset (Edge Unit)) : Correction R R (↥S → R) (cells.F → R) where
  D := (data R).overwriteD S
  B := -(data R).defectMap
  b := -(data R).delta 0

/-- Numerical validity in this equation tests the corrected operations
on every state for this same original network. -/
theorem additive_valid_iff (S : Finset (Edge Unit)) (v : R) (h : ↥S → R) :
    (additive R S).Valid v (some h) ↔
      written R R S h f - written R R S h g = 0 :=
  ((data R).corrected_iff (align R) v (written R R S h)).symm.trans
    (correction_iff R (written R R S h) v)

/-- With both corrections allowed the precise equation is the
vanishing of their difference. -/
theorem additive_both_iff (v : R) (h : ↥both → R) :
    (additive R both).Valid v (some h) ↔ h fb - h gb = 0 := by
  rw [additive_valid_iff, written_mem R both h f fb.property,
    written_mem R both h g gb.property]
  exact Iff.rfl

/-- With only the first correction permitted the required number is
zero, in contrast with the overwritten value given by the query. -/
theorem additive_first_iff (v : R) (h : ↥first → R) :
    (additive R first).Valid v (some h) ↔ h fv = 0 := by
  rw [additive_valid_iff, written_mem R first h f fv.property,
    written_out R first h g (by decide), sub_zero]
  exact Iff.rfl

/-- Every scope permits the same zero correction at every input. -/
theorem additive_zero (S : Finset (Edge Unit)) (v : R) :
    (additive R S).Valid v (some 0) := by
  rw [additive_valid_iff, map_zero, Pi.zero_apply, Pi.zero_apply, sub_self]

/-- Example 21.29. All scopes have zero static and adaptive cost
for the additive response, at any price for the physical probe. -/
theorem additive_cost (S : Finset (Edge Unit)) (c : Unit → ℝ≥0) :
    staticCost (reading (data R) f) (additive R S).Valid c = 0 ∧
      adaptiveCost (reading (data R) f) (additive R S).Valid c = 0 :=
  costs_zero_of_common _ _ (some 0) (additive_zero R S)

/-- Example 21.29. On the very same probe the prescribed first-edge
overwrite is strictly dearer than the additive correction. -/
theorem additive_lt_first :
    let q := reading (data (ZMod 2)) f
    let c := fun _ : Unit => (1 : ℝ≥0)
    let change := (additive (ZMod 2) first).Valid
    let write := ((data (ZMod 2)).overwriteSystem first).Valid
    staticCost q change c < staticCost q write c ∧
      adaptiveCost q change c < adaptiveCost q write c := by
  dsimp only
  rw [(additive_cost _ _ _).1, (additive_cost _ _ _).2, cost_first.1, cost_first.2]
  exact ⟨zero_lt_one, zero_lt_one⟩

end SHIGURE.Ariadne.Overwrite.Parallel
