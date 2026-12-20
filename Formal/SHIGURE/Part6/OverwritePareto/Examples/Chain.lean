import Formal.SHIGURE.Part6.OverwritePareto.Examples.Costs
import Formal.SHIGURE.Part6.OverwritePareto.Examples.Queries
import Formal.SHIGURE.Part6.OverwritePareto.Network.System

/-! # The downstream overwrite in Example 21.29

## Implementation notes

The input can be any scalar. At a fixed designation the answer is
a numerical vector or failure, as in Theorem 21.28. The upstream
reading gives a single-query realization of the forced value. The
two-edge solution instead uses the same pair of identities everywhere.
-/

namespace SHIGURE.Ariadne.Overwrite.Chain
open Query.Decision
open scoped SHIGURE.Ariadne.Overwrite NNReal ENNReal
variable (R : Type*) [CommRing R]

/-- Example 21.29. The entire one-column answer is forced, including
the exclusion of failure, by composition with the upstream operation. -/
theorem valid_second_iff (v : R) (z : Option (↥second → R)) :
    ((data R).overwriteSystem second).Valid v z ↔ z = some (fun _ => -v) := by
  cases z with
  | none =>
    rw [(data R).overwrite_valid_none second (align R)]
    exact iff_of_false (fun h => h ⟨fun _ => -v, (second_iff R _ v).mpr rfl⟩)
      (fun h => by cases h)
  | some a =>
    rw [(data R).overwrite_valid_some second (align R), second_iff, Option.some.injEq]
    constructor
    · intro h
      funext e
      have he : e = gv := Subtype.ext (Finset.mem_singleton.mp e.property)
      rw [he]
      exact h
    · rintro rfl
      rfl

/-- Distinct inputs share no downstream-only numerical answer. -/
theorem incompatible_second {v w : R} (ne : v ≠ w) (z : Option (↥second → R)) :
    ((data R).overwriteSystem second).Valid v z →
      ¬ ((data R).overwriteSystem second).Valid w z := by
  rw [valid_second_iff, valid_second_iff]
  intro hv hw
  exact ne (neg_injective (congrFun (Option.some.inj (hv.symm.trans hw)) gv))

/-- The history rule reads the original first edge and writes the
negative of that reply on the downstream edge. -/
theorem correct_second :
    Correct (reading (data R) f) ((data R).overwriteSystem second).Valid
      (readAndDecode (fun y => some (fun _ => -y))) := by
  apply correct_readAndDecode
  intro v
  rw [valid_second_iff, reading_f]

/-- With the upstream probe priced at one, the remaining input
dependence costs one in each optimization whenever zero and one differ. -/
theorem cost_second [Nontrivial R] :
    staticCost (reading (data R) f) ((data R).overwriteSystem second).Valid (fun _ => 1) = 1 ∧
    adaptiveCost (reading (data R) f) ((data R).overwriteSystem second).Valid (fun _ => 1) = 1 := by
  have h := costs_of_single_reading (reading (data R) f) (fun _ => 1)
    (valid := ((data R).overwriteSystem second).Valid) (fun y => some (fun _ => -y))
    (fun v => by rw [valid_second_iff, reading_f]) 0 1 (incompatible_second R zero_ne_one)
  simpa only [ENNReal.coe_one] using h

/-- Example 21.29. The zero assignments realize both identities, so
the optimum for overwriting both edges is zero for every probe price. -/
theorem cost_both (c : Unit → ℝ≥0) :
    staticCost (reading (data R) f) ((data R).overwriteSystem both).Valid c = 0 ∧
    adaptiveCost (reading (data R) f) ((data R).overwriteSystem both).Valid c = 0 :=
  costs_zero_of_common _ _ (some 0) fun v =>
    ((data R).overwrite_valid_some both (align R) v 0).mpr (both_identity R v).1

end SHIGURE.Ariadne.Overwrite.Chain
