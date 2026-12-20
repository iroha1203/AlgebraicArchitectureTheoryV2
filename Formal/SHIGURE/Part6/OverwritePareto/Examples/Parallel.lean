import Formal.SHIGURE.Part6.OverwritePareto.Examples.Costs
import Formal.SHIGURE.Part6.OverwritePareto.Examples.Queries
import Formal.SHIGURE.Part6.OverwritePareto.Network.System
import Formal.SHIGURE.Part6.OverwritePareto.Choice.Validity

/-! # The three prescribed costs of Example 21.29

## Implementation notes

Use the same physical reading and weight for all three rows. The output
type depends on the exact designation, even for the empty set. For the
comparison with Definition 21.31 the output carries its own designation,
so it can always leave both operations untouched.
-/

namespace SHIGURE.Ariadne.Overwrite.Parallel
open Query.Decision SHIGURE.Overwrite
open scoped SHIGURE.Ariadne.Overwrite NNReal ENNReal

local notation "F" => ZMod 2
local notation "Q" => reading (data F) f
local notation "system" => Network.Primitives.overwriteSystem (data F)

/-- First row of Example 21.29. The empty assignment is a successful
concrete answer on both inputs, and is free. -/
theorem cost_noneSet :
    staticCost Q (system noneSet).Valid (fun _ => 1) = 0 ∧
      adaptiveCost Q (system noneSet).Valid (fun _ => 1) = 0 :=
  costs_zero_of_common _ _ (some 0) fun v =>
    ((data F).overwrite_valid_some noneSet (align F) v 0).mpr ((none_iff F 0 v).mpr trivial)

/-- The middle row is always solvable. An actual reading of the
original first edge supplies its required new value. -/
theorem first_answer (v : F) :
    (system first).Valid v (some (fun _ => Q () v)) := by
  rw [(data F).overwrite_valid_some first (align F), first_iff, reading_eq_input]

/-- The middle-row procedure evaluates its answer before returning it. -/
theorem correct_first :
    Correct Q (system first).Valid (readAndDecode (fun y => some (fun _ => y))) :=
  correct_readAndDecode _ _ first_answer

/-- No concrete output, even the failure symbol, works at both inputs
for the prescribed first edge. -/
theorem incompatible_first (z : Option (↥first → F)) :
    (system first).Valid 0 z → ¬ (system first).Valid 1 z := by
  cases z with
  | none =>
    intro h
    exact (h ⟨_, first_answer 0⟩).elim
  | some a =>
    rw [(data F).overwrite_valid_some first (align F),
      (data F).overwrite_valid_some first (align F)]
    exact fun h₀ h₁ => no_common_first F a ⟨h₀, h₁⟩

/-- Middle row of Example 21.29. Every correct rule must pay for the
reading, including those allowed to repeat the probe. -/
theorem cost_first :
    staticCost Q (system first).Valid (fun _ => 1) = 1 ∧
      adaptiveCost Q (system first).Valid (fun _ => 1) = 1 := by
  simpa only [ENNReal.coe_one] using
    costs_of_single_reading Q (fun _ => 1) (valid := (system first).Valid)
      (fun y => some (fun _ => y)) first_answer 0 1 incompatible_first

/-- Final row of Example 21.29. The assignment of two zeros works
before the input has been read. -/
theorem cost_both :
    staticCost Q (system both).Valid (fun _ => 1) = 0 ∧
      adaptiveCost Q (system both).Valid (fun _ => 1) = 0 :=
  costs_zero_of_common _ _ (some 0) fun v =>
    ((data F).overwrite_valid_some both (align F) v 0).mpr (common_both F v)

/-- Definition 21.31 on the same two edges. Every permission set
allows retaining both original translations, giving zero cost even
when the first edge alone is available for writing. -/
theorem permitted_cost (S : Finset (Edge Unit)) :
    let valid := Choice.valid (V := fun K : Finset (Edge Unit) => ↥K → F)
      (fun K v a => (data F).Laws K a v) S
    staticCost Q valid (fun _ => 1) = 0 ∧ adaptiveCost Q valid (fun _ => 1) = 0 := by
  intro valid
  apply costs_zero_of_common _ _ (some ⟨noneSet, 0⟩)
  intro v
  exact Choice.valid_some.mpr ⟨Finset.empty_subset S, (none_iff F 0 v).mpr trivial⟩

end SHIGURE.Ariadne.Overwrite.Parallel
