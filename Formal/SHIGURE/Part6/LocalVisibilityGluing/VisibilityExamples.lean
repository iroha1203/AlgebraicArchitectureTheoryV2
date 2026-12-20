import Formal.SHIGURE.Part6.LocalVisibilityGluing.PartialReadings
import Mathlib.Algebra.Field.Basic

/-! # A change of admissible directions

Example 20.20 on any field, with the same coordinate functions in all
three tests.

## Implementation notes

Subtypes of the plane keep the allowed points visible in the statements.
Testing only the diagonal parameter would hide the change in domain.
-/

namespace SHIGURE.LocalVisibility.Examples

universe u
variable (K : Type u)

section
variable [Field K]

/-- The fixed plane point in Example 20.20 has zero evaluation. -/
theorem fixed_value (x : ({(0, 0)} : Set (K × K))) : x.val.2 = 0 :=
  congrArg Prod.snd (show x.val = (0, 0) from x.property)

/-- Example 20.20 with just the base object. -/
theorem fixed_visible :
    Visible (({(0, 0)} : Set (K × K)).restrict Prod.fst)
      (({(0, 0)} : Set (K × K)).restrict Prod.snd) :=
  ⟨fun _ => 0, funext (fixed_value K)⟩

/-- The indistinguishable pair in the whole plane of Example 20.20. -/
theorem plane_pair :
    ((0, 0) : K × K).1 = ((0, 1) : K × K).1 ∧
      ((0, 0) : K × K).2 ≠ ((0, 1) : K × K).2 :=
  ⟨rfl, zero_ne_one⟩

/-- Example 20.20 with both independent directions. -/
theorem plane_not_visible : ¬ Visible (Prod.fst : K × K → K) Prod.snd :=
  not_visible_of_pair (plane_pair K).1 (plane_pair K).2

end

/-- Restricting to the diagonal in Example 20.20 identifies the two coordinates. -/
theorem diagonal_evaluation :
    (Set.range (fun t : K => (t, t))).restrict Prod.snd =
      (Set.range (fun t : K => (t, t))).restrict Prod.fst := by
  funext x
  obtain ⟨_, t, rfl⟩ := x
  rfl

/-- Example 20.20 with just the diagonal direction. -/
theorem diagonal_visible :
    Visible ((Set.range (fun t : K => (t, t))).restrict Prod.fst)
      ((Set.range (fun t : K => (t, t))).restrict Prod.snd) := by
  rw [diagonal_evaluation]
  exact ⟨Subtype.val, rfl⟩

/-- A partial evaluation with a single possible defined value in Setting 20.18. -/
def partialBit (b : Bool) : Option Unit := if b then some () else none

/-- The domain bit alone suffices when the defined value is fixed. -/
theorem visible_bit : Visible id partialBit :=
  ⟨fun b => partialBit b.val, rfl⟩

/-- The same partial evaluation is invisible if the domain bit is hidden,
although all defined results coincide. -/
theorem hidden_bit : ¬ Visible (fun _ : Bool => ()) partialBit := by
  intro h
  have he := ((visible_partial_iff _ _).mp h).1 false true rfl
  exact (by decide : some () ≠ none) (he.mp rfl)

end SHIGURE.LocalVisibility.Examples
