import Formal.SHIGURE.Part6.OverwritePareto.Network.Examples

/-! # Negative tests for the projected functions in Example 21.29

## Implementation notes

On the parallel pair use a fixed assignment but vary the input. A
second test varies the proposed physical operations at a single input.
Identical functions along both paths need not be permitted replacements.
-/

namespace SHIGURE.Ariadne.Overwrite.Parallel

open Network
open scoped SHIGURE.Ariadne.Overwrite

/-- The same written zero satisfies the face at zero and fails it at one. -/
theorem laws_pair :
    (data (ZMod 2)).Laws first 0 0 ∧ ¬ (data (ZMod 2)).Laws first 0 1 :=
  ⟨(first_iff _ _ _).mpr rfl, fun h => zero_ne_one ((first_iff _ _ _).mp h)⟩

/-- Actual functions produced by the assignment exhibit the same distinction. -/
theorem replacement_pair :
    let D := data (ZMod 2)
    D.IsReplacement first 0 (D.overwrite first 0 0) ∧
      ¬ D.IsReplacement first 1 (D.overwrite first 0 1) := by
  intro D
  exact ⟨(D.isReplacement_iff _ _ _).mpr laws_pair.1,
    fun h => laws_pair.2 ((D.isReplacement_iff _ _ _).mp h)⟩

/-- Constant functions along both paths agree everywhere but fail
the required linear part, even when both edges may be changed. -/
theorem wrong_projection :
    ¬ (data (ZMod 2)).IsReplacement both 0 (fun _ _ => 0) := by
  intro h
  have e : (0 : ZMod 2) - 0 = 1 := h.1 f 1
  exact zero_ne_one ((sub_zero (0 : ZMod 2)).symm.trans e)

/-- Translating both paths by one preserves their linear parts and
their equality. It illegally changes the second, undesignated edge. -/
theorem changed_outside :
    ¬ (data (ZMod 2)).IsReplacement first 0 (fun _ x => x + 1) := by
  intro h
  have e : (0 : ZMod 2) + 1 = (data (ZMod 2)).edge 0 g 0 :=
    congrFun (h.2.1 g (by decide)) 0
  rw [edge, zero_add, zero_add] at e
  exact one_ne_zero e

end SHIGURE.Ariadne.Overwrite.Parallel
