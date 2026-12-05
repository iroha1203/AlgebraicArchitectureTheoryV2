import Formal.SHIGURE.Part3.SemanticChanges.SharedPrimitiveNames
import Formal.SHIGURE.Part3.SemanticChanges.ClosedFixedTheoryBasicExamples

/-! # Actual fixed zero is shared while the ambient ones stay independent

Both nullary primitives use the same fixed input and output sorts. Only zero
belongs to the specified fixed signature. Their original independent models
therefore agree on zero while allowing the ambient one to change.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.SharedPrimitiveNameExamples

open SharedPrimitiveNames ClosedFixedTheoryBasicExamples

/-- The actual closed fixed inclusion selects the original nullary zero name. -/
def zeroNames : Unit → Bool := fixedNames.val.onTotal

/-- The actual inclusion is injective without a nonempty ambient-name premise. -/
theorem zeroNames_injective : Function.Injective zeroNames := by
  intro a b _
  cases a
  cases b
  rfl

/-- The fixed original zero occupies one literal shared name on both sides. -/
theorem fixed_zero_shared :
    left zeroNames zeroNames false = right zeroNames zeroNames false := by
  change left zeroNames zeroNames (zeroNames ()) = right zeroNames zeroNames (zeroNames ())
  rw [left_fixed _ _ zeroNames_injective, right_fixed _ _ zeroNames_injective]

/-- The original ambient one is outside the specified fixed primitive image. -/
def ambientOne : Nonfixed zeroNames := ⟨true, by
  rintro ⟨a, h⟩
  cases a
  exact Bool.false_ne_true h⟩

/-- Fixed input and output sorts do not merge unspecified ambient primitive names. -/
theorem ambient_one_distinct :
    left zeroNames zeroNames true ≠ right zeroNames zeroNames true := by
  change left zeroNames zeroNames ambientOne.val ≠ right zeroNames zeroNames ambientOne.val
  rw [left_nonfixed, right_nonfixed]
  intro impossible
  cases impossible

/-- Both independently supplied actual models have the same prescribed original zero. -/
theorem original_zero_values :
    originalModel.model.obj.total false Assignment.empty = false ∧
      changedModel.model.obj.total false Assignment.empty = false :=
  ⟨rfl, changedModel_total false⟩

/-- The independent original ambient-one values genuinely differ at the two endpoints. -/
theorem original_one_values :
    originalModel.model.obj.total true Assignment.empty = true ∧
      changedModel.model.obj.total true Assignment.empty = false :=
  ⟨originalModel_one, changedModel_total true⟩

end SHIGURE.SemanticChanges.SharedPrimitiveNameExamples
