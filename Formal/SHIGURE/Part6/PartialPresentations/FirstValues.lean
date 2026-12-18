import Formal.SHIGURE.Part6.PartialPresentations.LawExample
import Formal.SHIGURE.Part6.PartialPresentations.Connectives

/-! # Three distinct outcomes of evaluating the Law of Example 18.2

Here we apply (18.2) directly to the original completion sets, with the
classical interpretation of the sequent supplied by Part 1.
-/

namespace SHIGURE.Observation.LawExample

/-- The observed family gives a conclusive negative answer. -/
theorem value_observed :
    value (presentation (.known 1)).Comp (fun w => law.Holds w.model) = some .no :=
  (value_no observed.1 _).mpr observed.2

/-- An unobserved output permits both outcomes. -/
theorem value_unobserved :
    value unknown.Comp (fun w => law.Holds w.model) = some .unknown :=
  (value_unknown ⟨_, mixed.1.1⟩ _).mpr ⟨⟨_, mixed.1⟩, ⟨_, mixed.2⟩⟩

/-- The incorrect filter can also make a previously mixed answer positive. -/
theorem value_filtered :
    value {w ∈ unknown.Comp | law.Holds w.model} (fun w => law.Holds w.model) = some .yes :=
  (value_yes filtered_true.1 _).mpr filtered_true.2

/-- The same filter applied to the observed family instead reports inconsistency. -/
theorem value_inconsistent :
    value {w ∈ (presentation (.known 1)).Comp | law.Holds w.model}
      (fun w => law.Holds w.model) = none := by
  rw [value_none, filtered_empty]
  exact Set.not_nonempty_empty

/-- Conclusiveness at the same candidate can be tested with both truth values. -/
theorem compatible_pair :
    Truth.yes.Allows (law.Holds (constant 0).model) ∧
    ¬ Truth.yes.Allows (law.Holds (constant 1).model) ∧
    Truth.no.Allows (law.Holds (constant 1).model) ∧
    ¬ Truth.no.Allows (law.Holds (constant 0).model) :=
  ⟨mixed.1.2, mixed.2.2, mixed.2.2, fun h => h mixed.1.2⟩

end SHIGURE.Observation.LawExample
