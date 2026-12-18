import Formal.SHIGURE.Part6.ObservationRevision.DefiniteAddition
import Formal.SHIGURE.Part6.PartialPresentations.ConditionalExample

/-! # Resolving mixed applicability by an addition (§19.1)

## Implementation notes

Retain the unknown output entry of Example 18.2 and add an observation
of the same output. The original record still constrains the slot. The
mixed antecedent and the formerly uncertain conclusion both become
certain at the indicated fixed inputs.
-/

namespace SHIGURE.Observation.LawExample

/-- Add the known graph value without removing the slot entry. -/
def confirmed : Presentation frame :=
  ⟨unknown.background, insert (entry (.known 0)) unknown.records⟩

/-- This is an addition in Definition 19.1. -/
theorem adds_confirmed : unknown.Adds confirmed := ⟨Set.subset_insert _ _, Set.Subset.rfl⟩

/-- The constant zero completion still realizes both records. -/
theorem confirmed_nonempty : confirmed.Comp.Nonempty := by
  obtain ⟨hb, he⟩ := (unknown.mem_comp _).mp mixed.1.1
  refine ⟨_, (confirmed.mem_comp _).mpr ⟨hb, ?_⟩⟩
  rintro x (hx | hx)
  · subst x
    exact (matches_iff _ _).mpr rfl
  · exact he x hx

/-- The new entry decides the operation at the fixed input. -/
theorem confirmed_zero (w) (hw : w ∈ confirmed.Comp) : w.total () zero = 0 :=
  (matches_iff w (.known 0)).mp (((confirmed.mem_comp _).mp hw).2 _ (Or.inl rfl))

/-- The antecedent that used to be mixed now applies throughout. -/
theorem resolved_application :
    unknown.applicability outputLaw (.cons 0 zero) = some .unknown ∧
      confirmed.applicability outputLaw (.cons 0 zero) = some .yes :=
  ⟨outputLaw_applicability 0, (confirmed.applicability_yes _ _ confirmed_nonempty).mpr
    fun w hw => (outputLaw_input_iff w 0).mpr (confirmed_zero w hw)⟩

/-- The old certain application is preserved, but its conclusion is refined. -/
theorem resolved_conclusion :
    unknown.conclusionValue law zero = some .unknown ∧
      confirmed.conclusionValue law zero = some .yes := by
  have h := adds_confirmed.applicability_eq confirmed_nonempty law zero
    (by decide : Truth.yes ≠ .unknown) applicability_zero
  rw [confirmed.conclusionValue_of_applicability_yes law zero confirmed_nonempty h]
  exact ⟨conclusionValue_zero, (value_yes confirmed_nonempty _).mpr
    fun w hw => (conclusion_zero_iff w).mpr (confirmed_zero w hw)⟩

end SHIGURE.Observation.LawExample
