import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Cost
import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Plan

/-! # Exact input representations for a fixed query rule

## Implementation notes

Section 21.9. The original and represented input types can each be
the subtype cut out by known data. Surjectivity alone suffices for the comparison on the whole problem. For each run and
each ordered transcript no surjectivity is needed. The rule itself,
including its values away from actual executions, is kept fixed.
-/

namespace SHIGURE.Query.Decision

variable {U V J Z : Type*} {A : J → Type*} {C : Type*} [CompleteLattice C]
  {q : ∀ j : J, U → A j} {p : ∀ j : J, V → A j} (u : V → U)
  (same : ∀ j v, p j v = q j (u v))

/-- Any surjective input representation still covers the inputs
satisfying the promised condition when restricted to its preimage. -/
theorem covers_preimage (s : Set U) (cover : Function.Surjective u) :
    Function.Surjective (fun v : ↥(u ⁻¹' s) => (⟨u v.val,v.property⟩ : s)) := by
  rintro ⟨x,hx⟩
  obtain ⟨v,rfl⟩ := cover x
  exact ⟨⟨v,hx⟩,rfl⟩

include same

/-- An unchanged procedure produces exactly the same run, including
all repeats, on the corresponding input. -/
theorem runs_on_input_iff (r : Rule A Z) (v : V) (h : History A) (js : List J) (z : Z) :
    Runs p r v h js z ↔ Runs q r (u v) h js z := by
  induction js generalizing h with
  | nil => rw [runs_nil_iff, runs_nil_iff]
  | cons j js ih => rw [runs_cons_iff, runs_cons_iff, ih, same]

/-- Exact equality of the recorded sequence of question tags and answers. -/
theorem record_on_input (v : V) (js : List J) :
    record p v js = record q (u v) js := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [record_cons, record_cons, ih, same]

variable (cover : Function.Surjective u)
include cover

/-- A rule is correct on the representation exactly when it is correct
on all original inputs. -/
theorem correct_on_input_iff (valid : U → Z → Prop) (r : Rule A Z) :
    Correct p (fun v => valid (u v)) r ↔ Correct q valid r := by
  constructor
  · intro hc x
    obtain ⟨v,rfl⟩ := cover x
    obtain ⟨js,z,run,hz⟩ := hc v
    exact ⟨js,z,(runs_on_input_iff u same r v [] js z).mp run,hz⟩
  · intro hc v
    obtain ⟨js,z,run,hz⟩ := hc (u v)
    exact ⟨js,z,(runs_on_input_iff u same r v [] js z).mpr run,hz⟩

/-- Even an incorrect procedure has the same cost on all of its
terminating runs on the two input types. -/
theorem worst_on_input (r : Rule A Z) (charge : List J → C) :
    worst p r charge = worst q r charge := by
  apply le_antisymm
  · exact worst_le_iff.mpr fun v js z run =>
      ((runs_on_input_iff u same r v [] js z).mp run).le_worst charge
  · apply worst_le_iff.mpr
    intro x js z run
    obtain ⟨v,rfl⟩ := cover x
    exact ((runs_on_input_iff u same r v [] js z).mpr run).le_worst charge

/-- Changing only the input representation leaves the optimum fixed. -/
theorem adaptive_on_input (valid : U → Z → Prop) (charge : List J → C) :
    adaptive p (fun v => valid (u v)) charge = adaptive q valid charge := by
  apply le_antisymm
  · exact le_adaptive fun r hc =>
      (((correct_on_input_iff u same cover valid r).mpr hc).adaptive_le charge).trans_eq
        (worst_on_input u same cover r charge)
  · exact le_adaptive fun r hc =>
      (((correct_on_input_iff u same cover valid r).mp hc).adaptive_le charge).trans_eq
        (worst_on_input u same cover r charge).symm

end SHIGURE.Query.Decision
