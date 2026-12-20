import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Count
import Mathlib.Logic.Equiv.Option
import Mathlib.Logic.Equiv.Sum

/-! # Changing the whole output at a fixed query menu

## Implementation notes

Section 21.9. When only the output changes, no reconstruction of a
history is necessary. Even a history inconsistent with earlier steps
is sent unchanged to the original rule. The exact run comparison does
not require the output map to be injective. For an equivalence, use
the mathlib equivalence on functions, optional instructions and sums.
Costs may depend on the entire ordered list of requests.
-/

namespace SHIGURE.Query.Decision

variable {U J Z Z' : Type*} {A : J → Type*}
  {q : ∀ j : J, U → A j} {r : Rule A Z} {x : U} {h : History A} {js : List J}
  {valid : U → Z → Prop} {valid' : U → Z' → Prop} {C : Type*} [CompleteLattice C]

/-- Change just the terminal instruction, preserving undefined entries. -/
def recode (f : Z → Z') (r : Rule A Z) : Rule A Z' :=
  fun h => (r h).map (Sum.map id f)

/-- Inspect the instruction on the very same history. -/
theorem recode_apply (f : Z → Z') (r : Rule A Z) (h : History A) :
    recode f r h = (r h).map (Sum.map id f) := rfl

/-- The bounded interpreter commutes with any whole-output change. -/
theorem execute_recode (f : Z → Z') (r : Rule A Z) (answer : ∀ j, A j)
    (h : History A) (n : ℕ) :
    execute (recode f r) answer h n = (execute r answer h n).map f := by
  induction n generalizing h with
  | zero =>
    rw [execute, execute, recode_apply]
    rcases r h with _ | (j | z) <;> rfl
  | succ n ih =>
    rw [execute, execute, recode_apply]
    rcases r h with _ | (j | z)
    · rfl
    · exact ih _
    · rfl

/-- Every run from any history is recovered with precisely the same
requests and an original output lying over the given output. -/
theorem runs_recode_iff (f : Z → Z') (y : Z') :
    Runs q (recode f r) x h js y ↔ ∃ z, Runs q r x h js z ∧ f z = y := by
  induction js generalizing h with
  | nil =>
    simp only [runs_nil_iff, recode_apply]
    rcases r h with _ | (j | z) <;> simp
  | cons j js ih =>
    rw [runs_cons_iff, ih, recode_apply]
    simp only [runs_cons_iff]
    rcases r h with _ | (i | z) <;> simp [and_assoc, ← exists_and_left]

/-- A complete output map preserves each ordered execution. -/
theorem Runs.recode_output {z : Z} (run : Runs q r x h js z) (f : Z → Z') :
    Runs q (recode f r) x h js (f z) :=
  (runs_recode_iff f _).mpr ⟨z,run,rfl⟩

/-- An output conversion preserving validity preserves total correctness. -/
theorem Correct.recode_output (hc : Correct q valid r) (f : Z → Z')
    (ok : ∀ x z, valid x z → valid' x (f z)) : Correct q valid' (recode f r) := by
  intro x
  obtain ⟨js,z,run,hz⟩ := hc x
  exact ⟨js,f z,run.recode_output f,ok x z hz⟩

/-- Reflection on the image of the output map suffices for the converse. -/
theorem correct_recode_iff (f : Z → Z') (ok : ∀ x z, valid x z ↔ valid' x (f z)) :
    Correct q valid' (recode f r) ↔ Correct q valid r := by
  refine ⟨fun hc x => ?_, fun hc => hc.recode_output f fun x z => (ok x z).mp⟩
  obtain ⟨js,y,run,hy⟩ := hc x
  obtain ⟨z,old,rfl⟩ := (runs_recode_iff f y).mp run
  exact ⟨js,z,old,(ok x z).mpr hy⟩

/-- Worst cost is unchanged even for a partial or incorrect rule. -/
theorem worst_recode (q : ∀ j : J, U → A j) (f : Z → Z') (r : Rule A Z)
    (charge : List J → C) : worst q (recode f r) charge = worst q r charge := by
  apply le_antisymm
  · apply worst_le_iff.mpr
    intro x js y run
    obtain ⟨_,old,_⟩ := (runs_recode_iff f y).mp run
    exact old.le_worst charge
  · exact worst_le_iff.mpr fun _ _ _ run => (run.recode_output f).le_worst charge

/-- In particular the worst count is preserved for each individual rule. -/
theorem worstCount_recode (q : ∀ j : J, U → A j) (f : Z → Z') (r : Rule A Z) :
    worstCount q (recode f r) = worstCount q r :=
  worst_recode q f r (fun js => (js.length : ℕ∞))

/-- A map of complete valid answers bounds the new optimal cost. -/
theorem adaptive_le_of_recode (f : Z → Z') (ok : ∀ x z, valid x z → valid' x (f z))
    (charge : List J → C) : adaptive q valid' charge ≤ adaptive q valid charge :=
  le_adaptive fun r hc =>
    ((hc.recode_output f ok).adaptive_le charge).trans_eq (worst_recode q f r charge)

/-- Reversing a coordinate change restores the entire history function. -/
theorem recode_symm (e : Z ≃ Z') (r : Rule A Z) : recode e.symm (recode e r) = r :=
  (Equiv.arrowCongr (Equiv.refl (History A))
    (Equiv.optionCongr (Equiv.sumCongr (Equiv.refl J) e))).symm_apply_apply r

/-- A bijective output comparison identifies runs in both directions. -/
theorem runs_recode_equiv_iff (e : Z ≃ Z') (z : Z) :
    Runs q (recode e r) x h js (e z) ↔ Runs q r x h js z := by
  simp only [runs_recode_iff, e.injective.eq_iff, exists_eq_right]

/-- Whole-output coordinates preserve the optimum for every list cost. -/
theorem adaptive_eq_of_recode (e : Z ≃ Z') (ok : ∀ x z, valid x z ↔ valid' x (e z))
    (charge : List J → C) : adaptive q valid' charge = adaptive q valid charge := by
  refine le_antisymm (adaptive_le_of_recode e (fun x z => (ok x z).mp) charge)
    (adaptive_le_of_recode e.symm ?_ charge)
  intro x y hy
  exact (ok x _).mpr (by rwa [e.apply_symm_apply])

end SHIGURE.Query.Decision
