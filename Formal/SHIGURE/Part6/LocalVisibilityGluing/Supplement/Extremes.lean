import Formal.SHIGURE.Part6.LocalVisibilityGluing.Supplement.Examples
import Formal.SHIGURE.Part6.LocalVisibilityGluing.Supplement.Generated

/-! # Completion with no optional readings

Boundary cases for Theorem 20.25.

## Implementation notes

The same two patches and exhaustive tables are used twice. With identity
initial readings, both algorithms give zero cost. With constant initial
readings, there is a concrete obstacle even though the list of candidates
is empty and the Law accepts all local values.
-/

namespace SHIGURE.LocalVisibility.Supplement.Examples

open scoped NNRat

/-- With an empty list only the initial publication remains. -/
abbrev fixed (p : Publication shared) : Menu shared Empty where
  initial := p
  extra _ := sharedBit

/-- There are no unlisted readings. -/
theorem empty_cover (j : Empty) : j ∈ ([] : List Empty) := j.elim

/-- The full initial observation already meets both requirements. -/
theorem initially_sufficient : (fixed sharedBit).Sufficient eval ok ∅ := by
  rw [Menu.sufficient_empty_iff]
  exact ⟨fun _ => (visible_iff _ _).mpr (fun _ _ h => h),
    shared.faithful_of_injective _ _ (fun _ => Function.injective_id)⟩

/-- No bad pair or bad family appears in the complete enumeration. -/
theorem no_initial_failure : (fixed sharedBit).failures eval ok table = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  exact fun b _ => ((Menu.empty_iff_no_failure _ eval ok).mp initially_sufficient).false b

/-- The minimal and cheapest suggestions both spend zero on the empty set. -/
theorem empty_success (c : Empty → ℚ≥0) :
    ∃ a, (fixed sharedBit).solveTable eval ok table [] empty_cover c = .inl a ∧
      a.reduced = ∅ ∧ a.least = ∅ ∧ cost c a.reduced = 0 ∧ cost c a.least = 0 :=
  (fixed sharedBit).solveTable_empty eval ok table [] empty_cover c no_initial_failure

/-- Initial silence leaves an indistinguishable pair even at the full selection. -/
theorem initially_impossible : ¬ ∃ s, (fixed silent).Sufficient eval ok s :=
  (fixed silent).no_completion eval ok (.inl pair) (fun j => j.elim)

/-- The same tables with constant readings return an actual failure. -/
theorem empty_failure (c : Empty → ℚ≥0) :
    ∃ b, (fixed silent).solveTable eval ok table [] empty_cover c = .inr b :=
  ((fixed silent).solveTable_failure_iff eval ok table [] empty_cover c).mpr initially_impossible

/-- Generate the same addition from a shared instruction, including
the two local copies, without manually specifying the endpoint values. -/
abbrev instruction (_ : Unit) : Reading (fun _ : Bool => Bool) (fun _ : Unit => Bool) Bool :=
  .overlap () id

/-- The primitive instruction is also usable directly by the table algorithm.
It removes both the local and the matching failures. -/
theorem generated_success (c : Unit → ℚ≥0) :
    ∃ a, Menu.solveReadings silent instruction eval ok table [()] (fun _ => by simp) c = .inl a := by
  apply (Menu.solveReadings_success_iff silent instruction eval ok table [()] (fun _ => by simp) c).mpr
  refine ⟨{()}, ?_⟩
  rw [Menu.sufficient_iff_separates]
  intro b
  refine ⟨(), Finset.mem_singleton_self _, ?_⟩
  cases b with
  | inl p =>
    rcases p with ⟨i, ⟨⟨x, y⟩, _, h⟩⟩
    intro he
    apply h
    cases i
    · exact Option.some.inj (congrArg (fun z => z.2.1 () rfl) he)
    · exact Option.some.inj (congrArg (fun z => z.2.2 () rfl) he)
  | inr x =>
    exact ⟨(), fun he => x.property.2 (fun _ => Option.some.inj he)⟩

end SHIGURE.LocalVisibility.Supplement.Examples
