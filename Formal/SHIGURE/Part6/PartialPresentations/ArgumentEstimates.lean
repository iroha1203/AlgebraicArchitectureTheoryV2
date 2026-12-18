import Formal.SHIGURE.Part6.PartialPresentations.Readings

/-! # Strict evaluation of tuples of arguments (Construction 18.5)

## Implementation notes

Use the positions of a Part 1 assignment, so a repeated sort still has
distinct tests at each occurrence. Failure takes priority over uncertainty.
The known tuple, if any, is unique even for an empty argument list.
-/

namespace SHIGURE.Observation

universe u
variable {S : Type u} {X : S → Type u} {Γ : List S}

/-- An argument estimate for every typed position. -/
abbrev Estimates (X : S → Type u) (Γ : List S) :=
  ∀ {s}, Var Γ s → Estimate (X s)

namespace Estimates

variable (d : Estimates X Γ)

open Classical in
/-- Propagate undefinedness before testing whether all arguments are known. -/
noncomputable def collect : Estimate (Assignment X Γ) :=
  if ∃ s, ∃ i : Var Γ s, d i = .undefined then .undefined
  else if h : ∃ x : Assignment X Γ, ∀ {s} (i : Var Γ s), d i = .known (x i) then .known h.choose
  else .unknown

/-- Any definite failure makes the whole tuple undefined. -/
theorem undefined_iff : collect d = .undefined ↔ ∃ s, ∃ i : Var Γ s, d i = .undefined := by
  classical
  unfold collect
  split_ifs <;> simp_all

/-- A known tuple is exactly a family of known arguments. -/
theorem known_iff (x : Assignment X Γ) :
    collect d = .known x ↔ ∀ {s} (i : Var Γ s), d i = .known (x i) := by
  classical
  unfold collect
  split
  next bad =>
    obtain ⟨s, i, hi⟩ := bad
    exact iff_of_false (by simp) fun h => by cases hi.symm.trans (h i)
  next =>
    split
    next h =>
      constructor
      · intro hx
        cases Estimate.known.inj hx
        exact h.choose_spec
      · intro hx
        exact congrArg _ (Assignment.ext fun i =>
          Estimate.known.inj ((h.choose_spec i).symm.trans (hx i)))
    next h => exact iff_of_false (by simp) (fun hx => h ⟨x, hx⟩)

/-- Soundness for the argument graph follows componentwise. -/
theorem correct (p : ∀ {s}, Var Γ s → X s → Prop)
    (h : ∀ {s} (i : Var Γ s), (d i).Correct (p i)) :
    (collect d).Correct (fun x => ∀ {s} (i : Var Γ s), p i (x i)) := by
  constructor
  · intro x hx s i
    exact (h i).1 _ ((known_iff d x).mp hx i)
  · intro he x hx
    obtain ⟨s, i, hi⟩ := (undefined_iff d).mp he
    exact (h i).2 hi _ (hx i)

end Estimates
end SHIGURE.Observation
