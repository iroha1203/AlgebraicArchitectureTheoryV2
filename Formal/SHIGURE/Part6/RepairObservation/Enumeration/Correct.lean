import Formal.SHIGURE.Part6.RepairObservation.Enumeration.Algorithm

/-! # Correctness of finite enumeration

## Implementation notes

The two alternatives of Proposition 21.9(5) carry computational content.
On success the rule runs through precisely the listed questions and a
budgeted evaluation with the resulting length computes its output. On
failure the returned function constructs a counterexample using only
the rejected answer and the finite table.
-/

namespace SHIGURE.Query.Enumeration

open Decision

universe u v w z
variable {U : Type u} {J : Type v} {A : J → Type w} {Z : Type z}
variable [DecidableEq J] [∀ j, DecidableEq (A j)]
variable {q : ∀ j, U → A j} {valid : U → Z → Prop} [∀ x, DecidablePred (valid x)]
variable {cols : List J} {us : List U} {zs : List Z} {js : List J}
variable {columns : ∀ j, j ∈ cols} {rows : ∀ x, x ∈ us} {all : ∀ z, z ∈ zs}
variable {x : U} {f : Z → Option U} {r : Rule A Z}

/-- The success branch returns exactly the first schedule and its decoder. -/
theorem solve_inr (e : solve q valid columns rows all = .inr (js, r)) :
    first q valid cols us zs = some js ∧ r = procedure q valid us zs js := by
  unfold solve at e
  split at e
  · cases e
    exact ⟨by assumption, rfl⟩
  · contradiction

/-- The failure branch uses a row from the test on the full set. -/
theorem solve_inl (e : solve q valid columns rows all = .inl (x, f)) :
    failure q valid us zs cols.toFinset = some x ∧ f = refute q valid us cols.toFinset x := by
  unfold solve at e
  split at e
  · contradiction
  · cases e
    exact ⟨(Option.some_get _).symm, rfl⟩

/-- Proposition 21.9(5). On failure there is no correct procedure, and
the output exhibits indistinguishable counterexamples for all answers. -/
theorem solve_negative (e : solve q valid columns rows all = .inl (x, f)) :
    (¬ ∃ r, Correct q valid r) ∧
      ∀ z, ∃ y, f z = some y ∧ (∀ j, q j x = q j y) ∧ ¬ valid y z := by
  obtain ⟨fail, rfl⟩ := solve_inl e
  refine ⟨no_correct columns rows all fail, fun z => ?_⟩
  obtain ⟨y, out, eq, bad⟩ := failure_refutes rows all fail z
  exact ⟨y, out, fun j => observe_eq_iff.mp eq j (List.mem_toFinset.mpr (columns j)), bad⟩

/-- Proposition 21.9(5). On success, every input follows the selected
schedule to completion and the executable interpreter computes a valid answer. -/
theorem solve_runs (e : solve q valid columns rows all = .inr (js, r)) (x : U) :
    ∃ z, Runs q r x [] js z ∧ execute r (fun j => q j x) [] js.length = some z ∧
      valid x z := by
  obtain ⟨pass, rfl⟩ := solve_inr e
  exact procedure_runs rows all (first_some columns rows all pass).2.1 x

/-- Proposition 21.9(5). The rule is correct and uses a minimum sufficient set. -/
theorem solve_positive (e : solve q valid columns rows all = .inr (js, r)) :
    Correct q valid r ∧ js.Nodup ∧ Selects (observe q (js.toFinset : Set J)) valid ∧
      ∀ t : Finset J, Selects (observe q (t : Set J)) valid → js.length ≤ t.card := by
  refine ⟨fun x => ?_, first_some columns rows all (solve_inr e).1⟩
  obtain ⟨z, run, _, hz⟩ := solve_runs e x
  exact ⟨js, z, run, hz⟩

/-- Proposition 21.9(5). The negative result exactly detects impossibility,
even when procedures may choose questions after receiving earlier replies. -/
theorem solve_failure_iff (q : ∀ j, U → A j) (valid : U → Z → Prop)
    [∀ x, DecidablePred (valid x)] (columns : ∀ j, j ∈ cols) (rows : ∀ x, x ∈ us)
    (all : ∀ z, z ∈ zs) :
    (∃ x f, solve q valid columns rows all = .inl (x, f)) ↔ ¬ ∃ r, Correct q valid r := by
  constructor
  · rintro ⟨x, f, e⟩
    exact (solve_negative e).1
  · intro bad
    cases e : solve q valid columns rows all with
    | inl p => exact ⟨p.1, p.2, rfl⟩
    | inr p => exact (bad ⟨p.2, (solve_positive e).1⟩).elim

end SHIGURE.Query.Enumeration
