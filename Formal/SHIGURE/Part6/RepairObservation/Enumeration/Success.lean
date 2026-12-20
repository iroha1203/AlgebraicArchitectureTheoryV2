import Formal.SHIGURE.Part6.RepairObservation.Enumeration.Tree

/-! # Reading a certified finite answer

## Implementation notes

A result of the field-table search in Proposition 21.9(5) also decides
whether any finite sufficient set exists. The returned failure rows
distinguish this case from a procedure whose answer on every input is
failure. Both extraction lemmas retain the actual execution semantics.
-/

namespace SHIGURE.Query.Enumeration

open Decision

universe u v w z
variable {U : Type u} {J : Type v} {A : J → Type w} {Z : Type z}
variable [DecidableEq J]
variable {q : ∀ j, U → A j} {valid : U → Z → Prop} {ans : Result U A Z}

/-- API extracting successful execution, static optimality and exact cost. -/
theorem Certified.positive (c : Certified q valid ans) {js : List J} {r : Rule A Z}
    (e : ans = .inr (js, r)) :
    Correct q valid r ∧ js.Nodup ∧ Selects (observe q (js.toFinset : Set J)) valid ∧
      staticCount q valid = js.length ∧ worstCount q r = js.length ∧
        ∀ x, ∃ z, Runs q r x [] js z ∧
          execute r (fun j => q j x) [] js.length = some z ∧ valid x z := by
  subst ans
  exact c

/-- API extracting indistinguishability, disjointness and both impossibility claims. -/
theorem Certified.negative (c : Certified q valid ans) {x y : U}
    (e : ans = .inl (x, y)) :
    (∀ j, q j x = q j y) ∧ (¬ ∃ z, valid x z ∧ valid y z) ∧
      (¬ ∃ r, Correct q valid r) ∧ staticCount q valid = ⊤ := by
  subst ans
  exact c

/-- Proposition 21.9(5). Success detects precisely the existence of a
finite sufficient query set. -/
theorem Certified.success_iff (c : Certified q valid ans) :
    (∃ js r, ans = .inr (js, r)) ↔
      ∃ t : Finset J, Selects (observe q (t : Set J)) valid := by
  constructor
  · rintro ⟨js, r, e⟩
    exact ⟨js.toFinset, (c.positive e).2.2.1⟩
  · intro h
    cases ans with
    | inr p => exact ⟨p.1, p.2, rfl⟩
    | inl p =>
      obtain ⟨x, y⟩ := p
      exact (minCount_eq_top_iff.mp (c.negative rfl).2.2.2 h).elim

/-- Proposition 21.9(5). A counterexample is supplied exactly when no
correct rule exists, including unrestricted adaptive rules. -/
theorem Certified.failure_iff (c : Certified q valid ans) :
    (∃ x y, ans = .inl (x, y)) ↔ ¬ ∃ r, Correct q valid r := by
  constructor
  · rintro ⟨x, y, e⟩
    exact (c.negative e).2.2.1
  · intro h
    cases ans with
    | inl p => exact ⟨p.1, p.2, rfl⟩
    | inr p =>
      obtain ⟨js, r⟩ := p
      exact (h ⟨r, (c.positive rfl).1⟩).elim

variable [∀ j, DecidableEq (A j)] [∀ x, DecidablePred (valid x)]
  {cols : List J} {us : List U} {zs : List Z}

/-- API for evaluating the search when the first successful test is known. -/
theorem solve_of_first (columns : ∀ j, j ∈ cols) (rows : ∀ x, x ∈ us)
    (all : ∀ z, z ∈ zs) {js : List J} (ok : first q valid cols us zs = some js) :
    solve q valid columns rows all = .inr (js, procedure q valid us zs js) := by
  unfold solve
  split
  · rename_i h
    cases Option.some.inj (h.symm.trans ok)
    rfl
  · rename_i h
    exact (by rw [ok] at h; contradiction)

/-- API for evaluating the exhausted search on its explicit counterexample. -/
theorem solve_of_failure (columns : ∀ j, j ∈ cols) (rows : ∀ x, x ∈ us)
    (all : ∀ z, z ∈ zs) (no : first q valid cols us zs = none)
    {x : U} (bad : failure q valid us zs cols.toFinset = some x) :
    solve q valid columns rows all = .inl (x, refute q valid us cols.toFinset x) := by
  unfold solve
  split
  · rename_i h
    rw [no] at h
    contradiction
  · rename_i h
    have eq := Option.some.inj ((Option.some_get (full_failure columns rows all h)).trans bad)
    simp only [eq]

end SHIGURE.Query.Enumeration
