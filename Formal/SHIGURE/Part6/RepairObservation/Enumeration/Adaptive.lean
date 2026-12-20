import Formal.SHIGURE.Part6.RepairObservation.Enumeration.Application
import Formal.SHIGURE.Part6.RepairObservation.Enumeration.Success
import Formal.SHIGURE.Part6.RepairObservation.Linear.Static

/-! # Adaptive optimality of direct coordinate enumeration

## Implementation notes

The finite search itself only optimizes over fixed sets. For the
two output relations of Proposition 21.9(5), Theorems 21.4 and 21.6
then identify this number with the optimum over arbitrary adaptive
procedures, including repeated questions. We keep the value at infinity
when the algorithm returns a counterexample.
-/

namespace SHIGURE.Query.Enumeration

open Decision

universe u v w z
variable {U : Type u} {J : Type v} {A : J → Type w} {Z : Type z}

/-- Read the computed number of queries, with infinity for a failed search. -/
def count : Result U A Z → ℕ∞
  | .inl _ => ⊤
  | .inr (js, _) => js.length

/-- The computed count always agrees with the static minimum. -/
theorem Certified.count_eq [DecidableEq J] {q : ∀ j, U → A j} {valid : U → Z → Prop}
    {ans : Result U A Z} (c : Certified q valid ans) :
    count ans = staticCount q valid := by
  cases ans with
  | inl p => exact (c.negative (x := p.1) (y := p.2) rfl).2.2.2.symm
  | inr p => exact (c.positive (js := p.1) (r := p.2) rfl).2.2.2.1.symm

namespace Coordinates

variable {K : Type*} [Field K] [DecidableEq K] [DecidableEq J] {n d m l : ℕ}
  (M : Coordinates K J n d m l) {field : List K} {cols : List J}
  (scalars : ∀ a, a ∈ field) (columns : ∀ j, j ∈ cols)

include scalars in
omit [DecidableEq J] in
/-- Proposition 21.9(5). Detecting an empty input fiber from coordinates
requires only the field table, before using any available columns. -/
theorem status_empty_iff :
    M.status field = .empty ↔ IsEmpty M.family :=
  classify_empty_iff M.system Subtype.val (M.mem_inputs scalars) (vectors field d)

include scalars in
omit [DecidableEq J] in
/-- The second status detects precisely the remaining zero-query
preprocessing case of a nonempty, entirely insoluble input fiber. -/
theorem status_insoluble_iff :
    M.status field = .insoluble ↔
      Nonempty M.family ∧ ∀ v : M.family, ¬ M.system.Solvable v.val :=
  classify_insoluble_iff M.system Subtype.val (M.mem_inputs scalars) (mem_vectors scalars d)

include scalars in
omit [DecidableEq J] in
/-- The third status returns a base point exactly when the known input
equation and the correction equation are simultaneously soluble. -/
theorem status_base_iff :
    (∃ v, M.status field = .base v) ↔ ∃ v : M.family, M.system.Solvable v.val := by
  constructor
  · rintro ⟨v, e⟩
    exact ⟨v, classify_base M.system Subtype.val (mem_vectors scalars d) e⟩
  · rintro ⟨v, hv⟩
    cases e : M.status field with
    | empty => exact (((M.status_empty_iff scalars).mp e).false v).elim
    | insoluble => exact (((M.status_insoluble_iff scalars).mp e).2 v hv).elim
    | base x => exact ⟨x, rfl⟩

/-- Proposition 21.9(5). The computed decision count is the adaptive
optimum on the known fiber, including zero and infinity. -/
theorem decision_adaptive :
    count (M.decision scalars columns) =
      adaptiveCount M.oracle (fun v => M.system.Decision v.val) :=
  (M.decision_certified scalars columns).count_eq.trans
    (M.system.decision_staticCount M.questions (Correction.known M.L.mulVecLin M.s))

/-- Proposition 21.9(5). The computed numerical count is also the
adaptive optimum, even with many different valid corrections. -/
theorem numerical_adaptive :
    count (M.numerical scalars columns) =
      adaptiveCount M.oracle (fun v => M.system.Valid v.val) :=
  (M.numerical_certified scalars columns).count_eq.trans
    (M.system.numerical_staticCount M.questions (Correction.known M.L.mulVecLin M.s))

/-- The generated decision rule attains its reported count. No other
correct rule can have smaller worst-case execution length. -/
theorem decision_optimal {js : List J} {r : Rule (fun _ : J => K) Bool}
    (e : M.decision scalars columns = .inr (js, r)) :
    Correct M.oracle (fun v => M.system.Decision v.val) r ∧
      worstCount M.oracle r = js.length ∧
        ∀ r', Correct M.oracle (fun v => M.system.Decision v.val) r' →
          worstCount M.oracle r ≤ worstCount M.oracle r' := by
  obtain ⟨h, _, _, _, cost, _⟩ := (M.decision_certified scalars columns).positive e
  have opt := M.decision_adaptive scalars columns
  rw [e, count] at opt
  exact ⟨h, cost, fun _ h' => (cost.trans opt).le.trans h'.adaptiveCount_le⟩

/-- The generated numerical rule attains the same minimum as arbitrary
adaptive rules for the full output relation. -/
theorem numerical_optimal {js : List J} {r : Rule (fun _ : J => K) (Option (Fin d → K))}
    (e : M.numerical scalars columns = .inr (js, r)) :
    Correct M.oracle (fun v => M.system.Valid v.val) r ∧
      worstCount M.oracle r = js.length ∧
        ∀ r', Correct M.oracle (fun v => M.system.Valid v.val) r' →
          worstCount M.oracle r ≤ worstCount M.oracle r' := by
  obtain ⟨h, _, _, _, cost, _⟩ := (M.numerical_certified scalars columns).positive e
  have opt := M.numerical_adaptive scalars columns
  rw [e, count] at opt
  exact ⟨h, cost, fun _ h' => (cost.trans opt).le.trans h'.adaptiveCount_le⟩

end Coordinates
end SHIGURE.Query.Enumeration
