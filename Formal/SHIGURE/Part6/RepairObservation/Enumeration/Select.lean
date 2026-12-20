import Formal.SHIGURE.Part6.RepairObservation.Enumeration.Test

/-! # Decoding a representative and a shared output

## Implementation notes

The finite-field variant of Proposition 21.9 first matches a recorded
history to the table. Having found a representative, the algorithm
computes the common intersection for all matching inputs and reads
its first member. The generated rule never receives an input vector,
only replies to its specified questions.
-/

namespace SHIGURE.Query.Enumeration

open Decision

universe u v w z
variable {U : Type u} {J : Type v} {A : J → Type w} {Z : Type z}
variable [DecidableEq J] [∀ j, DecidableEq (A j)]

/-- Proposition 21.9(5). Find a representative using replies alone. -/
def representative (q : ∀ j, U → A j) (us : List U) (js : List J) (h : History A) :
    Option U :=
  us.find? fun x => decide (record q x js = h)

/-- Proposition 21.9(5). Compute the common answer and the representative
from which the fiber was obtained. -/
def response (q : ∀ j, U → A j) (valid : U → Z → Prop) [∀ x, DecidablePred (valid x)]
    (us : List U) (zs : List Z) (js : List J) (h : History A) : Option (U × Z) :=
  (representative q us js h).bind fun y =>
    (shared valid zs (fiber q us js.toFinset y)).head?.map (fun z => (y, z))

/-- The actual finite rule uses the fixed schedule and the selected output. -/
def procedure (q : ∀ j, U → A j) (valid : U → Z → Prop) [∀ x, DecidablePred (valid x)]
    (us : List U) (zs : List Z) (js : List J) : Rule A Z :=
  plan js (fun h => (response q valid us zs js h).map Prod.snd)

variable {q : ∀ j, U → A j} {valid : U → Z → Prop} [∀ x, DecidablePred (valid x)]
variable {us : List U} {zs : List Z} {js : List J}

/-- A realized history always yields an actual matching table input. -/
theorem representative_record (q : ∀ j, U → A j) (rows : ∀ x, x ∈ us) (js : List J)
    (x : U) : ∃ y, representative q us js (record q x js) = some y ∧
      observe q (js.toFinset : Set J) y = observe q js.toFinset x := by
  rw [representative]
  cases e : us.find? (fun y => decide (record q y js = record q x js)) with
  | none => exact ((List.find?_eq_none.mp e x (rows x)) (decide_eq_true rfl)).elim
  | some y =>
    have eq : record q y js = record q x js := by
      have ey := List.find?_some e
      exact of_decide_eq_true ey
    exact ⟨y, rfl, observe_eq_iff.mpr fun j hj => record_eq_iff.mp eq j
      (List.mem_toFinset.mp hj)⟩

/-- Proposition 21.9(5). The computed output works simultaneously at
all inputs having the original observation. -/
theorem response_record (rows : ∀ x, x ∈ us) (all : ∀ z, z ∈ zs)
    (sel : Selects (observe q (js.toFinset : Set J)) valid) (x : U) :
    ∃ y z, response q valid us zs js (record q x js) = some (y, z) ∧
      observe q (js.toFinset : Set J) y = observe q js.toFinset x ∧
      ∀ u, observe q (js.toFinset : Set J) x = observe q js.toFinset u → valid u z := by
  obtain ⟨y, hy, eq⟩ := representative_record q rows js x
  have h : shared valid zs (fiber q us js.toFinset y) ≠ [] := by
    intro nil
    exact (shared_fiber_empty_iff valid rows all).mp nil ((selects_iff_common _ _).mp sel y)
  rw [response, hy, Option.bind_some]
  cases e : shared valid zs (fiber q us js.toFinset y) with
  | nil => exact (h e).elim
  | cons z tail =>
    have mem : z ∈ shared valid zs (fiber q us js.toFinset y) := e.symm ▸ List.mem_cons_self
    exact ⟨y, z, rfl, eq,
      fun u eu => (mem_shared valid all).mp mem u ((mem_fiber rows).mpr (eq.trans eu))⟩

/-- The rule terminates after exactly the selected list on every input.
A budget equal to that length gives the same valid answer. -/
theorem procedure_runs (rows : ∀ x, x ∈ us) (all : ∀ z, z ∈ zs)
    (sel : Selects (observe q (js.toFinset : Set J)) valid) (x : U) :
    ∃ z, Runs q (procedure q valid us zs js) x [] js z ∧
      execute (procedure q valid us zs js) (fun j => q j x) [] js.length = some z ∧
      valid x z := by
  obtain ⟨y, z, out, _, hz⟩ := response_record rows all sel x
  have run : Runs q (procedure q valid us zs js) x [] js z := by
    apply runs_plan
    rw [out]
    rfl
  exact ⟨z, run, run.execute_eq le_rfl, hz x rfl⟩

end SHIGURE.Query.Enumeration
