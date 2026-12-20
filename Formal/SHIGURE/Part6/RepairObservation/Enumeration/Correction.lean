import Formal.SHIGURE.Part6.RepairObservation.Linear.Fiber
import Formal.SHIGURE.Part6.RepairObservation.Enumeration.Vectors

/-! # Deciding validity from a table of correction vectors

## Implementation notes

In Proposition 21.9(5) solvability on a fixed input can be tested by
running through all correction vectors. The list search also supplies
one actual output. Decidable predicates for both output relations are
built locally from this computation and a coverage proof. This allows
the same relations to be used in the abstract linear theorems and in
the executable table algorithm.
-/

namespace SHIGURE.Query.Enumeration

variable {R V H Y U : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup H] [Module R H] [AddCommGroup Y] [Module R Y] [DecidableEq Y]
  (E : Correction R V H Y)

/-- Proposition 21.9(5). Try every correction in the supplied table. -/
def correction (hs : List H) (v : V) : Option H :=
  hs.find? fun h => decide (E.D h = E.rhs v)

variable {hs : List H} (cover : ∀ h, h ∈ hs)

/-- A returned vector solves the original affine equation. -/
theorem correction_some {v : V} {h : H} (e : correction E hs v = some h) :
    E.D h = E.rhs v := by
  rw [correction] at e
  have ok := List.find?_some e
  exact of_decide_eq_true ok

include cover

/-- The exceptional output is returned precisely for insoluble inputs. -/
theorem correction_none_iff (v : V) : correction E hs v = none ↔ ¬ E.Solvable v := by
  rw [correction, List.find?_eq_none, Correction.Solvable, not_exists]
  simp only [decide_eq_true_eq]
  exact ⟨fun h a => h a (cover a), fun h a _ => h a⟩

/-- Proposition 21.9(5). This particular output always satisfies (21.4). -/
theorem correction_valid (v : V) : E.Valid v (correction E hs v) := by
  cases e : correction E hs v with
  | none => exact (correction_none_iff E cover v).mp e
  | some h => exact correction_some E e

/-- Solvability is read directly from the returned tag. -/
theorem correction_isSome (v : V) : (correction E hs v).isSome = true ↔ E.Solvable v :=
  E.decision_of_valid (correction_valid E cover v)

/-- A decision procedure for solvability by finite search. -/
def solvableTest (v : V) : Decidable (E.Solvable v) :=
  decidable_of_iff ((correction E hs v).isSome = true) (correction_isSome E cover v)

/-- Proposition 21.9(5). Test the Boolean answer on every input row. -/
def decisionTest (input : U → V) (x : U) : DecidablePred (E.Decision (input x)) :=
  letI := solvableTest E cover (input x)
  fun z => inferInstanceAs (Decidable (z = true ↔ E.Solvable (input x)))

/-- Proposition 21.9(5). Test both concrete corrections and the exceptional
output on every input row. -/
def numericalTest (input : U → V) (x : U) : DecidablePred (E.Valid (input x)) :=
  letI := solvableTest E cover (input x)
  fun z => match z with
    | none => inferInstanceAs (Decidable (¬ E.Solvable (input x)))
    | some h => inferInstanceAs (Decidable (E.D h = E.rhs (input x)))

omit cover

/-- Exactly the two possible decision outputs. -/
def decisions : List Bool := [false, true]

/-- Both truth values are represented in the decision table. -/
theorem mem_decisions (z : Bool) : z ∈ decisions := by cases z <;> decide

end SHIGURE.Query.Enumeration
