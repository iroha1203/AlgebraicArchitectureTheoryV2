import Formal.SHIGURE.Part6.RepairObservation.Enumeration.Tree

/-! # Finite planning for the two outputs of a correction system

## Implementation notes

In Proposition 21.9(5) a decision is obtained from solvability. A numerical
answer, including failure, must lie in the intersection of the lists for
all rows with the same observations. Here both algorithms use the finite
solvability test, and at each input the first solution of the given
affine equation supplies the particular answer used to extract a pair
when the search fails.
-/

namespace SHIGURE.Query.Enumeration

open Decision

variable {R V H Y U J : Type*} {A : J → Type*}
  [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup H] [Module R H]
  [AddCommGroup Y] [Module R Y] [DecidableEq Y] [∀ j, DecidableEq (A j)]
  (E : Correction R V H Y) (input : U → V) (q : ∀ j, U → A j)
  {cols : List J} {us : List U} {hs : List H}

/-- Proposition 21.9(5). Use both truth values to test one query set. -/
def decisionFailure (us : List U) (cover : ∀ h, h ∈ hs) (t : Finset J) : Option U :=
  letI := decisionTest E cover input
  failure q (fun x => E.Decision (input x)) us decisions t

/-- Proposition 21.9(5). Test with the full correction table plus failure. -/
def numericalFailure (us : List U) (cover : ∀ h, h ∈ hs) (t : Finset J) : Option U :=
  letI := numericalTest E cover input
  failure q (fun x => E.Valid (input x)) us (withFailure hs) t

/-- Passing the first test is equivalent to constancy of feasibility
on every observation fiber. -/
theorem decisionFailure_iff (rows : ∀ x, x ∈ us) (cover : ∀ h, h ∈ hs) (t : Finset J) :
    decisionFailure E input q us cover t = none ↔
      Sufficient (observe q (t : Set J)) (fun x => E.Solvable (input x)) := by
  letI := decisionTest E cover input
  exact (failure_none_iff rows mem_decisions).trans (E.decision_iff input _)

/-- Passing the numerical test is equivalent to nonempty intersection
on every observation fiber, with failure as an ordinary output. -/
theorem numericalFailure_iff (rows : ∀ x, x ∈ us) (cover : ∀ h, h ∈ hs) (t : Finset J) :
    numericalFailure E input q us cover t = none ↔
      ∀ x, ∃ z, ∀ y, observe q (t : Set J) x = observe q t y → E.Valid (input y) z := by
  letI := numericalTest E cover input
  rw [numericalFailure, failure_none_iff rows (mem_withFailure cover), selects_iff_common]

variable [DecidableEq J]

/-- Proposition 21.9(5). Generate a minimum decision plan or a pair
on which no decision procedure can succeed. -/
def decisionPlan (columns : ∀ j, j ∈ cols) (rows : ∀ x, x ∈ us) (cover : ∀ h, h ∈ hs) :
    Result U A Bool :=
  letI := decisionTest E cover input
  planFor q (fun x => E.Decision (input x)) columns rows mem_decisions
    (fun x => (correction E hs (input x)).isSome) false (classify E input us hs)

/-- Proposition 21.9(5). Generate a minimum numerical plan or a pair
on which no output can be shared. -/
def numericalPlan (columns : ∀ j, j ∈ cols) (rows : ∀ x, x ∈ us) (cover : ∀ h, h ∈ hs) :
    Result U A (Option H) :=
  letI := numericalTest E cover input
  planFor q (fun x => E.Valid (input x)) columns rows (mem_withFailure cover)
    (fun x => correction E hs (input x)) none (classify E input us hs)
/-- Both branches of the decision algorithm, including the actual rule
and the cost on the full family of inputs. -/
theorem decisionPlan_certified (columns : ∀ j, j ∈ cols) (rows : ∀ x, x ∈ us)
    (cover : ∀ h, h ∈ hs) :
    Certified q (fun x => E.Decision (input x)) (decisionPlan E input q columns rows cover) := by
  letI := decisionTest E cover input
  apply planFor_certified
  · exact (classify_empty_iff E input rows hs).mp
  · exact fun e x => (E.decide_false _).mpr
      (((classify_insoluble_iff E input rows cover).mp e).2 x)
  · intro x y z hx hy
    exact (correction_isSome E cover _).trans (hx.symm.trans hy)

/-- Both branches of the numerical algorithm. If two rows share an answer,
the computed correction on the first row also works on the second. -/
theorem numericalPlan_certified (columns : ∀ j, j ∈ cols) (rows : ∀ x, x ∈ us)
    (cover : ∀ h, h ∈ hs) :
    Certified q (fun x => E.Valid (input x)) (numericalPlan E input q columns rows cover) := by
  letI := numericalTest E cover input
  apply planFor_certified
  · exact (classify_empty_iff E input rows hs).mp
  · exact fun e x => (E.valid_none _).mpr
      (((classify_insoluble_iff E input rows cover).mp e).2 x)
  · intro x y z hx hy
    by_cases ok : E.Solvable (input x)
    · exact (E.valid_congr (E.rhs_eq_of_valid ok hx hy) _).mp (correction_valid E cover _)
    · rw [(correction_none_iff E cover _).mpr ok]
      exact (E.valid_none _).mpr fun h =>
        ok ((E.decision_of_valid hx).mp ((E.decision_of_valid hy).mpr h))

/-- The degenerate cases are handled before any subset search. -/
theorem plans_zero (columns : ∀ j, j ∈ cols) (rows : ∀ x, x ∈ us)
    (cover : ∀ h, h ∈ hs) (bad : ∀ x, ¬ E.Solvable (input x)) :
    decisionPlan E input q columns rows cover = .inr ([], stop false) ∧
      numericalPlan E input q columns rows cover = .inr ([], stop none) := by
  unfold decisionPlan numericalPlan
  cases e : classify E input us hs with
  | empty | insoluble => exact ⟨rfl, rfl⟩
  | base x => exact (bad x (classify_base E input cover e)).elim

end SHIGURE.Query.Enumeration
