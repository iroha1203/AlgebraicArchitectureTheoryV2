import Formal.SHIGURE.Part6.IntegerAffineRepair.Plans.Decoders
import Formal.SHIGURE.Part6.RepairObservation.Plans.Counterexample
import Formal.SHIGURE.Part6.RepairObservation.Plans.Outcome
import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Elimination

/-! # Executable integral plans or an indistinguishable pair

## Implementation notes

Theorem 21.25. An explicit question table supplies all candidates,
including any duplicate labels. Elimination uses the first appearance
of a name to order the selected equations. If the search fails, the
all-column scan produces a soluble point and a hidden displacement.
-/

namespace SHIGURE.Correction.Effective.Data

open Matrix Smith Query Query.Decision Query.Enumeration LocalVisibility.Affine
universe j
variable {n p q k : ℕ} {J : Type j} [DecidableEq J] (P : Data ℤ n p q k) (O : Rows ℤ J n)

local notation "Q" => (fun j (v : P.F) => O.ask j (Subtype.val v))
local notation "δ" => (fun v : P.F => P.E.Decision (Subtype.val v))
local notation "ν" => (fun v : P.F => P.E.Valid (Subtype.val v))
variable (cols : List J) (all : ∀ j, j ∈ cols)

/-- Compile a Boolean program or return a pair refuting sufficiency. -/
def solveIntegerDecision (all : ∀ j, j ∈ cols) :
    ((Fin n → ℤ) × (Fin n → ℤ)) ⊕ (List J × Rule O.Answer Bool) :=
  letI := tableOrder cols all
  letI : DecidableEq J := LinearOrder.toDecidableEq
  outcome (generate (P.integerDecision O) cols)
    (fun _ => P.integerDecisionPair O cols.toFinset) fun h => by
      have hd := (P.integer_decision O).failure all h
      rw [P.integerDecision_eq] at hd
      rw [P.integerDecisionPair_eq]
      obtain ⟨v, u, e, _⟩ := P.rejected_decision integerStrategy O O.liftAnswer cols hd
      exact ⟨v, u, e⟩

/-- Compile an integral correction program or return a pair having
no common output. The two inputs are the point and its translate. -/
def solveIntegerNumerical (all : ∀ j, j ∈ cols) :
    ((Fin n → ℤ) × (Fin n → ℤ)) ⊕ (List J × Rule O.Answer (Option (Fin p → ℤ))) :=
  letI := tableOrder cols all
  letI : DecidableEq J := LinearOrder.toDecidableEq
  outcome (generate (P.integerNumerical O) cols)
    (fun _ => P.integerNumericalPair O cols.toFinset) fun h => by
      have hd := (P.integer_numerical O).failure all h
      rw [P.integerNumerical_eq] at hd
      rw [P.integerNumericalPair_eq]
      obtain ⟨v, u, e, _⟩ := P.rejected_numerical integerStrategy O O.liftAnswer cols hd
      exact ⟨v, u, e⟩

/-- The executed decision on a positive search result is the
solvability tag of the original equation at every actual input. -/
theorem solveIntegerDecision_runs {js r}
    (h : P.solveIntegerDecision O cols all = .inr (js, r)) (v : P.F) :
    ∃ z, Runs Q r v [] js z ∧ execute r (fun j => O.ask j v.val) [] js.length = some z ∧
      (z = true ↔ P.E.Solvable v.val) := by
  letI := tableOrder cols all
  letI : DecidableEq J := LinearOrder.toDecidableEq
  exact (P.integer_decision O).runs ((outcome_positive _ _ _ _).mp h) v

/-- Every numerical run returns an actual integer correction for the
unknown input or reports correctly that this input has no correction. -/
theorem solveIntegerNumerical_runs {js r}
    (h : P.solveIntegerNumerical O cols all = .inr (js, r)) (v : P.F) :
    ∃ z, Runs Q r v [] js z ∧ execute r (fun j => O.ask j v.val) [] js.length = some z ∧
      P.E.Valid v.val z := by
  letI := tableOrder cols all
  letI : DecidableEq J := LinearOrder.toDecidableEq
  exact (P.integer_numerical O).runs ((outcome_positive _ _ _ _).mp h) v

end SHIGURE.Correction.Effective.Data
