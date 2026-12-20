import Formal.SHIGURE.Part6.IntegerAffineRepair.Plans.Tables
import Formal.SHIGURE.Part6.IntegerAffineRepair.Observations.Counterexamples

/-! # Actual integral counterexamples returned by the compiler

## Implementation notes

Theorem 21.25. From the computed failure branch, recover both inputs
in the same translate. Equality is proved at every original question,
including entries repeated in the query table. This rules out all
deterministic adaptive rules, regardless of cost.
-/

namespace SHIGURE.Correction.Effective.Data

open Matrix Smith Query Query.Decision Query.Enumeration LocalVisibility.Affine
universe j
variable {n p q k : ℕ} {J : Type j} [DecidableEq J] (P : Data ℤ n p q k) (O : Rows ℤ J n)

local notation "Q" => (fun j (v : P.F) => O.ask j (Subtype.val v))
local notation "δ" => (fun v : P.F => P.E.Decision (Subtype.val v))
local notation "ν" => (fun v : P.F => P.E.Valid (Subtype.val v))
variable (cols : List J) (all : ∀ j, j ∈ cols)

/-- Failure of the decision compiler returns two opposite solvability
tags on inputs with identical exact and residue observations. -/
theorem solveIntegerDecision_negative {v u}
    (h : P.solveIntegerDecision O cols all = .inl (v, u)) :
    (¬ ∃ r, Correct Q δ r) ∧ v ∈ P.F ∧ v + u ∈ P.F ∧
      (∀ j, O.ask j v = O.ask j (v + u)) ∧ P.E.Solvable v ∧ ¬ P.E.Solvable (v + u) := by
  letI := tableOrder cols all
  letI : DecidableEq J := LinearOrder.toDecidableEq
  obtain ⟨bad, pair⟩ := (outcome_negative _ _ _ _).mp h
  rw [P.integerDecisionPair_eq] at pair
  obtain ⟨hv, hu, same, sol, insol⟩ := P.decisionWitness_observe O cols.toFinset pair
  exact ⟨((P.integer_decision O).failure_iff all).mp bad, hv, hu,
    fun j => (O.observe_eq_iff _ _ _).mp same j (List.mem_toFinset.mpr (all j)), sol, insol⟩

/-- Failure of the concrete solver excludes even the possibility of
a common valid answer picked arbitrarily from each fiber. -/
theorem solveIntegerNumerical_negative {v u}
    (h : P.solveIntegerNumerical O cols all = .inl (v, u)) :
    (¬ ∃ r, Correct Q ν r) ∧ v ∈ P.F ∧ v + u ∈ P.F ∧
      (∀ j, O.ask j v = O.ask j (v + u)) ∧ P.E.Solvable v ∧
      ¬ ∃ z, P.E.Valid v z ∧ P.E.Valid (v + u) z := by
  letI := tableOrder cols all
  letI : DecidableEq J := LinearOrder.toDecidableEq
  obtain ⟨bad, pair⟩ := (outcome_negative _ _ _ _).mp h
  rw [P.integerNumericalPair_eq] at pair
  obtain ⟨hv, hu, same, sol, none⟩ := P.numericalWitness_observe O cols.toFinset pair
  exact ⟨((P.integer_numerical O).failure_iff all).mp bad, hv, hu,
    fun j => (O.observe_eq_iff _ _ _).mp same j (List.mem_toFinset.mpr (all j)), sol, none⟩

end SHIGURE.Correction.Effective.Data
