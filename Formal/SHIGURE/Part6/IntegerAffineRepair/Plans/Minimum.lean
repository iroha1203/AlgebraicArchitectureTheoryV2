import Formal.SHIGURE.Part6.IntegerAffineRepair.Plans.Tables
import Formal.SHIGURE.Part6.RepairObservation.Enumeration.Cost
import Formal.SHIGURE.Part6.RepairObservation.Linear.Static

/-! # Minimum numbers of integral observations

## Implementation notes

Theorem 21.23 with unit prices. The compiler minimizes cardinality. In
the soluble case the adaptive lower bound uses a transcript starting at
a feasible point. An empty list is optimal in the uniformly infeasible
case. Arbitrary prices are handled separately by the cost theorem.
-/

namespace SHIGURE.Correction.Effective.Data

open Matrix Smith Query Query.Decision Query.Enumeration LocalVisibility.Affine
universe j
variable {n p q k : ℕ} {J : Type j} [DecidableEq J] (P : Data ℤ n p q k) (O : Rows ℤ J n)

local notation "Q" => (fun j (v : P.F) => O.ask j (Subtype.val v))
local notation "δ" => (fun v : P.F => P.E.Decision (Subtype.val v))
local notation "ν" => (fun v : P.F => P.E.Valid (Subtype.val v))
variable (cols : List J) (all : ∀ j, j ∈ cols)

/-- The compiled decision program attains the adaptive optimum and
its schedule contains no repeated observation. -/
theorem solveIntegerDecision_optimal {js r}
    (h : P.solveIntegerDecision O cols all = .inr (js, r)) :
    js.Nodup ∧ Correct Q δ r ∧ worstCount Q r = js.length ∧
      worstCount Q r = adaptiveCount Q δ := by
  letI := tableOrder cols all
  letI : DecidableEq J := LinearOrder.toDecidableEq
  have d := P.integer_decision O
  have g : generate (P.integerDecision O) cols = some (js, r) :=
    (outcome_positive _ _ _ _).mp h
  exact ⟨(d.minimum all g).1, d.correct g, d.worst_eq all g,
    (d.optimal all g (P.E.decision_staticCount (fun j => (O.ask j).toIntLinearMap)
      P.integral.shape)).1⟩

/-- The numerical program minimizes the number of observations even
among adaptive rules free to choose different solutions at each input. -/
theorem solveIntegerNumerical_optimal {js r}
    (h : P.solveIntegerNumerical O cols all = .inr (js, r)) :
    js.Nodup ∧ Correct Q ν r ∧ worstCount Q r = js.length ∧
      worstCount Q r = adaptiveCount Q ν := by
  letI := tableOrder cols all
  letI : DecidableEq J := LinearOrder.toDecidableEq
  have d := P.integer_numerical O
  have g : generate (P.integerNumerical O) cols = some (js, r) :=
    (outcome_positive _ _ _ _).mp h
  exact ⟨(d.minimum all g).1, d.correct g, d.worst_eq all g,
    (d.optimal all g (P.E.numerical_staticCount (fun j => (O.ask j).toIntLinearMap)
      P.integral.shape)).1⟩

end SHIGURE.Correction.Effective.Data
