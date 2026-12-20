import Formal.SHIGURE.Part6.IntegerAffineRepair.Affine.Comparison
import Formal.SHIGURE.Part6.IntegerAffineRepair.Plans.Stored
import Formal.SHIGURE.Part6.RepairObservation.Plans.Decoders

/-! # Decoding mixed integer and residue histories

## Implementation notes

Theorems 21.23 and 21.25. The actual answer at each index is in the
additive group of that question. Lifting such a reply puts it on the
right hand side of a Smith system. At a zero modulus the lift retains
the original signed value. No unknown input is passed to either decoder.
-/

namespace SHIGURE.Correction.Effective.Data

open Matrix Smith Query Query.Decision Query.Enumeration
universe j
variable {n p q k : ℕ} {J : Type j} [LinearOrder J] (P : Data ℤ n p q k) (O : Rows ℤ J n)

local notation "Q" => (fun j (v : P.F) => O.ask j (Subtype.val v))
local notation "δ" => (fun v : P.F => P.E.Decision (Subtype.val v))
local notation "ν" => (fun v : P.F => P.E.Valid (Subtype.val v))

/-- A mixed schedule either fails the decision test or returns a
Boolean decoder on actual histories. -/
def integerDecision : Decoder O.Answer Bool :=
  fromScan (P.anchor integerStrategy) false (P.decisionColumn O)
    fun S h => (P.integerOutput O S (replies O.liftAnswer h)).isSome

/-- The schedule and Boolean answers are unchanged by storing the coordinates. -/
theorem integerDecision_eq :
    P.integerDecision O = P.decisionDecoder integerStrategy O O.liftAnswer := by
  simp only [integerDecision, funext (P.decisionColumn_eq O), integerOutput_eq]
  rfl

/-- The numerical variant returns a concrete integral vector when
solvable, and a failure answer when no solution exists. -/
def integerNumerical : Decoder O.Answer (Option (Fin p → ℤ)) :=
  fromScan (P.anchor integerStrategy) none (P.numericalColumn O)
    fun S h => P.integerOutput O S (replies O.liftAnswer h)

/-- The schedule and all numerical answers are unchanged by storage. -/
theorem integerNumerical_eq :
    P.integerNumerical O = P.numericalDecoder integerStrategy O O.liftAnswer := by
  simp only [integerNumerical, funext (P.numericalColumn_eq O), integerOutput_eq]
  rfl

/-- The decision algorithm accepts exactly the sufficient selections
and evaluates the decision correctly, including on a uniformly
insoluble input family. -/
theorem integer_decision : Decodes Q δ (P.integerDecision O) := by
  rw [integerDecision_eq]
  apply P.decodes_decision integerStrategy O O.liftAnswer Q
    (fun j v => (O.ask_eq_iff j v.val _).mp rfl)
  intro h s
  rw [P.decisionFailure_iff_selects O s h]
  exact Iff.rfl

/-- The same equivalence for the stronger output requirement. A
positive numerical answer is valid at the actual input. -/
theorem integer_numerical : Decodes Q ν (P.integerNumerical O) := by
  rw [integerNumerical_eq]
  apply P.decodes_numerical integerStrategy O O.liftAnswer Q
    (fun j v => (O.ask_eq_iff j v.val _).mp rfl)
  intro h s
  rw [P.numericalFailure_iff_selects O s h]
  exact Iff.rfl

end SHIGURE.Correction.Effective.Data
