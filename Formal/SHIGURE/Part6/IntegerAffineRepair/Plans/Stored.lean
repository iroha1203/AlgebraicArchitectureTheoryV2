import Formal.SHIGURE.Part6.IntegerAffineRepair.Plans.Columns
import Formal.SHIGURE.Part6.RepairObservation.Effective.Witness
import Formal.SHIGURE.Part6.RepairObservation.Effective.Output

/-! # Integer tests on the stored coordinates

Theorem 21.25, decision and numerical recovery on a generated lattice.

## Implementation notes

The schedule search needs only the existence of the reference solution.
It uses the original option tag, leaving its coordinates unevaluated.
When the search fails, the two routines below store those coordinates
to recover the reference input. The same choice of free parameters and
the same order of tests give the exact pair from the general procedure.
The decoder uses stored coordinates for the representative, since
evaluating the correction equation reads that representative repeatedly.
-/

namespace SHIGURE.Correction.Effective.Data

open Matrix Smith
universe j
variable {n p q k : ℕ} {J : Type j} [LinearOrder J]
variable (P : Data ℤ n p q k) (O : Rows ℤ J n) (S : Finset J)

/-- Scan for the first direction with nonzero obstruction in the cokernel. -/
def decisionColumn : Option (Fin n → ℤ) :=
  P.scanColumns O S ((LinearMap.range P.E.D).comap P.E.B)
    (fun u => (integerForm P.D).decideImage (P.B *ᵥ u))

/-- This is the direction used by the general decision test. -/
theorem decisionColumn_eq :
    P.decisionColumn O S = P.decisionFailure integerStrategy O S :=
  P.scanColumns_eq O S ((LinearMap.range P.E.D).comap P.E.B)
    (fun u => (integerForm P.D).decideImage (P.B *ᵥ u))

/-- Scan for the first direction changing the right hand side. -/
def numericalColumn : Option (Fin n → ℤ) :=
  P.scanColumns O S (LinearMap.ker P.E.B)
    (fun u => inferInstanceAs (Decidable (P.B *ᵥ u = 0)))

/-- This is the direction used by the general numerical test. -/
theorem numericalColumn_eq :
    P.numericalColumn O S = P.numericalFailure integerStrategy O S :=
  P.scanColumns_eq O S (LinearMap.ker P.E.B)
    (fun u => inferInstanceAs (Decidable (P.B *ᵥ u = 0)))

/-- Recover a representative for the lifted replies, then solve at that point. -/
def integerOutput (y : J → ℤ) : Option (Fin p → ℤ) :=
  ((solveStored (P.system O S) (P.values O S y)).map P.input).bind (P.correct integerStrategy)

/-- Storage preserves the complete answer, including failure on inconsistent replies. -/
theorem integerOutput_eq (y : J → ℤ) :
    P.integerOutput O S y = P.output integerStrategy O S y := by
  rw [integerOutput, solveStored_eq]
  rfl

/-- Produce the reference input and a displacement reversing its decision. -/
def integerDecisionPair : Option ((Fin n → ℤ) × (Fin n → ℤ)) :=
  ((solveStored P.joint (P.target P.v₀)).map P.restore).bind fun a =>
    (P.decisionColumn O S).map (fun u => (a.1, u))

/-- Both points agree with the original decision counterexample. -/
theorem integerDecisionPair_eq :
    P.integerDecisionPair O S = P.decisionWitness integerStrategy O S := by
  rw [integerDecisionPair, solveStored_eq, decisionColumn_eq]
  rfl

/-- Produce the reference input and a displacement excluding a common answer. -/
def integerNumericalPair : Option ((Fin n → ℤ) × (Fin n → ℤ)) :=
  ((solveStored P.joint (P.target P.v₀)).map P.restore).bind fun a =>
    (P.numericalColumn O S).map (fun u => (a.1, u))

/-- Both points agree with the original numerical counterexample. -/
theorem integerNumericalPair_eq :
    P.integerNumericalPair O S = P.numericalWitness integerStrategy O S := by
  rw [integerNumericalPair, solveStored_eq, numericalColumn_eq]
  rfl

end SHIGURE.Correction.Effective.Data
