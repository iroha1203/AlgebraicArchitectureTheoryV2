import Formal.SHIGURE.Part6.IntegerAffineRepair.Observations.Hidden
import Formal.SHIGURE.Part6.RepairObservation.Effective.Decision
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.IntegerForm

/-! # Deciding the integral kernel conditions on actual readings

Equation (21.15), Theorems 21.23 and 21.25.

## Implementation notes

The projected generator matrix is computed from the selected question
rows and moduli by Lemma 21.24. Identifying its range before applying B
also covers redundant and zero columns in the input presentation.
-/

namespace SHIGURE.Correction.Effective.Data

open Smith
universe j
variable {J : Type j} [LinearOrder J] {n p q k : ℕ}
variable (P : Data ℤ n p q k) (O : Rows ℤ J n) (S : Finset J)

/-- The finite basis calculation with auxiliary variables generates the
entire hidden module of the actual integer and residue readings. -/
theorem range_generators :
    LinearMap.range (P.generators integerStrategy O S).mulVecLin =
      P.N ⊓ LinearMap.ker (O.observe S).toIntLinearMap := by
  ext u
  rw [← hidden_iff_ker, P.hidden_iff_generated integerStrategy]
  rfl

/-- The first scan decides the first condition in (21.15). -/
theorem decisionFailure_iff_observe :
    P.decisionFailure integerStrategy O S = none ↔
      (P.N ⊓ LinearMap.ker (O.observe S).toIntLinearMap).map P.E.B ≤ LinearMap.range P.E.D := by
  rw [P.decisionFailure_none_iff, Submodule.map_le_iff_le_comap]
  constructor
  · intro h u hu
    exact h u ((P.hidden_iff_ker O S u).mpr hu)
  · intro h u hu
    exact h ((P.hidden_iff_ker O S u).mp hu)

/-- The second scan decides the second condition in (21.15). -/
theorem numericalFailure_iff_observe :
    P.numericalFailure integerStrategy O S = none ↔
      P.N ⊓ LinearMap.ker (O.observe S).toIntLinearMap ≤ LinearMap.ker P.E.B := by
  rw [P.numericalFailure_none_iff]
  constructor
  · intro h u hu
    exact h u ((P.hidden_iff_ker O S u).mpr hu)
  · intro h u hu
    exact h ((P.hidden_iff_ker O S u).mp hu)

end SHIGURE.Correction.Effective.Data
