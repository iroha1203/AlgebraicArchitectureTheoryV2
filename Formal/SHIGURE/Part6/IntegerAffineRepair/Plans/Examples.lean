import Formal.SHIGURE.Part6.IntegerAffineRepair.Affine.Examples
import Formal.SHIGURE.Part6.IntegerAffineRepair.Plans.Decoders
import Formal.SHIGURE.Part6.IntegerAffineRepair.Plans.ZeroMatrix

/-! # Decisions, concrete outputs and free tests on scalar equations

## Implementation notes

Example 21.26. On twice the correction equal to the input, a parity
query suffices for a Boolean. A concrete vector requires the exact
question. The two routines use the same translated lattice and reading
table. The final pair changes only the coefficient of the correction.
-/

namespace SHIGURE.Correction.Effective.Integer

open Integral.Examples Query.Decision

/-- The compiled parity decoder exists, but the empty list is rejected. -/
theorem parity_decoder :
    (data.integerDecision rows [false]).isSome ∧ data.integerDecision rows [] = none := by
  rw [(data.integer_decision rows).isSome_iff, (data.integer_decision rows).none_iff]
  exact decision_pair

/-- Adding the exact reply changes rejection to acceptance for a
numerical output on these same inputs. -/
theorem concrete_decoder :
    (data.integerNumerical rows [false, true]).isSome ∧
      data.integerNumerical rows [false] = none := by
  rw [(data.integer_numerical rows).isSome_iff, (data.integer_numerical rows).none_iff]
  have eq : [false, true].toFinset = Finset.univ := by decide
  rw [eq]
  exact numerical_pair

/-- The free rows vanish for the parity equation. The scalar zero
matrix on precisely the same input family fails this test. -/
theorem free_test_pair :
    data.freeVanishes = true ∧ zeroSystem.freeVanishes = false :=
  ⟨data.freeVanishes_iff_all.mpr fun _ _ => twice_free _, zeroSystem_free⟩

end SHIGURE.Correction.Effective.Integer
