import Formal.SHIGURE.Part6.LocalVisibilityGluing.RowCriterion

/-! # Scalar decisions from a zero test

Proposition 20.26, scalar input for Gaussian elimination.

## Implementation notes

A zero test and subtraction suffice for all comparisons. Constructing
the equality decision explicitly lets each stage of the procedure use
the same arithmetic as the matrix reduction in Theorem 20.19.
-/

namespace SHIGURE.LocalVisibility.Affine

open Matrix Smith
universe u
variable {K : Type u}

/-- Upgrade an effective zero test to the equality test used by the
matrix procedure. Only additive group operations are needed here. -/
def eqOfZeroTest [AddGroup K] (zero : ∀ x : K, Decidable (x = 0)) : DecidableEq K :=
  fun x y =>
    match zero (x - y) with
    | .isTrue h => .isTrue (sub_eq_zero.mp h)
    | .isFalse h => .isFalse fun he => h (sub_eq_zero.mpr he)

/-- Theorem 20.19 applied with the effective input of Proposition 20.26.
The field reduction uses no order or enumeration of the field. -/
theorem field_rows [Field K] (zero : ∀ x : K, Decidable (x = 0))
    {m n p : ℕ} (B : Mat K m n) (L : Mat K p n) :
    letI := eqOfZeroTest zero
    kernelViolation (fieldStrategy K) B L = none ↔
      Submodule.span K (Set.range L.row) ≤ Submodule.span K (Set.range B.row) := by
  letI := eqOfZeroTest zero
  exact gaussian_none_iff_row_le B L

end SHIGURE.LocalVisibility.Affine
