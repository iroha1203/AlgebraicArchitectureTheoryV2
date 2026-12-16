import Formal.SHIGURE.Part4.DeformationsObstructions.JacobianStalkHypersurface
import Formal.SHIGURE.Part4.DeformationsObstructions.FirstOrderRedundant

/-!
# The singular origins of Example 12.3

The calculation in §12.3 works for every exponent at least two over any
field. Factoring out one coordinate gives two factors vanishing at zero,
so the product rule applies even when the characteristic divides the exponent.
-/

noncomputable section
namespace SHIGURE.FirstOrder.Powers
open MvPolynomial RationalPoint
variable (k : Type*) [Field k] (n : ℕ)

/-- One coordinate and one row put the power Law of Example 12.3 in the
matrix presentation of Theorem 12.4. -/
def law (_ : Unit) : MvPolynomial Unit k := X () ^ n

/-- The principal ideal used to form the local chart of Example 12.3. -/
abbrev equations := Ideal.span {(X () : MvPolynomial Unit k) ^ n}

/-- Every positive power in this family vanishes at the rational origin. -/
theorem at_origin : (X () : MvPolynomial Unit k) ^ (n + 1) ∈ pointIdeal (0 : Unit → k) := by
  rw [RingHom.mem_ker]
  simp

/-- The first variation at zero vanishes in both cases of Example 12.3. -/
theorem rank_zero : (jacobian (0 : Unit → k) (law k (n + 2))).rank = 0 := by
  have h : jacobian (0 : Unit → k) (law k (n + 2)) = 0 := by
    ext i j
    change row (0 : Unit → k) ((X () : MvPolynomial Unit k) ^ (n + 1 + 1)) j = 0
    rw [pow_succ, row_mul]
    simp
  rw [h, Matrix.rank_zero]

/-- Rank-nullity in Theorem 12.4 leaves the unique coordinate free to first order. -/
theorem tangent_dimension :
    Module.finrank k (Directions (0 : Unit → k) (law k (n + 2))) = 1 := by
  simpa only [rank_zero, zero_add, Fintype.card_unit] using
    rank_add_finrank_directions (0 : Unit → k) (law k (n + 2))

/-- The nonzero power cuts the dimension of the affine line by one in §12.3. -/
theorem local_dimension :
    ringKrullDim (Chart (0 : Unit → k) (equations k (n + 2))) = 0 := by
  simpa using hypersurface_dimension (0 : Unit → k) _ (at_origin k (n + 1))
    (pow_ne_zero _ (X_ne_zero ()))

/-- The Jacobian rank falls short of the regular sequence length in §12.3. -/
theorem singular :
    ¬ Algebra.FormallySmooth k (Chart (0 : Unit → k) (equations k (n + 2))) := by
  intro hs
  have h := (hypersurface_smooth (0 : Unit → k) _ (at_origin k (n + 1))
    (pow_ne_zero _ (X_ne_zero ()))).mp hs
  exact zero_ne_one ((rank_zero k n).symm.trans h)

/-- Both origins in Example 12.3 are singular despite their different lifting behavior. -/
theorem square_and_cube :
    ¬ Algebra.FormallySmooth k (Chart (0 : Unit → k) (equations k 2)) ∧
    ¬ Algebra.FormallySmooth k (Chart (0 : Unit → k) (equations k 3)) :=
  ⟨singular k 0, singular k 1⟩

end SHIGURE.FirstOrder.Powers
