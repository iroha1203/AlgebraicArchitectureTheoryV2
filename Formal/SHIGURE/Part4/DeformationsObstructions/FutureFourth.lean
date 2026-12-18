import Formal.SHIGURE.Part4.HomologicalFoundations.JetResidual

/-! # The next reduction in Example 12.22

## Implementation notes

Factoring reduction through the third-order ring retains all possible
intermediate lifts. Checking the distinguished parameter alone would
leave the arbitrary quadratic correction untested.
-/

noncomputable section
namespace SHIGURE.Future
universe u v w t r z
open Jet Polynomial
variable (k : Type u) [CommRing k]

/-- Reduction one order beyond the extension of Example 12.3. -/
def lower : RingAt k 4 →ₐ[k] RingAt k 3 :=
  AdjoinRoot.algHomOfDvd k _ _ (pow_dvd_pow X (by decide : 3 ≤ 4))

/-- The infinitesimal survives the new reduction. -/
theorem lower_eps : lower k (eps k 4) = eps k 3 :=
  AdjoinRoot.algHomOfDvd_root _ _ _

/-- The kernel of this reduction is precisely the cubic line. -/
theorem lower_zero (x : RingAt k 4) :
    lower k x = 0 ↔ ∃ b : k, x = algebraMap k (RingAt k 4) b * eps k 4 ^ 3 := by
  constructor
  · induction x using AdjoinRoot.induction_on with
    | ih p =>
      have e : lower k (AdjoinRoot.mk (X ^ 4) p) = AdjoinRoot.mk (X ^ 3) p := by
        rw [← AdjoinRoot.aeval_eq, ← AdjoinRoot.aeval_eq, ← aeval_algHom_apply]
        exact congrArg (fun z => aeval z p) (lower_eps k)
      rw [e, AdjoinRoot.mk_eq_zero]
      rintro ⟨q,rfl⟩
      refine ⟨q.coeff 0, ?_⟩
      rw [map_mul, map_pow, AdjoinRoot.mk_X]
      exact top_mul k 3 q
  · rintro ⟨b,rfl⟩
    rw [map_mul, map_pow, lower_eps, eps_pow, mul_zero]

end SHIGURE.Future
