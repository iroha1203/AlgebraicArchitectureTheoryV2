import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.RankOneSymmetricPower
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialNaturalMaps

/-! # Monomials with rank-one symmetric tensor coefficients -/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open MvPolynomial ConstrainedChanges.PolynomialNaturalMaps

variable {R : Type u} [CommRing R]

/-- Read a rank-one tensor as the coefficient of a specified monomial. -/
def rankOneSymmetricMonomial {σ : Type u} (s : σ) (n : ℕ)
    (c : SymmetricPower R (ULift.{u} (Fin n)) R) : MvPolynomial σ R :=
  C (rankOneSymPowerEquiv R (ULift.{u} (Fin n)) c) * X s ^ n

/-- Every algebra evaluates the tensor coefficient and the monomial together. -/
theorem rankOneSymmetricMonomial_aeval {σ : Type u} (s : σ) (n : ℕ)
    (c : SymmetricPower R (ULift.{u} (Fin n)) R) (S : Type u) [CommRing S] [Algebra R S]
    (x : σ → S) :
    aeval x (rankOneSymmetricMonomial s n c) =
      algebraMap R S (rankOneSymPowerEquiv R (ULift.{u} (Fin n)) c) * x s ^ n := by
  simp only [rankOneSymmetricMonomial, map_mul, map_pow, aeval_C, aeval_X]

end SHIGURE.PolynomialRealizations
