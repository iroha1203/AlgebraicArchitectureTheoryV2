import Formal.SHIGURE.Part4.DeformationsObstructions.JacobianStalkPowers
import Mathlib.Algebra.MvPolynomial.Equiv

/-! # The actual truncated line of Example 12.3 in Jacobian coordinates -/

noncomputable section
namespace SHIGURE.FirstOrder.Powers
open MvPolynomial RationalPoint Jet
variable (k : Type*) [Field k] (n : ℕ)

/-- The polynomial with one variable maps to the ordinary indeterminate. -/
theorem polynomial_X : pUnitAlgEquiv k (X () : MvPolynomial Unit k) = Polynomial.X := by
  simp [pUnitAlgEquiv_apply]

/-- The affine chart of a power Law is the same truncated polynomial
algebra as in the lifting problem of Example 12.3. -/
def jetEquiv : (MvPolynomial Unit k ⧸ equations k n) ≃ₐ[k] RingAt k n :=
  Ideal.quotientEquivAlg (equations k n) (Ideal.span {Polynomial.X ^ n})
    (pUnitAlgEquiv k) (by
      rw [equations, Ideal.map_span, Set.image_singleton]
      change _ = Ideal.span {pUnitAlgEquiv k ((X () : MvPolynomial Unit k) ^ n)}
      rw [map_pow, polynomial_X])

/-- The distinguished generator is preserved. -/
theorem jetEquiv_X :
    jetEquiv k n (Ideal.Quotient.mk _ (X ())) = eps k n := by
  change AdjoinRoot.mk _ (pUnitAlgEquiv k (X () : MvPolynomial Unit k)) = _
  rw [polynomial_X, AdjoinRoot.mk_X]
  rfl

/-- The point used for the Jacobian is the augmentation of the truncated algebra. -/
theorem jetEquiv_origin (hx : equations k n ≤ pointIdeal (0 : Unit → k)) (hn : 0 < n) :
    (Jet.origin k n hn).comp (jetEquiv k n).toAlgHom = point 0 _ hx := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  change Jet.origin k n hn (jetEquiv k n (Ideal.Quotient.mk _ (X ()))) =
    aeval (0 : Unit → k) (X ())
  rw [jetEquiv_X, origin_eps, aeval_X]
  rfl

end SHIGURE.FirstOrder.Powers
