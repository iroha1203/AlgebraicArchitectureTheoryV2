import Formal.SHIGURE.Part4.DeformationsObstructions.RequestLine

/-! # Moving a specified residual to the scalars in Proposition 12.20 -/

noncomputable section
namespace SHIGURE.Request
universe u v w t r z
open MvPolynomial FirstOrder Jet Algebra SquareZero
namespace Coefficient
variable {k B : Type u} [CommRing k] [CommRing B]
  [Algebra B k] [Algebra B (RingAt k 2)] (π : RingAt k 2 →ₐ[B] k)
  (hp : Function.Surjective π) (e : ∀ x, π x = origin k 2 (by decide) x)
  (sq : RingHom.ker π ^ 2 = ⊥)

/-- The zero-constant section respects addition of infinitesimal terms. -/
theorem jet_add (a b : k) : jet 0 (a + b) = jet 0 a + jet 0 b := by
  simp only [jet,map_zero,zero_add,map_add,add_mul]

include sq e in
/-- Addition in the infinitesimal kernel is addition of coefficients. -/
theorem put_add (a b : k) : put π hp e (a + b) = put π hp e a + put π hp e b := by
  apply includeCoeff_injective (nil π hp sq)
  rw [map_add,put_value π hp e sq,put_value π hp e sq,put_value π hp e sq]
  exact jet_add a b

/-- The scalar coefficient identification is linear for the action
of the coordinate ring through the original point. -/
def line (A : Type u) [CommRing A] [Algebra A k] :
    k ≃ₗ[A] (extension π hp).Cotangent :=
  LinearEquiv.ofBijective
    { toFun := put π hp e
      map_add' := put_add π hp e sq
      map_smul' := by
        intro a x
        change put π hp e (a • x) = a • put π hp e x
        rw [← algebraMap_smul k a (put π hp e x),put_smul π hp e sq,Algebra.smul_def] }
    (put_bijective π hp e sq)

include sq e in
/-- Reading a scalar after transport gives the coefficient of ε. -/
theorem line_apply (A : Type u) [CommRing A] [Algebra A k] (a : k) :
    includeCoeff (nil π hp sq) (line π hp e sq A a) = jet 0 a :=
  put_value π hp e sq a

end Coefficient

end SHIGURE.Request
