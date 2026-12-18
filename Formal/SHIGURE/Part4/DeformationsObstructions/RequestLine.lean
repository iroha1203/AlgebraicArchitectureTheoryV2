import Formal.SHIGURE.Part4.DeformationsObstructions.RequestProjection
import Formal.SHIGURE.Part4.HomologicalFoundations.SquareKernel

/-! # The scalar coefficient of the demand extension in Proposition 12.20

## Implementation notes

Keep the base algebra arbitrary while identifying the kernel with the
coefficient of the infinitesimal. An identification of rings alone
would lose the action of the prescribed external variables.
-/

noncomputable section
namespace SHIGURE.Request
universe u v w t r z
open MvPolynomial FirstOrder Jet Algebra SquareZero
namespace Coefficient
variable {k B : Type u} [CommRing k] [CommRing B]
  [Algebra B k] [Algebra B (RingAt k 2)] (π : RingAt k 2 →ₐ[B] k)
  (hp : Function.Surjective π) (e : ∀ x, π x = origin k 2 (by decide) x)
  (sq : RingHom.ker π ^ 2 = ⊥)

/-- The dual-number extension with an arbitrary compatible base action. -/
abbrev extension := Extension.ofSurjective π hp

include sq in
/-- The kernel ideal is square-zero. -/
theorem nil : (extension π hp).ker ^ 2 = ⊥ := sq

/-- Insert an infinitesimal coefficient into the conormal module. -/
def put (a : k) : (extension π hp).Cotangent :=
  Extension.Cotangent.mk (P := extension π hp) ⟨jet 0 a,(e _).trans (constant _ _)⟩

include sq e in
/-- Recovering the element of the kernel gives exactly the jet. -/
theorem put_value (a : k) :
    includeCoeff (nil π hp sq) (put π hp e a) = jet 0 a := includeCoeff_mk _ _

include sq e in
/-- Every element in the kernel comes from a unique scalar. -/
theorem put_bijective : Function.Bijective (put π hp e) := by
  constructor
  · intro a b h
    apply jet_injective 0
    rw [← put_value π hp e sq,← put_value π hp e sq,h]
  · intro m
    obtain ⟨a,d⟩ := exists_jet (a := 0) (z := includeCoeff (nil π hp sq) m)
      ((e _).symm.trans (reduce_coeff (nil π hp sq) m))
    exact ⟨a,includeCoeff_injective (nil π hp sq) ((put_value π hp e sq a).trans d.symm)⟩

include sq e in
/-- Scalar multiplication factors through the residue map. -/
theorem put_smul (a b : k) : a • put π hp e b = put π hp e (a * b) := by
  apply includeCoeff_injective (nil π hp sq)
  have d : algebraMap (extension π hp).Ring k (jet a 0) = a := (e _).trans (constant _ _)
  exact (congrArg (fun x => includeCoeff (nil π hp sq) (x • put π hp e b)) d.symm).trans
    ((includeCoeff_smul (nil π hp sq) (jet a 0) (put π hp e b)).trans (by
      rw [put_value π hp e sq,put_value π hp e sq]
      change jet a 0 * jet 0 b = _
      rw [jet_mul,mul_zero,zero_mul,zero_add]))

end Coefficient

end SHIGURE.Request
