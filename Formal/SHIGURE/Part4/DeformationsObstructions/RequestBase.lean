import Formal.SHIGURE.Part4.DeformationsObstructions.RequestData
import Mathlib.Algebra.MvPolynomial.Equiv

/-! # The fixed demand as a base algebra in Proposition 12.20 -/

noncomputable section
namespace SHIGURE.Request
universe u v w t r z
open MvPolynomial FirstOrder Jet
variable {k Z T J : Type u} [CommRing k]
  (F : J → MvPolynomial (Z ⊕ T) k) (t : T → k) (z : Z → k) (τ : T → k)

/-- The actual ring map specifying all prescribed coordinates. -/
def demand : MvPolynomial T k →ₐ[k] RingAt k 2 := aeval fun i => jet (t i) (τ i)

/-- The image of each prescribed variable. -/
theorem demand_X (i : T) : demand t τ (X i) = jet (t i) (τ i) := aeval_X _ _

/-- The base map reduces to the specified scalar point. -/
theorem demand_origin : (origin k 2 (by decide)).comp (demand t τ) = aeval t := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply,demand_X,constant,aeval_X]

/-- The dual-number projection is linear over the fixed demand base. -/
def projection :
    letI := (aeval (R := k) t).toAlgebra
    letI := (demand t τ).toAlgebra
    RingAt k 2 →ₐ[MvPolynomial T k] k := by
  letI := (aeval (R := k) t).toAlgebra
  letI := (demand t τ).toAlgebra
  exact { (origin k 2 (by decide)).toRingHom with
    commutes' := fun a => DFunLike.congr_fun (demand_origin t τ) a }

/-- The underlying map simply forgets the infinitesimal term. -/
theorem projection_apply (x : RingAt k 2) :
    letI := (aeval (R := k) t).toAlgebra
    letI := (demand t τ).toAlgebra
    projection t τ x = origin k 2 (by decide) x := rfl

end SHIGURE.Request
