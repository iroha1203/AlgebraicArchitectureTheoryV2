import Formal.SHIGURE.Part4.DeformationsObstructions.RequestBase

/-! # The square-zero extension relative to the request of Proposition 12.20 -/

noncomputable section
namespace SHIGURE.Request
universe u v w t r z
open MvPolynomial FirstOrder Jet
variable {k Z T J : Type u} [CommRing k]
  (F : J → MvPolynomial (Z ⊕ T) k) (t : T → k) (z : Z → k) (τ : T → k)

/-- Surjectivity remains true over the demand base. -/
theorem onto :
    letI := (aeval (R := k) t).toAlgebra
    letI := (demand t τ).toAlgebra
    Function.Surjective (projection t τ) := by
  exact fun a => ⟨jet a 0,constant _ _⟩

/-- Products in the kernel vanish, independently of the external coefficients. -/
theorem square :
    letI := (aeval (R := k) t).toAlgebra
    letI := (demand t τ).toAlgebra
    RingHom.ker (projection t τ) ^ 2 = ⊥ := by
  letI := (aeval (R := k) t).toAlgebra
  letI := (demand t τ).toAlgebra
  rw [pow_two (RingHom.ker (projection t τ))]
  apply eq_bot_iff.mpr
  refine Ideal.mul_le.mpr ?_
  intro a ha b hb
  obtain ⟨x,rfl⟩ := exists_jet (a := 0) (z := a) ha
  obtain ⟨y,rfl⟩ := exists_jet (a := 0) (z := b) hb
  rw [jet_mul,zero_mul,zero_mul,zero_mul,add_zero]
  exact (jet_zero _ _).mpr ⟨rfl,rfl⟩

end SHIGURE.Request
