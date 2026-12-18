import Formal.SHIGURE.Part4.DeformationsObstructions.RequestData

/-! # The two Jacobian blocks in Proposition 12.20 -/

noncomputable section
namespace SHIGURE.Request
universe u v w t r z
open MvPolynomial FirstOrder Jet
variable {k Z T J : Type*} [CommRing k]
  (F : J → MvPolynomial (Z ⊕ T) k) (t : T → k) (z : Z → k) (τ : T → k)

variable [Fintype T] [Fintype Z]

/-- Split the derivative into the prescribed and unknown contributions. -/
theorem split (u : Z → k) (i : J) :
    row (Sum.elim z t) (F i) ⬝ᵥ Sum.elim u τ =
      external F t z τ i + internal F t z u i := by
  rw [dotProduct, Fintype.sum_sum_type, add_comm]
  rfl

/-- Exact expansion over the quotient ring in every characteristic. -/
theorem expand (u : Z → k) (i : J) :
    aeval (values t z τ u) (F i) =
      jet (aeval (Sum.elim z t) (F i)) (external F t z τ i + internal F t z u i) := by
  have e : values t z τ u = fun j => jet (Sum.elim z t j) (Sum.elim u τ j) := by
    funext j
    cases j <;> rfl
  rw [e,taylor,split]

/-- The linear equation is necessary and sufficient for the original equations. -/
theorem solves_iff (h : Solves F t z) (u : Z → k) :
    (∀ i, aeval (values t z τ u) (F i) = 0) ↔
      external F t z τ + internal F t z u = 0 := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [expand,jet_zero,h i,eq_self,true_and]
  rfl

end SHIGURE.Request
