import Formal.SHIGURE.Part4.DeformationsObstructions.RequestLift
import Formal.SHIGURE.Part4.DeformationsObstructions.RequestCriterion

/-! # The specified Ext test agrees with the Jacobian in Proposition 12.20 -/

noncomputable section
namespace SHIGURE.Request
universe u v w t r z
open MvPolynomial FirstOrder Jet
variable {k Z T J : Type u} [CommRing k]
  (F : J → MvPolynomial (Z ⊕ T) k) (t : T → k) (z : Z → k) (τ : T → k)

/-- Evaluate the full cotangent obstruction relative to the requested
map of polynomial rings, with the same internal coordinates. -/
theorem specified_zero [Fintype Z] [Fintype T] (h : Solves F t z) :
    letI := (aeval (R := k) t).toAlgebra
    letI := (demand t τ).toAlgebra
    Cotangent.specifiedExt (CommAlgCat.of (MvPolynomial T k) (Ring F))
      (scalar F t z h) (projection t τ) (onto t τ) = 0 ↔ obstruction F t z τ = 0 := by
  letI := (aeval (R := k) t).toAlgebra
  letI := (demand t τ).toAlgebra
  exact (Cotangent.specifiedExt_zero_iff _ _ _ _ (square t τ)).trans
    ((lift_iff F t z τ h).trans (exists_iff F t z τ h))

end SHIGURE.Request
