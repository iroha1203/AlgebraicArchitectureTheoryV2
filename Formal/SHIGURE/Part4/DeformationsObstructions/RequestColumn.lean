import Formal.SHIGURE.Part4.DeformationsObstructions.RequestAmbient
import Formal.SHIGURE.Part4.DeformationsObstructions.RequestTransport

/-! # The complete residual column in Proposition 12.20 -/

noncomputable section
namespace SHIGURE.Request
universe u v w t r z
open MvPolynomial FirstOrder Jet
variable {k Z T J : Type u} [CommRing k]
  (F : J → MvPolynomial (Z ⊕ T) k) (t : T → k) (z : Z → k) (τ : T → k)
open Algebra Conormal
open SquareZero Coefficient
variable (h : Solves F t z)

/-- Pull the actual conormal representative of Theorem 12.2 back to k. -/
def representative :
    letI := (aeval (R := k) t).toAlgebra
    letI := (demand t τ).toAlgebra
    letI := (scalar F t z h).toAlgebra
    Dual F := by
  letI := (aeval (R := k) t).toAlgebra
  letI := (demand t τ).toAlgebra
  letI := (scalar F t z h).toAlgebra
  exact (line (projection t τ) (onto t τ) (projection_apply t τ) (square t τ) (Ring F)).symm.toLinearMap.comp
    (Extension.Cotangent.map (ambient F t z τ h))

include h in
/-- Every equation gives exactly its prescribed contribution to first order. -/
theorem column [Fintype T] [Fintype Z] :
    letI := (aeval (R := k) t).toAlgebra
    letI := (demand t τ).toAlgebra
    letI := (scalar F t z h).toAlgebra
    evaluate F (representative F t z τ h) = external F t z τ := by
  letI := (aeval (R := k) t).toAlgebra
  letI := (demand t τ).toAlgebra
  letI := (scalar F t z h).toAlgebra
  funext i
  rw [evaluate_apply]
  let m := Extension.Cotangent.map (ambient F t z τ h)
    (Extension.Cotangent.mk (relation F i))
  let d := line (projection t τ) (onto t τ) (projection_apply t τ) (square t τ) (Ring F)
  change d.symm m = _
  apply jet_injective 0
  have e := line_apply (projection t τ) (onto t τ) (projection_apply t τ)
    (square t τ) (Ring F) (d.symm m)
  change includeCoeff _ (d (d.symm m)) = _ at e
  rw [LinearEquiv.apply_symm_apply] at e
  exact e.symm.trans (residual F t z τ h i)

end SHIGURE.Request
