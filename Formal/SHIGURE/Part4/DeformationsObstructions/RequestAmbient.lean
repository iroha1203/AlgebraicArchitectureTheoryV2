import Formal.SHIGURE.Part4.DeformationsObstructions.RequestRead
import Formal.SHIGURE.Part4.DeformationsObstructions.RequestLine
import Formal.SHIGURE.Part4.DeformationsObstructions.RequestTaylor
import Formal.SHIGURE.Part4.DeformationsObstructions.RequestEvaluation

/-! # The ambient map with fixed external demand in Proposition 12.20 -/

noncomputable section
namespace SHIGURE.Request
universe u v w t r z
open MvPolynomial FirstOrder Jet
variable {k Z T J : Type u} [CommRing k]
  (F : J → MvPolynomial (Z ⊕ T) k) (t : T → k) (z : Z → k) (τ : T → k)
open Algebra Conormal
open SquareZero Coefficient
variable (h : Solves F t z)

/-- Set every internal variation to zero while retaining the entire
prescribed variation in the coefficient ring. -/
def ambient :
    letI := (aeval (R := k) t).toAlgebra
    letI := (demand t τ).toAlgebra
    letI := (scalar F t z h).toAlgebra
    (presentation F).toExtension.Hom (extension (projection t τ) (onto t τ)) := by
  letI := (aeval (R := k) t).toAlgebra
  letI := (demand t τ).toAlgebra
  letI := (scalar F t z h).toAlgebra
  let v := fun j => jet (z j) 0
  let g := aeval (R := MvPolynomial T k) v
  have e : (projection t τ).comp g =
      (scalar F t z h).comp (aeval (presentation F).val) := by
    apply MvPolynomial.algHom_ext
    intro j
    change projection t τ (aeval v (X j)) = scalar F t z h (aeval (presentation F).val (X j))
    rw [aeval_X,aeval_X,projection_apply]
    exact (constant _ _).trans (scalar_apply F t z h j).symm
  exact ⟨g.toRingHom,g.commutes,fun p =>
    (DFunLike.congr_fun e p).trans
      (congrArg (scalar F t z h) ((presentation F).algebraMap_apply p).symm)⟩

include h in
/-- The residual of each equation is the jet of the corresponding
entry of the external Jacobian applied to the demand. -/
theorem residual [Fintype T] [Fintype Z] (i : J) :
    letI := (aeval (R := k) t).toAlgebra
    letI := (demand t τ).toAlgebra
    letI := (scalar F t z h).toAlgebra
    includeCoeff (nil (projection t τ) (onto t τ) (square t τ))
      (Extension.Cotangent.map (ambient F t z τ h)
        (Extension.Cotangent.mk (relation F i))) =
      jet 0 (external F t z τ i) := by
  letI := (aeval (R := k) t).toAlgebra
  letI := (demand t τ).toAlgebra
  letI := (scalar F t z h).toAlgebra
  rw [residual_mk]
  change aeval (fun j => jet (z j) ((0 : Z → k) j)) (relative F i) = _
  rw [relative_eval F t z τ 0,expand,h i,map_zero,Pi.zero_apply,add_zero]

end SHIGURE.Request
