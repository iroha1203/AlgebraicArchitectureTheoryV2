import Formal.SHIGURE.Part4.DeformationsObstructions.RequestInjection

/-! # The image of the specified Ext class in Proposition 12.20 -/

noncomputable section
namespace SHIGURE.Request
universe u v w t r z
open MvPolynomial FirstOrder Jet
variable {k Z T J : Type u} [CommRing k]
  (F : J → MvPolynomial (Z ⊕ T) k) (t : T → k) (z : Z → k) (τ : T → k)
open Algebra Conormal
open SquareZero Coefficient
variable (h : Solves F t z)

include h in
/-- The scalar conormal class is computed by the ambient assignment
which holds the internal coordinates fixed. -/
theorem identify_specified :
    letI := (aeval (R := k) t).toAlgebra
    letI := (demand t τ).toAlgebra
    letI := (scalar F t z h).toAlgebra
    identify F t z τ h
      (Cotangent.specifiedExt (CommAlgCat.of (MvPolynomial T k) (Ring F))
        (scalar F t z h) (projection t τ) (onto t τ)) =
      Conormal.obstruction (presentation F).toExtension k (representative F t z τ h) := by
  letI := (aeval (R := k) t).toAlgebra
  letI := (demand t τ).toAlgebra
  letI := (scalar F t z h).toAlgebra
  rw [Cotangent.specifiedExt_eq _ _ _ _ (presentation F),
    atPoint_eq _ _ _ _ (ambient F t z τ h),identify_apply]
  rfl

include h in
/-- The map on the full Ext group carries the specified class of
Theorem 12.2 to the precise internal cokernel class of Proposition 12.20. -/
theorem injection_specified [Fintype Z] [Fintype T] :
    letI := (aeval (R := k) t).toAlgebra
    letI := (demand t τ).toAlgebra
    letI := (scalar F t z h).toAlgebra
    injection F t z τ h
      (Cotangent.specifiedExt (CommAlgCat.of (MvPolynomial T k) (Ring F))
        (scalar F t z h) (projection t τ) (onto t τ)) =
      Request.obstruction F t z τ := by
  letI := (aeval (R := k) t).toAlgebra
  letI := (demand t τ).toAlgebra
  letI := (scalar F t z h).toAlgebra
  rw [injection_apply,identify_specified,embed_apply,column]
  rfl

end SHIGURE.Request
