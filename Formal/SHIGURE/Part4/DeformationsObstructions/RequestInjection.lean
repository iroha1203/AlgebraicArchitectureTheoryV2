import Formal.SHIGURE.Part4.DeformationsObstructions.RequestQuotient
import Formal.SHIGURE.Part4.DeformationsObstructions.RequestColumn
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiChange

/-! # From the full obstruction group to the Jacobian cokernel in Proposition 12.20 -/

noncomputable section
namespace SHIGURE.Request
universe u v w t r z
open MvPolynomial FirstOrder Jet
variable {k Z T J : Type u} [CommRing k]
  (F : J → MvPolynomial (Z ⊕ T) k) (t : T → k) (z : Z → k) (τ : T → k)
open Algebra Conormal
open SquareZero Coefficient
variable (h : Solves F t z)

/-- The full Ext group with the coefficient module supplied by the actual
extension is identified with the scalar conormal obstruction group. -/
def identify :
    letI := (aeval (R := k) t).toAlgebra
    letI := (demand t τ).toAlgebra
    letI := (scalar F t z h).toAlgebra
    Cotangent.extGroup (CommAlgCat.of (MvPolynomial T k) (Ring F))
      (Cotangent.coefficients (CommAlgCat.of (MvPolynomial T k) (Ring F))
        (scalar F t z h) (projection t τ) (onto t τ)) 1 ≃+
        Obstruction (presentation F).toExtension k := by
  letI := (aeval (R := k) t).toAlgebra
  letI := (demand t τ).toAlgebra
  letI := (scalar F t z h).toAlgebra
  exact (Cotangent.extOne (CommAlgCat.of (MvPolynomial T k) (Ring F))
    (Cotangent.coefficients (CommAlgCat.of (MvPolynomial T k) (Ring F))
        (scalar F t z h) (projection t τ) (onto t τ)) (presentation F)).trans
      (Mixed.transport (presentation F).toExtension
        (line (projection t τ) (onto t τ) (projection_apply t τ) (square t τ) (Ring F)).symm).toAddEquiv

include h in
/-- On classes presented by a relation functional the comparison
only changes the coefficients to their infinitesimal coordinates. -/
theorem identify_apply :
    letI := (aeval (R := k) t).toAlgebra
    letI := (demand t τ).toAlgebra
    letI := (scalar F t z h).toAlgebra
    let A := CommAlgCat.of (MvPolynomial T k) (Ring F)
    let M := Cotangent.coefficients A (scalar F t z h) (projection t τ) (onto t τ)
    ∀ f : Obstruction (presentation F).toExtension M,
      identify F t z τ h (Cotangent.toExtOne A M (presentation F) f) =
        Mixed.transport (presentation F).toExtension
          (line (projection t τ) (onto t τ) (projection_apply t τ) (square t τ) (Ring F)).symm f := by
  letI := (aeval (R := k) t).toAlgebra
  letI := (demand t τ).toAlgebra
  letI := (scalar F t z h).toAlgebra
  intro A M f
  rw [identify,AddEquiv.trans_apply,Cotangent.extOne,AddEquiv.symm_apply_apply]
  rfl

/-- The induced additive map has the original equation cokernel as codomain. -/
def injection [Fintype Z] :
    letI := (aeval (R := k) t).toAlgebra
    letI := (demand t τ).toAlgebra
    letI := (scalar F t z h).toAlgebra
    Cotangent.extGroup (CommAlgCat.of (MvPolynomial T k) (Ring F))
      (Cotangent.coefficients (CommAlgCat.of (MvPolynomial T k) (Ring F))
        (scalar F t z h) (projection t τ) (onto t τ)) 1 →+ Coker F t z := by
  letI := (aeval (R := k) t).toAlgebra
  letI := (demand t τ).toAlgebra
  letI := (scalar F t z h).toAlgebra
  exact (embed F t z h).comp (identify F t z τ h).toAddMonoidHom

include h in
/-- The final Jacobian column is obtained by evaluating after transport. -/
theorem injection_apply [Fintype Z] :
    letI := (aeval (R := k) t).toAlgebra
    letI := (demand t τ).toAlgebra
    letI := (scalar F t z h).toAlgebra
    ∀ x, injection F t z τ h x = embed F t z h (identify F t z τ h x) :=
  fun _ => rfl

include h in
/-- No obstruction class disappears under evaluation. -/
theorem faithful [Fintype Z] :
    letI := (aeval (R := k) t).toAlgebra
    letI := (demand t τ).toAlgebra
    letI := (scalar F t z h).toAlgebra
    Function.Injective (injection F t z τ h) := by
  letI := (aeval (R := k) t).toAlgebra
  letI := (demand t τ).toAlgebra
  letI := (scalar F t z h).toAlgebra
  exact (embed_injective F t z h).comp (identify F t z τ h).injective

end SHIGURE.Request
