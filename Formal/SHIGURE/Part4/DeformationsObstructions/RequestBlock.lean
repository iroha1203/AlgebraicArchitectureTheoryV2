import Formal.SHIGURE.Part4.DeformationsObstructions.RequestEvaluation
import Formal.SHIGURE.Part4.DeformationsObstructions.RequestRead

/-! # The relative Jacobian of Proposition 12.20 -/

noncomputable section
namespace SHIGURE.Request
universe u v w t r z
open MvPolynomial FirstOrder Jet
variable {k Z T J : Type u} [CommRing k]
  (F : J → MvPolynomial (Z ⊕ T) k) (t : T → k) (z : Z → k) (τ : T → k)
open Algebra Conormal

/-- Use the internal variables as coordinates for the dual of
the free degree-zero term of the conormal complex. -/
def frame {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
    (S : Generators B A Z) (K : Type u) [CommRing K] [Algebra A K] :
    (Z → K) ≃ₗ[A] (S.toExtension.CotangentSpace →ₗ[A] K) :=
  S.cotangentSpaceBasis.constr A

/-- A functional on free differentials evaluates on a relation by
the dot product of its coordinates with the row of partials. -/
theorem apply_frame {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
    (S : Generators B A Z) (K : Type u) [CommRing K] [Algebra A K] [Fintype Z]
    (u : Z → K) (x : S.toExtension.ker) :
    dual S.toExtension K (frame S K u) (Extension.Cotangent.mk x) =
      ∑ j, algebraMap A K (aeval S.val (pderiv j x.val)) * u j := by
  rw [dual_apply]
  change ((polynomialBasis S).constr A u)
    ((complex S.toExtension).d 1 0 (Extension.Cotangent.mk x)) = _
  rw [Module.Basis.constr_apply_fintype,Module.Basis.equivFun_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [polynomial_d_mk,Algebra.smul_def]

/-- Under the scalar point, a partial derivative over the prescribed
base gives the corresponding entry of the original internal block. -/
theorem entry (h : Solves F t z) (i : J) (j : Z) :
    letI := (aeval (R := k) t).toAlgebra
    scalar F t z h (aeval (presentation F).val
      (pderiv j (relation F i).val)) = row (Sum.elim z t) (F i) (.inl j) := by
  letI := (aeval (R := k) t).toAlgebra
  have eq : (scalar F t z h).comp (aeval (presentation F).val) =
      aeval (R := MvPolynomial T k) z := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    exact scalar_apply F t z h j
  rw [← AlgHom.comp_apply,eq]
  change aeval z (pderiv j (sumToIter k Z T (F i))) = _
  rw [pderiv_sumToIter]
  exact substitute t z _

end SHIGURE.Request
