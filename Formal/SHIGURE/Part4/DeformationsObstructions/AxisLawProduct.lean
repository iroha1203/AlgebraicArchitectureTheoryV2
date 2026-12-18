import Formal.SHIGURE.Part4.DeformationsObstructions.AxisLawFunctional

/-! # Differentiating the product for Proposition 12.23 -/

noncomputable section
namespace SHIGURE.AxisLaw
universe u v w t r z
open Algebra Conormal TensorProduct
variable {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
  (P : Extension.{u} B A) (M : Type u) [AddCommGroup M] [Module A M]
  (f : P.CotangentSpace →ₗ[A] M)

/-- Move a polynomial coefficient across the tensor product and apply
the functional using its linearity over the quotient. -/
theorem evaluate_term (a b : P.Ring) :
    f (1 ⊗ₜ[P.Ring] (a • KaehlerDifferential.D B P.Ring b)) =
      algebraMap P.Ring A a • f (1 ⊗ₜ[P.Ring] KaehlerDifferential.D B P.Ring b) := by
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, ← map_smul,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- A product of two functions vanishing at the point has zero
first variation when tested on every functional. -/
theorem evaluate_product (a b : P.Ring) (x : P.ker) (e : x.val = a * b)
    (ha : ∀ m : M, algebraMap P.Ring A a • m = 0)
    (hb : ∀ m : M, algebraMap P.Ring A b • m = 0) :
    dual P M f (Extension.Cotangent.mk x) = 0 := by
  change f (P.cotangentComplex (Extension.Cotangent.mk x)) = 0
  rw [P.cotangentComplex_mk,e,Derivation.leibniz,TensorProduct.tmul_add,map_add,
    evaluate_term, evaluate_term, ha, hb, add_zero]

end SHIGURE.AxisLaw
