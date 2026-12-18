import Formal.SHIGURE.Part4.DeformationsObstructions.PatchEvaluation
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchDerivative
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartMinorReduction

/-! # Reduction of a specialized square system in Theorem 12.21 -/

noncomputable section
namespace SHIGURE.SmoothPatch
universe u v w t r z
open MvPolynomial Matrix Algebra
open scoped Ideal.Quotient
variable {B : Type u} [CommRing B] {V U : Type v} {n : ℕ}
  (F : Fin n → MvPolynomial V B) (e : (Fin n ⊕ U) ≃ V)
  {R : Type w} [CommRing R] [Algebra B R]

open SimpleRoot

/-- The square system over R with all free coordinates fixed. -/
def system (t : U → R) : Fin n → MvPolynomial (Fin n) R := fun i =>
  specialize B e t (F i)

/-- Read the specialized equation. -/
theorem system_apply (t : U → R) (i : Fin n) :
    system F e t i = specialize B e t (F i) := rfl

/-- The value over R agrees with the original system. -/
theorem system_value (t : U → R) (z : Fin n → R) (i : Fin n) :
    value (system F e t) z i = aeval (assemble e t z) (F i) :=
  eval_specialize e t (AlgHom.id B R) z (F i)

/-- The evaluated chosen minor equals the Jacobian determinant of the
specialized system. -/
theorem system_det (t : U → R) (z : Fin n → R) :
    (jacobian (system F e t) z).det = minor F e (assemble e t z) := by
  apply congrArg Matrix.det
  ext i j
  rw [jacobian_apply,system_apply,derivative]
  exact eval_specialize e t (AlgHom.id B R) z (pderiv (e (.inl j)) (F i))

/-- The minor computed on the original quotient point is the
determinant required by the lifting theorem for the square system. -/
theorem reduced_det (N : Ideal R) (t : U → R) (z : Fin n → R ⧸ N) :
    (reducedMatrix (system F e t) N z).det =
      minor F e (assemble e (Ideal.Quotient.mk N ∘ t) z) := by
  apply congrArg Matrix.det
  ext i j
  rw [reducedMatrix_apply,system_apply,derivative]
  exact eval_specialize e t (Ideal.Quotient.mkₐ B N) z (pderiv (e (.inl j)) (F i))

end SHIGURE.SmoothPatch
