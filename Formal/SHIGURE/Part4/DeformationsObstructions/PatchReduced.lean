import Formal.SHIGURE.Part4.DeformationsObstructions.PatchSystem

/-! # The prescribed simple root for Theorem 12.21 -/

noncomputable section
namespace SHIGURE.SmoothPatch
universe u v w t r z
open MvPolynomial Matrix Algebra
open scoped Ideal.Quotient
variable {B : Type u} [CommRing B] {V U : Type v} {n : ℕ}
  (F : Fin n → MvPolynomial V B) (e : (Fin n ⊕ U) ≃ V)
  {R : Type w} [CommRing R] [Algebra B R]

open SimpleRoot Ideal.Quotient
variable {N : Ideal R} (f : Chart F e →ₐ[B] R ⧸ N)
  (t : U → R) (ht : mk N ∘ t = free e (values F e f))
include ht

/-- The originally specified dependent variables solve the reduced system. -/
theorem reduced_solution (i : Fin n) :
    eval₂ (mk N) (dependent e (values F e f)) (system F e t i) = 0 := by
  rw [system_apply]
  refine (eval_specialize e t (mkₐ B N) _ _).trans ?_
  change aeval (assemble e (mk N ∘ t) _) (F i) = 0
  rw [ht,assemble_parts]
  exact zero F e f i

/-- Simplicity comes from the localization and the prescribed free lifts. -/
theorem reduced_unit :
    IsUnit (reducedMatrix (system F e t) N (dependent e (values F e f))).det := by
  rw [reduced_det,ht,assemble_parts]
  exact regular F e f

end SHIGURE.SmoothPatch
