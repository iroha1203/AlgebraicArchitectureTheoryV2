import Formal.SHIGURE.Part4.DeformationsObstructions.PatchReduced

/-! # Recovering a point from a lifted root in Theorem 12.21 -/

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

/-- A lifted root makes the chosen determinant a unit in the test ring. -/
theorem lifted_unit (hu : ∀ x : R, IsUnit (mk N x) → IsUnit x)
    (z : Fin n → R) (hz : mk N ∘ z = dependent e (values F e f)) :
    IsUnit (minor F e (assemble e t z)) := by
  rw [← system_det]
  apply hu
  rw [reduce_det,hz]
  exact reduced_unit F e f t ht

/-- Reduction restores the entire given tuple, including the free part. -/
theorem recover (z : Fin n → R) (hz : mk N ∘ z = dependent e (values F e f)) :
    mk N ∘ assemble e t z = values F e f := by
  rw [← assemble_parts e (mk N ∘ assemble e t z)]
  have a : free e (mk N ∘ assemble e t z) = mk N ∘ free e (assemble e t z) := rfl
  have b : dependent e (mk N ∘ assemble e t z) = mk N ∘ dependent e (assemble e t z) := rfl
  rw [a,b,free_assemble,dependent_assemble,ht,hz,assemble_parts]

end SHIGURE.SmoothPatch
