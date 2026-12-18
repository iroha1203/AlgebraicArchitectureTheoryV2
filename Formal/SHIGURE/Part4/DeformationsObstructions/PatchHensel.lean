import Formal.SHIGURE.Part4.DeformationsObstructions.PatchLift
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartComplete

/-! # Hensel and complete local lifting in Theorem 12.21(2) -/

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
open IsLocalRing
variable [IsLocalRing R]

include ht

/-- Even for a non-nilpotent ideal the entire prescribed map lifts
uniquely once the free coordinates have been lifted. -/
theorem hensel (h : Hensel R) (hN : N ≤ maximalIdeal R) :
    ∃! g : Chart F e →ₐ[B] R, (mkₐ B N).comp g = f ∧ free e (values F e g) = t := by
  refine lift_of_root F e f t ht ?_ (local_lift _ h hN _
    (reduced_solution F e f t ht) (reduced_unit F e f t ht))
  intro x hx
  apply (residue_ne_zero_iff_isUnit x).mp
  apply isUnit_iff_ne_zero.mp
  have h' := hx.map (Ideal.Quotient.factor hN)
  rw [factor_mk] at h'
  exact h'

/-- At a complete local ring use the multivariate Hensel property
from Lemma C.12. -/
theorem complete [IsAdicComplete (maximalIdeal R) R] (hN : N ≤ maximalIdeal R) :
    ∃! g : Chart F e →ₐ[B] R, (mkₐ B N).comp g = f ∧ free e (values F e g) = t :=
  hensel F e f t ht (hensel_of_bijective (AdicCompletion.of_bijective (maximalIdeal R) R)) hN

end SHIGURE.SmoothPatch
