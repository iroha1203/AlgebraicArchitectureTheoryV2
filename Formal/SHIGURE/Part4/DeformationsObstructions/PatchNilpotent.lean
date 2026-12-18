import Formal.SHIGURE.Part4.DeformationsObstructions.PatchLift
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartNewton

/-! # Lifting over a nilpotent ideal in Theorem 12.21(1) -/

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

include ht in
/-- Specifying the free lifts gives exactly one algebra map over any
nilpotent ideal, with no locality or finiteness assumption on R. -/
theorem nilpotent (hN : IsNilpotent N) :
    ∃! g : Chart F e →ₐ[B] R, (mkₐ B N).comp g = f ∧ free e (values F e g) = t :=
  lift_of_root F e f t ht (fun _ => (IsNilpotent.isUnit_quotient_mk_iff hN).mp)
    (nilpotent_lift _ hN _ (reduced_solution F e f t ht) (reduced_unit F e f t ht))

end SHIGURE.SmoothPatch
