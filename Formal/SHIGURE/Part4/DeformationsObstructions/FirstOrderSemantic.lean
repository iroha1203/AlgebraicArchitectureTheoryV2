import Formal.SHIGURE.Part4.DeformationsObstructions.FirstOrderFiber
import Formal.SHIGURE.Part4.DeformationsObstructions.FamilyLiftFiber

/-!
# First-order deformations in marked coordinates

The same two chart equivalences as in Theorem 12.2 are used at the field
and at its dual numbers. The independently specified semantic reduction
fixes the whole original marked datum.
-/

noncomputable section
namespace SHIGURE.FirstOrder
open MvPolynomial Jet RationalPoint
universe u v w
variable {k ι : Type u} {J : Type*} [Field k] [Fintype ι]
  (x : ι → k) (I : Ideal (MvPolynomial ι k)) (f : J → MvPolynomial ι k)
  (hx : I ≤ pointIdeal x) (hf : localIdeal x (Ideal.span (Set.range f)) = localIdeal x I)
  {X : Type v} {Y : Type w}
  (e : ((MvPolynomial ι k ⧸ I) →ₐ[k] RingAt k 2) ≃ X)
  (r : ((MvPolynomial ι k ⧸ I) →ₐ[k] k) ≃ Y)
  (red : X → Y) (nat : ∀ g, r ((origin k 2 (by decide)).comp g) = red (e g))

/-- Theorem 12.4 for any represented semantic chart of Setting 12.1. -/
def semantic :
    Directions x f ≃ FamilyLift.Solutions red (r (point x I hx)) := by
  let c := FamilyLift.compare (origin k 2 (by decide)) e r red nat (r (point x I hx))
  exact (tangent x I f hx hf).trans
    ((Equiv.subtypeEquiv (Equiv.refl _) (fun g => by
      change _ ↔ (origin k 2 (by decide)).comp g = r.symm (r (point x I hx))
      rw [Equiv.symm_apply_apply])).trans c)

/-- Reading the actual chart coordinate retrieves the original value
plus the indicated direction times the infinitesimal. -/
theorem semantic_coordinate (v : Directions x f) (i : ι) :
    e.symm (semantic x I f hx hf e r red nat v).val (Ideal.Quotient.mk I (MvPolynomial.X i)) =
      jet (x i) (v.val i) := by
  change e.symm (e (realize x I f hx hf v).val) _ = _
  rw [Equiv.symm_apply_apply]
  exact realize_X x I f hx hf v i

end SHIGURE.FirstOrder
