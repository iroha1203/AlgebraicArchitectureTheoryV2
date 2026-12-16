import Formal.SHIGURE.Part4.DeformationsObstructions.ConditionalLiftAbsolute
import Formal.SHIGURE.Part4.DeformationsObstructions.FamilyLiftNatural
import Formal.SHIGURE.Part4.DeformationsObstructions.FamilyLiftObstruction

/-!
# Varying the coefficient point and the endpoint identification together

The original translation and the external theory isomorphism label a
component. Within that component, the entire coefficient map and every
forward and inverse entry must reduce to the given data.
-/

noncomputable section
namespace SHIGURE.ConditionalLift
open ConstrainedChanges FamilyLift
universe u

variable {R A S U V : Type u} [CommRing R] [CommRing A] [CommRing S] [CommRing U] [CommRing V]
  [Algebra R A] [Algebra R S] [Algebra R U] [Algebra R V]
  (C : PolynomialEvaluationChart A) (π : S →ₐ[R] U) (y : Total C R U)

/-- The two independent reduction conditions of the marked conditional chart. -/
theorem reduce_iff (x : Total C R S) :
    push C π x = y ↔ π.comp x.1 = y.1 ∧ ∀ j, π (x.2.val j) = y.2.val j := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩
  · rintro ⟨f, z⟩
    exact total_ext C f (funext z)


/-- Theorem 12.2 for all the coordinates of one component in Corollary 8.9. -/
def lifts :
    Points π (absolute C) y ≃ Solutions (push C π) y :=
  FamilyLift.compare π (absolute C) (absolute C) (push C π) (absolute_natural C π) y

/-- Scalar extension of a lift acts on the coefficient point and the two matrices. -/
theorem natural (π' : V →ₐ[R] U) (b : S →ₐ[R] V) (hb : π'.comp b = π)
    (q : Points π (absolute C) y) :
    (lifts C π' y (mapPoint π π' b hb (absolute C) y q)).val =
      push C b (lifts C π y q).val :=
  absolute_natural C b q.val

/-- The obstruction uses the algebra over the fixed data, so in particular the
candidate coefficient point is not held fixed in the deformation problem. -/
theorem zero_iff (hp : Function.Surjective π) (h : RingHom.ker π ^ 2 = ⊥) :
    obstruction π (absolute C) y hp = 0 ↔ Nonempty (Solutions (push C π) y) :=
  FamilyLift.zero_iff π (absolute C) (absolute C) (push C π)
    (absolute_natural C π) y hp h

end SHIGURE.ConditionalLift
