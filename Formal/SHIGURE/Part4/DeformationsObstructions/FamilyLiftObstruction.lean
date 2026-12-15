import Formal.SHIGURE.Part4.DeformationsObstructions.FamilyLiftFiber
import Formal.SHIGURE.Part4.HomologicalFoundations.LowExtResidual

/-!
# Formula (12.1) on the fiber of a represented chart

The point used in the class comes from the original realization or change.
It is defined even when the semantic fiber over the larger algebra is empty.
-/

noncomputable section
namespace SHIGURE.FamilyLift
universe u v w
variable {k A B R : Type u} [CommRing k] [CommRing A] [CommRing B] [CommRing R]
  [Algebra k A] [Algebra k B] [Algebra k R]
  {X : Type v} {Y : Type w} (π : B →ₐ[k] R)
  (e : (A →ₐ[k] B) ≃ X) (r : (A →ₐ[k] R) ≃ Y) (red : X → Y)
  (nat : ∀ f, r (π.comp f) = red (e f)) (y : Y)
  (hp : Function.Surjective π)

/-- The specified class at the given semantic datum, with the kernel as coefficients. -/
def obstruction :
    Cotangent.extGroup (CommAlgCat.of k A)
      (Cotangent.coefficients (CommAlgCat.of k A) (r.symm y) π hp) 1 :=
  Cotangent.specifiedExt (CommAlgCat.of k A) (r.symm y) π hp

include nat in
/-- The specified class vanishes exactly when there is a strict semantic lift. -/
theorem zero_iff (h : RingHom.ker π ^ 2 = ⊥) :
    obstruction π r y hp = 0 ↔ Nonempty (Solutions red y) := by
  rw [obstruction, Cotangent.specifiedExt_zero_iff _ _ _ _ h]
  let c := compare π e r red nat y
  exact ⟨fun ⟨g, hg⟩ => ⟨c ⟨g, hg⟩⟩, fun ⟨x⟩ =>
    ⟨(c.symm x).val, (c.symm x).property⟩⟩

end SHIGURE.FamilyLift
