import Formal.SHIGURE.Part4.DeformationsObstructions.FamilyLiftFiber

/-!
# Naturality under maps of coefficient extensions

Compute the semantic map by the given scalar extension. Its restriction
to a fiber follows from the three naturality squares by cancellation.
-/

noncomputable section
namespace SHIGURE.FamilyLift
universe u v w t
variable {k A B R C : Type u} [CommRing k] [CommRing A] [CommRing B] [CommRing R]
  [CommRing C] [Algebra k A] [Algebra k B] [Algebra k R] [Algebra k C]
  {X : Type v} {Y : Type w} {Z : Type t}
  (π : B →ₐ[k] R) (π' : C →ₐ[k] R) (g : B →ₐ[k] C) (hg : π'.comp g = π)
  (e : (A →ₐ[k] B) ≃ X) (e' : (A →ₐ[k] C) ≃ Z) (r : (A →ₐ[k] R) ≃ Y)
  (red : X → Y) (red' : Z → Y) (push : X → Z)
  (nat : ∀ f, r (π.comp f) = red (e f)) (nat' : ∀ f, r (π'.comp f) = red' (e' f))
  (ng : ∀ f, e' (g.comp f) = push (e f)) (y : Y)

/-- Scalar extension of point lifts over the fixed reduction. -/
def mapPoint (f : Points π r y) : Points π' r y :=
  ⟨g.comp f.val, by rw [← AlgHom.comp_assoc, hg, f.property]⟩

include hg nat nat' ng in
/-- The semantic triangle is forced by the three chart comparisons. -/
theorem triangle (x : X) : red' (push x) = red x := by
  obtain ⟨f, rfl⟩ := e.surjective x
  rw [← ng, ← nat', ← AlgHom.comp_assoc, hg, nat]

/-- Restrict the actual semantic operation to the fiber. -/
def mapSolution (x : Solutions red y) : Solutions red' y :=
  ⟨push x.val, (triangle π π' g hg e e' r red red' push nat nat' ng x.val).trans x.property⟩

/-- The two routes from a point to an extended semantic lift agree. -/
theorem natural (f : Points π r y) :
    compare π' e' r red' nat' y (mapPoint π π' g hg r y f) =
      mapSolution π π' g hg e e' r red red' push nat nat' ng y
        (compare π e r red nat y f) :=
  Subtype.ext (ng f.val)

/-- The inverse correspondence also commutes with every coefficient map. -/
theorem symm_natural (x : Solutions red y) :
    (compare π' e' r red' nat' y).symm
      (mapSolution π π' g hg e e' r red red' push nat nat' ng y x) =
    mapPoint π π' g hg r y ((compare π e r red nat y).symm x) := by
  apply (compare π' e' r red' nat' y).injective
  rw [Equiv.apply_symm_apply, natural π π' g hg e e' r red red' push nat nat' ng,
    Equiv.apply_symm_apply]

end SHIGURE.FamilyLift
