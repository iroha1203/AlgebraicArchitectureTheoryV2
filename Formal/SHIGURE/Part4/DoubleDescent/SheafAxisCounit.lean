import Mathlib.CategoryTheory.Equivalence

/-! # Changing the direction of the field comparison in Theorem 10.6

## Implementation notes

The declaration presentation reads a whole sheaf model with a
quasi-inverse. Applying the original interpretation to the resulting
comparison yields the two counits and the initial restriction square.
This calculation does not require the equivalences to be strict.
-/

noncomputable section
namespace SHIGURE.SheafSupport
open CategoryTheory
universe u v w t a b c d
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
  {C' : Type a} [Category.{b} C'] {D' : Type c} [Category.{d} D']
  (B : C' ≌ D') (E : C ≌ D) {F : C' ⥤ C} {H : D' ⥤ D}
  (e : B.functor ⋙ H ≅ F ⋙ E.functor)

/-- Read the inverse square in the original realization categories. -/
theorem inverse_square (X : D') :
    E.functor.map ((Iso.compInverseIso (H := E)
      (Iso.isoInverseComp (G := B) e ≪≫
        (Functor.associator B.inverse F E.functor).symm)).hom.app X) =
      E.counit.app (H.obj X) ≫ H.map (B.counitInv.app X) ≫ e.hom.app (B.inverse.obj X) := by
  let g : H ≅ (B.inverse ⋙ F) ⋙ E.functor :=
    Iso.isoInverseComp (G := B) e ≪≫ (Functor.associator B.inverse F E.functor).symm
  change E.functor.map (E.inverse.map (g.hom.app X) ≫
    𝟙 _ ≫ E.unitInv.app (F.obj (B.inverse.obj X)) ≫ 𝟙 _) = _
  rw [Category.id_comp, Category.comp_id, Functor.map_comp, ← E.counit_app_functor]
  refine (E.counit_naturality (g.hom.app X)).trans ?_
  simp [g, Iso.isoInverseComp]

end SHIGURE.SheafSupport
