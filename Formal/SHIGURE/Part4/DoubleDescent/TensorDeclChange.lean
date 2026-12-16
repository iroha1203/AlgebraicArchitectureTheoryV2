import Formal.SHIGURE.Part4.DoubleDescent.TensorDeclField

/-!
# Transport of tensor relations and partial operations in Theorem 10.3

## Implementation notes

Postcomposing the domain inclusion with an isomorphism already represents
the image submodule. Keeping this representative avoids choosing a new
image object and lets the identity on the domain witness both diagrams.
-/

noncomputable section
namespace SHIGURE.TensorDecl
open AlgebraicGeometry CategoryTheory DeclarationContext.Selected DeclFields

universe u
variable {P : PrimitivePresentation.{u}}

/-- Transport the inclusion and the value of a guarded field along the carrier isomorphisms. -/
def guardedChange (S : Scheme.{u}) (d : Declaration P)
    (F G : (SortName (scope d) → QC S) ⥤ S.Modules) : Change (guarded S d F G) where
  move {X Y} e a := by
    change PartialValue (F.obj (slots X)) (G.obj (slots X)) at a
    exact ⟨a.domain, a.incl ≫ (F.mapIso (slotsIso e)).hom,
      (mono_comp_iff_of_mono a.incl (F.mapIso (slotsIso e)).hom).mpr a.mono,
      a.value ≫ (G.mapIso (slotsIso e)).hom⟩
  forward e a := by
    exact ⟨𝟙 _, (Category.id_comp _).symm, (Category.id_comp _).symm⟩
  backward {X Y} e a := by
    change PartialValue (F.obj (slots X)) (G.obj (slots X)) at a
    refine ⟨𝟙 _, ?_, ?_⟩
    · change (a.incl ≫ F.map (slotsIso e).hom) ≫ F.map (slotsIso e).inv = 𝟙 _ ≫ a.incl
      rw [Category.assoc, Iso.map_hom_inv_id, Category.comp_id, Category.id_comp]
    · change (a.value ≫ G.map (slotsIso e).hom) ≫ G.map (slotsIso e).inv = 𝟙 _ ≫ a.value
      rw [Category.assoc, Iso.map_hom_inv_id, Category.comp_id, Category.id_comp]

end SHIGURE.TensorDecl
