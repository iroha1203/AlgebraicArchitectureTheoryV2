import Formal.SHIGURE.Part4.DoubleDescent.TensorRetainRead

/-! # Comparison of declaration functors on tensor models in Definition 10.4 -/

noncomputable section
namespace SHIGURE.TensorBridge
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  DeclarationContext.Selected DeclFields TensorDecl
open SheafBridge (includeSort retained)
universe u v w t a b c d
variable {S : Scheme.{u}} {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}

/-- The actual restriction agrees with field restriction on all linear arrows. -/
theorem keep_fields (S : Scheme.{u}) (h : V ≤ U) :
    keep h S ⋙ fields S V = fields S U ⋙ res (rules S P) h := by
  refine CategoryTheory.Functor.ext (fun X => decompose_keep h X) ?_
  intro X Y m
  apply DeclFields.hom_ext
  intro s hs
  let π := atSort (R := rules S P) (U := V) s hs
  change π.map ((keep h S ⋙ fields S V).map m) = π.map (eqToHom (decompose_keep h X) ≫
    (fields S U ⋙ res (rules S P) h).map m ≫ eqToHom (decompose_keep h Y).symm)
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

end SHIGURE.TensorBridge
