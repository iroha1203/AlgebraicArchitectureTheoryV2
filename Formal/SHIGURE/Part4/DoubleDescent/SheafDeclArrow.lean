import Formal.SHIGURE.Part4.DoubleDescent.DeclFieldsData
import Formal.SHIGURE.Part1.ContextSelectedVocabulary
import Mathlib.CategoryTheory.Pi.Basic

/-! # Primitive arrows with functorial input and output carriers -/

noncomputable section
namespace SHIGURE.DeclFields
open CategoryTheory DeclarationContext.Selected

universe u v w r t
variable {P : PrimitivePresentation.{u}} {C : Type v} [Category.{w} C]
  {U : DeclarationContext P}

/-- Present the retained sorts as a single indexing type for the product category. -/
abbrev slots (X : Family C U) : SortName U → C :=
  fun s => X s.val s.property

/-- An actual morphism of carrier families in the product category. -/
abbrev slotsMap {X Y : Family C U} (m : Maps X Y) : slots X ⟶ slots Y :=
  fun s => m s.val s.property

/-- An isomorphism of retained carriers, with its specified components. -/
def slotsIso {X Y : Family C U} (e : ∀ s h, X s h ≅ Y s h) : slots X ≅ slots Y where
  hom := slotsMap (fun s h => (e s h).hom)
  inv := slotsMap (fun s h => (e s h).inv)
  hom_inv_id := funext fun s => (e s.val s.property).hom_inv_id
  inv_hom_id := funext fun s => (e s.val s.property).inv_hom_id

variable {D : Type r} [Category.{t} D] (d : Declaration P)
  (F G : (SortName (scope d) → C) ⥤ D)

/-- A named arrow, with preservation given by its commuting square. -/
def arrowField : Field.{u,v,w,t} C d where
  Value X := F.obj (slots X) ⟶ G.obj (slots X)
  Pres a b h := a ≫ G.map (slotsMap h) = F.map (slotsMap h) ≫ b
  identity {X} a := by
    change a ≫ G.map (𝟙 (slots X)) = F.map (𝟙 (slots X)) ≫ a
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  compose {X Y Z a b c f g} hf hg := by
    change a ≫ G.map (slotsMap f ≫ slotsMap g) = F.map (slotsMap f ≫ slotsMap g) ≫ c
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, ← Category.assoc,
      hf, Category.assoc, hg, Category.assoc]

end SHIGURE.DeclFields
