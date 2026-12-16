import Formal.SHIGURE.Part4.DoubleDescent.DeclFieldsData

/-! # The presheaf of primitive interpretations on closed contexts -/

noncomputable section
namespace SHIGURE.DeclFields
open CategoryTheory DeclarationContext
universe u v w t
variable {P : PrimitivePresentation.{u}} {C : Type v} [Category.{w} C]
variable (R : Rules.{u,v,w,t} P C) {U V W : DeclarationContext P}

/-- Restrict the fields and maps, keeping the full carriers on retained sorts. -/
def res (g : V ≤ U) : Model R U ⥤ Model R V where
  obj A := ⟨cut g A.carrier, fun d h => A.value d (g h)⟩
  map f := ⟨fun s h => f.app s (g h), fun d h => f.pres d (g h)⟩

/-- The identity and composition comparisons are literal equalities. -/
def presheaf : (DeclarationContext P)ᵒᵖ ⥤ Cat.{max u w, max u v t} where
  obj U := Cat.of (Model R U.unop)
  map f := (res R (leOfHom f.unop)).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The comparison to the descent category of Definition 10.2. -/
def comparison (K : DeclarationCover U) :
    Model R U ⥤ Inclusion.Data (presheaf R) K.piece :=
  Inclusion.comparison (presheaf R) (X := U) (U := K.piece) K.subset

/-- Each component is the actual restriction functor. -/
theorem comparison_project (K : DeclarationCover U) (i : K.Index) :
    comparison R K ⋙ Inclusion.Data.project i = res R (K.subset i) := rfl

end SHIGURE.DeclFields
