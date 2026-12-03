import Formal.SHIGURE.Part3.SemanticChanges.OriginalPartIINativeReferencedRows
import Mathlib.CategoryTheory.Bicategory.Grothendieck

/-! The canonical base of fixed Law models and coefficient identifications. -/

open CategoryTheory CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe bu bv iu iv cu cv

noncomputable section

namespace SHIGURE.SemanticChanges.OriginalPartII

variable {B : Type bu} [Category.{bv} B] {I : Type iu} [Category.{iv} I]
variable (D : TheoryRows.{bu,bv,iu,iv,cu,cv} B I) (r : I)

/-- A coefficient object with one genuine fixed Law model at that coefficient. -/
def PointedBase := Pseudofunctor.Grothendieck (D.coeff r)

namespace PointedBase

abbrev point (a : PointedBase D r) : Pseudofunctor.Grothendieck (D.coeff r) := a

/-- Arrows retain the whole fixed model up to isomorphism after actual
coefficient change. Their law is inherited from the original scalar
unit and tower, rather than imposed on a family of chosen points. -/
instance : Category (PointedBase D r) where
  Hom a b := {f : point D r a ⟶ point D r b // IsIso f.fiber}
  id a := ⟨𝟙 (point D r a), by
    change IsIso (((D.coeff r).mapId (.mk (point D r a).base)).hom.toNatTrans.app (point D r a).fiber)
    infer_instance⟩
  comp f g := ⟨f.val ≫ g.val, by
    letI := f.property
    letI := g.property
    change IsIso (_ ≫ _ ≫ _)
    infer_instance⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

/-- Underlying coefficient object and map. -/
def coefficient : PointedBase D r ⥤ B where
  obj a := (point D r a).base
  map f := f.val.base
  map_id _ := rfl
  map_comp _ _ := rfl

/-- An arrow that sends the retained model to its literal coefficient
image is always present, including for an arbitrary initial retained model. -/
def imageArrow (a : PointedBase D r) {b : B} (f : (coefficient D r).obj a ⟶ b) :
    a ⟶ (show PointedBase D r from ⟨b, ((D.coeff r).map f.toLoc).toFunctor.obj (point D r a).fiber⟩) :=
  ⟨⟨f, 𝟙 _⟩, inferInstance⟩

end PointedBase

/-- Keep the original model and pullback rows over every pointed coefficient. -/
def pointedRows : TheoryRows.{max bu cu,max bv cv,iu,iv,cu,cv} (PointedBase D r) I where
  coeff x := Pseudofunctor.comp (CategoryTheory.Functor.toPseudoFunctor (PointedBase.coefficient D r))
    (D.coeff x)
  pull a {_x _y} h := D.pull (PointedBase.point D r a).base h
  pull_id a x := D.pull_id (PointedBase.point D r a).base x
  pull_comp a {_x _y _z} f g := D.pull_comp (PointedBase.point D r a).base f g
  square {a b} f {x y} h := by
    change D.pull (PointedBase.point D r a).base h ≫ (D.coeff y).map f.val.base.toLoc =
      (D.coeff x).map f.val.base.toLoc ≫ D.pull (PointedBase.point D r b).base h
    exact D.square f.val.base h

/-- The retained model is the actual point in the coefficient model category.
Identity and composition are the Grothendieck identity and composition. -/
def pointedReference : ReferenceSection (r := r) (pointedRows D r) where
  value a := (PointedBase.point D r a).fiber
  image f := by
    letI := f.property
    exact asIso f.val.fiber
  unit a := by
    simp [pointedRows, PointedBase.coefficient, Pseudofunctor.comp, Functor.toPseudoFunctor,
      Pseudofunctor.Grothendieck.categoryStruct]
    rfl
  comp f g := by
    simp [pointedRows, PointedBase.coefficient, Pseudofunctor.comp, Functor.toPseudoFunctor,
      Pseudofunctor.Grothendieck.categoryStruct]
    rfl

/-- Pointing changes neither the original unit rectangle nor its proof. -/
theorem pointedRowsUnit (h : ∀ b, D.UnitNatural b) (a : PointedBase D r) :
    (pointedRows D r).UnitNatural a := by
  intro x y f
  simpa [TheoryRows.UnitAt, pointedRows, PointedBase.coefficient, Pseudofunctor.comp,
    Functor.toPseudoFunctor, PrelaxFunctor.map₂_eqToHom] using h (PointedBase.point D r a).base f

/-- Pointing changes neither the original scalar tower rectangle nor its proof. -/
theorem pointedRowsComp
    (h : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), D.CompNatural f g)
    {a b c : PointedBase D r} (f : a ⟶ b) (g : b ⟶ c) :
    (pointedRows D r).CompNatural f g := by
  intro x y p
  simpa [TheoryRows.CompAt, TheoryRows.comp_square, pointedRows, PointedBase.coefficient,
    Pseudofunctor.comp, Functor.toPseudoFunctor, PrelaxFunctor.map₂_eqToHom] using
    h f.val.base g.val.base p

end SHIGURE.SemanticChanges.OriginalPartII
