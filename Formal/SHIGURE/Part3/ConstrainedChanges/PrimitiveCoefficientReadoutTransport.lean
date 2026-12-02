import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveCoefficientReadout
import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveCoefficientRecordTransport
import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty

/-!
# Coefficient changes on the lawful part of a primitive presentation

Restricting the given structure pseudofunctor to a family of written Laws
preserves its original structure maps, unit and compositor. The carrier
comparison on every raw state identifies the two ways of changing coefficients.
-/

open CategoryTheory
open SHIGURE.SemanticChanges

universe b hb w hw

namespace SHIGURE.ConstrainedChanges.PrimitiveCoefficientReadoutTransport

variable {B : Type b} [Category.{hb} B]
  {W : Pseudofunctor (LocallyDiscrete B) Cat.{hw,w}}
  (P : W.ObjectProperty) [P.IsClosedUnderMapObj]

/-- Forget the Law proofs in each coefficient fiber, with the comparisons of the original action. -/
def forgetLaws : FamilyComparison P.fullsubcategory W :=
  FamilyComparison.ofStrong P.ι

/-- At every model map the restricted coefficient functor acts by the original functor. -/
theorem coefficient_map {a b : B} (f : a ⟶ b) {X Y : P.Obj ⟨a⟩} (g : X ⟶ Y) :
    ((P.fullsubcategory.map f.toLoc).toFunctor.map g).hom = (W.map f.toLoc).toFunctor.map g.hom := rfl

/-- The model unit has exactly the original unit as its underlying structure map. -/
theorem coefficient_unit (a : B) (X : P.Obj ⟨a⟩) :
    ((P.fullsubcategory.mapId ⟨a⟩).hom.toNatTrans.app X).hom = (W.mapId ⟨a⟩).hom.toNatTrans.app X.obj := rfl

/-- The model compositor has exactly the original compositor as its underlying structure map. -/
theorem coefficient_composition {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (X : P.Obj ⟨a⟩) :
    ((P.fullsubcategory.mapComp f.toLoc g.toLoc).hom.toNatTrans.app X).hom =
      (W.mapComp f.toLoc g.toLoc).hom.toNatTrans.app X.obj := rfl

/-- A square of raw states after coefficient change lifts to structure maps by the naturality
of the carrier display and its faithfulness in the new fiber. -/
theorem square_of_display {W₁ W₂ C₁ C₂ : Type*} [Category* W₁] [Category* W₂]
    [Category* C₁] [Category* C₂] (p₁ : W₁ ⥤ C₁) (p₂ : W₂ ⥤ C₂) [p₂.Faithful]
    (structures : W₁ ⥤ W₂) (carriers : C₁ ⥤ C₂) (δ : structures ⋙ p₂ ≅ p₁ ⋙ carriers)
    {X Y : W₁} {X' Y' : W₂} (l : X' ⟶ structures.obj X) (r : Y' ⟶ structures.obj Y)
    (g : X ⟶ Y) (g' : X' ⟶ Y') (u : p₁.obj X ⟶ p₁.obj Y) (u' : p₂.obj X' ⟶ p₂.obj Y')
    (old : p₁.map g = u) (new : p₂.map g' = u')
    (raw : p₂.map l ≫ δ.hom.app X ≫ carriers.map u ≫ δ.inv.app Y = u' ≫ p₂.map r) :
    l ≫ structures.map g = g' ≫ r := by
  apply p₂.map_injective
  rw [Functor.map_comp, Functor.map_comp, new, ← raw, ← old]
  have natural : p₂.map (structures.map g) ≫ δ.hom.app Y = δ.hom.app X ≫ carriers.map (p₁.map g) :=
    δ.hom.naturality g
  rw [← reassoc_of% natural, Iso.hom_inv_id_app]
  exact congrArg (p₂.map l ≫ ·) (Category.comp_id (p₂.map (structures.map g))).symm

end SHIGURE.ConstrainedChanges.PrimitiveCoefficientReadoutTransport
