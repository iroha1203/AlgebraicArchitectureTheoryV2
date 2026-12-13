import Formal.SHIGURE.Part3.SemanticChanges.OriginalSupportReflection
import Formal.SHIGURE.Part3.SemanticChanges.TheorySemanticsAssembly
import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty

/-! # Restricting both axes of Setting 7.1 to full subcategories

Preservation of the object predicates on each axis suffices. Forgetting
the predicates reflects equality of functors and equality of morphisms.
Thus the interchange, unit and composition squares use the original cells.
-/

open CategoryTheory CategoryTheory.Bicategory

universe bu bv iu iv cu cv
noncomputable section
namespace SHIGURE.SemanticChanges.TheoryRows

variable {B : Type bu} {I : Type iu} [Category.{bv} B] [Category.{iv} I]
  (D : TheoryRows.{bu,bv,iu,iv,cu,cv} B I)
  (P : ∀ X, (D.coeff X).ObjectProperty) [∀ X, (P X).IsClosedUnderMapObj]
  (closed : ∀ (R : B) {X Y : I} (i : X ⟶ Y) (A : (P X).Obj (.mk R)),
    (P Y).prop (.mk R) ((D.pull R i).toFunctor.obj A.obj))

open TensorTheory.Specified.RawCompletion (supportFunctor_ext)

/-- Restrict the actual pullback at one coefficient object, keeping all arrows. -/
def fullPull (R : B) {X Y : I} (i : X ⟶ Y) :
    (P X).Obj (.mk R) ⥤ (P Y).Obj (.mk R) :=
  ((P Y).prop (.mk R)).lift (((P X).prop (.mk R)).ι ⋙ (D.pull R i).toFunctor)
    (closed R i)

/-- Form both rows of the restricted family without replacing coefficient isomorphisms. -/
def fullRows : TheoryRows.{bu,bv,iu,iv,cu,cv} B I where
  coeff X := (P X).fullsubcategory
  pull R {_ _} i := (D.fullPull P closed R i).toCatHom
  pull_id R X := by
    apply Cat.ext
    apply supportFunctor_ext ((P X).prop (.mk R))
    exact congrArg (fun F => ((P X).prop (.mk R)).ι ⋙ Cat.Hom.toFunctor F) (D.pull_id R X)
  pull_comp R {X Y Z} i j := by
    apply Cat.ext
    apply supportFunctor_ext ((P Z).prop (.mk R))
    exact congrArg (fun F => ((P X).prop (.mk R)).ι ⋙ Cat.Hom.toFunctor F) (D.pull_comp R i j)
  square {R S} f {X Y} i := by
    apply Cat.ext
    apply supportFunctor_ext ((P Y).prop (.mk S))
    exact congrArg (fun F => ((P X).prop (.mk R)).ι ⋙ Cat.Hom.toFunctor F) (D.square f i)

/-- Faithfulness identifies the coefficient unit with the original unit at every model. -/
theorem fullRows_unitNatural (unit : ∀ R, D.UnitNatural R) (R : B) :
    (D.fullRows P closed).UnitNatural R := by
  intro X Y i
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext M
  apply ((P Y).prop (.mk R)).ι.map_injective
  have h := congrArg (fun t => t.toNatTrans.app M.obj) (unit R i)
  simpa only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.eqToHom_app,
    Functor.map_comp, eqToHom_map] using h

/-- The original coefficient compositor still commutes with all permitted theory arrows. -/
theorem fullRows_compNatural
    (comp : ∀ {R S T : B} (f : R ⟶ S) (g : S ⟶ T), D.CompNatural f g)
    {R S T : B} (f : R ⟶ S) (g : S ⟶ T) :
    (D.fullRows P closed).CompNatural f g := by
  intro X Y i
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext M
  apply ((P Y).prop (.mk T)).ι.map_injective
  have h := congrArg (fun t => t.toNatTrans.app M.obj) (comp f g i)
  simpa only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.eqToHom_app,
    Functor.map_comp, eqToHom_map] using h

end SHIGURE.SemanticChanges.TheoryRows
