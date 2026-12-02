import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveCoefficientReadoutTransport
import Formal.SHIGURE.Part3.SemanticChanges.CoefficientTheoryFamily

/-!
# Coefficient change at a specified theory

Evaluating the coefficient and theory actions of Setting 7.1 at one theory
gives a family with the original coefficient functors and their original
comparisons. Its restriction to lawful objects still acts on changes and
their comparison squares by those same functors.
-/

open CategoryTheory CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans
open SHIGURE.SemanticChanges

universe b hb j hj c hc

namespace SHIGURE.ConstrainedChanges.PrimitiveCoefficientTheoryEvaluation

variable {J : Type j} [Category.{hj} J]

/-- Evaluate a theory pseudofunctor, strong transformation, or modification at the specified theory. -/
def evaluate (T : J) : Pseudofunctor (Pseudofunctor (LocallyDiscrete Jᵒᵖ) Cat.{hc,c}) Cat.{hc,c} where
  obj U := U.obj ⟨Opposite.op T⟩
  map f := f.app ⟨Opposite.op T⟩
  map₂ α := α.as.app ⟨Opposite.op T⟩
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left f := by
    intro g h η
    let m := f.app ⟨Opposite.op T⟩ ◁ η.as.app ⟨Opposite.op T⟩
    change m = 𝟙 _ ≫ m ≫ 𝟙 _
    simp
  map₂_whisker_right η h := by
    let m := η.as.app ⟨Opposite.op T⟩ ▷ h.app ⟨Opposite.op T⟩
    change m = 𝟙 _ ≫ m ≫ 𝟙 _
    simp
  map₂_associator f g h := by
    let a := f.app ⟨Opposite.op T⟩
    let d := g.app ⟨Opposite.op T⟩
    let e := h.app ⟨Opposite.op T⟩
    change (α_ a d e).hom = 𝟙 _ ≫ (𝟙 (a ≫ d) ▷ e) ≫ (α_ a d e).hom ≫ (a ◁ 𝟙 (d ≫ e)) ≫ 𝟙 _
    simp
  map₂_left_unitor _ := by
    simp only [Iso.refl_hom, id_whiskerRight, Category.id_comp]
    rfl
  map₂_right_unitor _ := by
    simp only [Iso.refl_hom, whiskerLeft_id, Category.id_comp]
    rfl

variable {B : Type b} [Category.{hb} B] (F : CoefficientTheoryFamily.{b,j,hb,hj,hc,c} B J) (T : J)

/-- The original coefficient pseudofunctor evaluated at a theory, including its weak coherences. -/
def coefficientFiber : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c} := F.comp (evaluate T)

/-- Each fiber uses the specified theory and the original realization category. -/
theorem fiber_obj (a : B) : (coefficientFiber F T).obj ⟨a⟩ = F.fiber a T := rfl

/-- Every semantic morphism changes coefficients by the given functor of Setting 7.1. -/
theorem fiber_map {a b : B} (f : a ⟶ b) :
    ((coefficientFiber F T).map f.toLoc).toFunctor = F.coefficientChange f T := rfl

/-- The unit of the evaluated family is the original coefficient unit at every model. -/
theorem fiber_unit (a : B) (x : F.fiber a T) :
    ((coefficientFiber F T).mapId ⟨a⟩).hom.toNatTrans.app x = (F.coefficientUnit a T).hom.app x :=
  Category.comp_id _

/-- The family compositor has the original inverse coefficient composition as its component. -/
theorem fiber_composition {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (x : F.fiber a T) :
    ((coefficientFiber F T).mapComp f.toLoc g.toLoc).hom.toNatTrans.app x =
      (F.coefficientComposition f g T).inv.app x := Category.comp_id _

/-- The coefficient action on all changes and comparisons equals the given change transport. -/
theorem fiber_changes {a b : B} (f : a ⟶ b) :
    ((changeFamily (coefficientFiber F T)).map f.toLoc).toFunctor = F.changeTransport f T := rfl

/-- Forgetting the endpoint Laws before or after changing coefficients gives the same functor
on all changes, including every comparison of lawful arrows. -/
theorem lawful_changes (P : (coefficientFiber F T).ObjectProperty) [P.IsClosedUnderMapObj]
    {a b : B} (f : a ⟶ b) :
    ((changeFamily P.fullsubcategory).map f.toLoc).toFunctor ⋙ mapChanges (P.prop ⟨b⟩).ι =
      mapChanges (P.prop ⟨a⟩).ι ⋙ F.changeTransport f T := rfl

end SHIGURE.ConstrainedChanges.PrimitiveCoefficientTheoryEvaluation
