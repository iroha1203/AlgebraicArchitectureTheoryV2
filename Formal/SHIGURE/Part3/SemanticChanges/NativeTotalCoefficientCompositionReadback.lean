import Formal.SHIGURE.Part3.SemanticChanges.TotalModificationTransport
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveTransport

/-! # Evaluate the original whole coefficient compositor before specializing a native realization -/

universe d hd j hj c hc

noncomputable section

namespace SHIGURE.SemanticChanges.TotalModificationTransport

open CategoryTheory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- Applying the total functor's composition comparison inverse keeps the original object. -/
private theorem mapCompIso_inv_app {J : Type j} [Category.{hj} J]
    {F G H : TheorySemantics.{j,hj,c,hc} J} (a : F ⟶ G) (b : G ⟶ H) (X : TotalCategory F) :
    (Pseudofunctor.CoGrothendieck.mapCompIso a b).inv.app X = 𝟙 _ := by
  unfold Pseudofunctor.CoGrothendieck.mapCompIso
  rfl

/-- The whole coefficient compositor includes the native coefficient
compositor at the same original theory index. -/
theorem coefficientComposition_hom {D : Type d} [Category.{hd} D]
    {J : Type j} [Category.{hj} J] (F : CoefficientTheoryFamily.{d,j,hd,hj,hc,c} D J)
    {R S T : D} (b : R ⟶ S) (c : S ⟶ T) (X : TotalCategory (F.obj ⟨R⟩)) :
    (((Pseudofunctor.CoGrothendieck.mapCompIso (F.map b.toLoc) (F.map c.toLoc)).symm ≪≫
        mapModificationIso (F.mapComp b.toLoc c.toLoc).symm).hom.app X) =
      (Pseudofunctor.CoGrothendieck.ι (F.obj ⟨T⟩) X.base).map
        ((F.coefficientComposition b c X.base).hom.app X.fiber) := by
  change (Pseudofunctor.CoGrothendieck.mapCompIso (F.map b.toLoc) (F.map c.toLoc)).inv.app X ≫
      (mapModificationIso (F.mapComp b.toLoc c.toLoc).symm).hom.app X = _
  rw [mapCompIso_inv_app, Category.id_comp]; rfl

/-- The complete chain comparison includes the original coefficient component at every vertex. -/
theorem coefficientComposition_nerve_component {D : Type d} [Category.{hd} D]
    {J : Type j} [Category.{hj} J] (F : CoefficientTheoryFamily.{d,j,hd,hj,hc,c} D J)
    {R S T : D} (b : R ⟶ S) (c : S ⟶ T) (n : ℕ)
    (X : ChangeNerveGroupoid (TotalCategory (F.obj ⟨R⟩)) n) (i : Fin (n + 1)) :
    let e := (Pseudofunctor.CoGrothendieck.mapCompIso (F.map b.toLoc) (F.map c.toLoc)).symm ≪≫
      mapModificationIso (F.mapComp b.toLoc c.toLoc).symm
    (((changeNerveMapIso e n).hom.app X).iso.app i).hom =
      (Pseudofunctor.CoGrothendieck.ι (F.obj ⟨T⟩) (X.of.obj i).base).map
        ((F.coefficientComposition b c (X.of.obj i).base).hom.app (X.of.obj i).fiber) := by
  let e := (Pseudofunctor.CoGrothendieck.mapCompIso (F.map b.toLoc) (F.map c.toLoc)).symm ≪≫
    mapModificationIso (F.mapComp b.toLoc c.toLoc).symm
  exact (changeNerveMapIso_component e n X i).trans (coefficientComposition_hom F b c (X.of.obj i))

end SHIGURE.SemanticChanges.TotalModificationTransport
