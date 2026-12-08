import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveTransport

/-! # Pointwise comparison laws on whole nerves -/

universe u v w z a b c d

namespace SHIGURE.SemanticChanges

open CategoryTheory

variable {A : Type u} {B : Type v} {C : Type w} {D : Type z}
  [Category.{a} A] [Category.{b} B] [Category.{c} C] [Category.{d} D]

/-- The original three-step component law holds on each whole chain. -/
theorem changeNerveMap_comparison_assoc
    {F : A ⥤ B} {G : B ⥤ C} {H : C ⥤ D} {FG : A ⥤ C} {GH : B ⥤ D} {FGH : A ⥤ D}
    (left : F ⋙ G ≅ FG) (leftFinish : FG ⋙ H ≅ FGH)
    (right : G ⋙ H ≅ GH) (rightFinish : F ⋙ GH ≅ FGH)
    (assoc : ∀ X, H.map (left.hom.app X) ≫ leftFinish.hom.app X ≫ 𝟙 _ =
      right.hom.app (F.obj X) ≫ rightFinish.hom.app X)
    (n : ℕ) :
    Functor.isoWhiskerRight (changeNerveMapIso left n) (changeNerveMap H n) ≪≫
        changeNerveMapIso leftFinish n =
      Functor.associator (changeNerveMap F n) (changeNerveMap G n) (changeNerveMap H n) ≪≫
        (Functor.isoWhiskerLeft (changeNerveMap F n) (changeNerveMapIso right n) ≪≫
          changeNerveMapIso rightFinish n) := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  apply Core.hom_ext
  apply NatTrans.ext
  funext i
  change H.map (left.hom.app (X.of.obj i)) ≫ leftFinish.hom.app (X.of.obj i) =
    𝟙 _ ≫ (right.hom.app (F.obj (X.of.obj i)) ≫ rightFinish.hom.app (X.of.obj i))
  simpa only [Category.comp_id, Category.id_comp] using assoc (X.of.obj i)

/-- The original left unit component law holds on each whole chain. -/
theorem changeNerveMap_comparison_left_unit {I : A ⥤ A} {F : A ⥤ B}
    (unit : I ≅ 𝟭 A) (tower : I ⋙ F ≅ F)
    (left : ∀ X, tower.hom.app X ≫ 𝟙 _ = F.map (unit.hom.app X))
    (n : ℕ) :
    changeNerveMapIso tower n =
      Functor.isoWhiskerRight (changeNerveMapIso unit n) (changeNerveMap F n) ≪≫
        Functor.leftUnitor (changeNerveMap F n) := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  apply Core.hom_ext
  apply NatTrans.ext
  funext i
  change tower.hom.app (X.of.obj i) = F.map (unit.hom.app (X.of.obj i)) ≫ 𝟙 _
  simpa only [Category.comp_id] using left (X.of.obj i)

/-- The original right unit component law holds on each whole chain. -/
theorem changeNerveMap_comparison_right_unit {F : A ⥤ B} {I : B ⥤ B}
    (unit : I ≅ 𝟭 B) (tower : F ⋙ I ≅ F)
    (right : ∀ X, tower.hom.app X ≫ 𝟙 _ = unit.hom.app (F.obj X))
    (n : ℕ) :
    changeNerveMapIso tower n =
      Functor.isoWhiskerLeft (changeNerveMap F n) (changeNerveMapIso unit n) ≪≫
        Functor.rightUnitor (changeNerveMap F n) := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  apply Core.hom_ext
  apply NatTrans.ext
  funext i
  change tower.hom.app (X.of.obj i) = unit.hom.app (F.obj (X.of.obj i)) ≫ 𝟙 _
  simpa only [Category.comp_id] using right (X.of.obj i)

end SHIGURE.SemanticChanges
