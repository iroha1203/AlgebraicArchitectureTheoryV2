import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveComparisonLaws

/-! # Apply the original base transport in the nerve comparison laws -/

universe u v w z a b c d

namespace SHIGURE.SemanticChanges

open CategoryTheory

variable {A : Type u} {B : Type v} {C : Type w} {D : Type z}
  [Category.{a} A] [Category.{b} B] [Category.{c} C] [Category.{d} D]

/-- Coefficient associativity on the whole nerve includes the transport at the original base law. -/
theorem changeNerveMap_comparison_assoc_of_target_eq
    {F : A ⥤ B} {G : B ⥤ C} {H : C ⥤ D} {FG : A ⥤ C} {GH : B ⥤ D}
    {T T' : A ⥤ D} (same : T = T')
    (left : F ⋙ G ≅ FG) (leftFinish : FG ⋙ H ≅ T)
    (right : G ⋙ H ≅ GH) (rightFinish : F ⋙ GH ≅ T')
    (assoc : ∀ X, H.map (left.hom.app X) ≫ leftFinish.hom.app X ≫
        eqToHom (Functor.congr_obj same X) =
      right.hom.app (F.obj X) ≫ rightFinish.hom.app X)
    (n : ℕ) :
    (Functor.isoWhiskerRight (changeNerveMapIso left n) (changeNerveMap H n) ≪≫
        changeNerveMapIso leftFinish n) ≪≫ eqToIso (congrArg (fun L => changeNerveMap L n) same) =
      Functor.associator (changeNerveMap F n) (changeNerveMap G n) (changeNerveMap H n) ≪≫
        (Functor.isoWhiskerLeft (changeNerveMap F n) (changeNerveMapIso right n) ≪≫
          changeNerveMapIso rightFinish n) := by
  subst T'
  simpa only [eqToIso_refl, Iso.trans_refl] using
    changeNerveMap_comparison_assoc left leftFinish right rightFinish (by
      intro X
      simpa only [eqToHom_refl] using assoc X) n

/-- The left unit of the complete nerve retains the base unit transport. -/
theorem changeNerveMap_comparison_left_unit_of_target_eq {I : A ⥤ A} {F F' : A ⥤ B}
    (same : F' = F) (unit : I ≅ 𝟭 A) (tower : I ⋙ F ≅ F')
    (left : ∀ X, tower.hom.app X ≫ eqToHom (Functor.congr_obj same X) = F.map (unit.hom.app X))
    (n : ℕ) :
    changeNerveMapIso tower n ≪≫ eqToIso (congrArg (fun L => changeNerveMap L n) same) =
      Functor.isoWhiskerRight (changeNerveMapIso unit n) (changeNerveMap F n) ≪≫
        Functor.leftUnitor (changeNerveMap F n) := by
  subst F'
  simpa only [eqToIso_refl, Iso.trans_refl] using
    changeNerveMap_comparison_left_unit unit tower (by
      intro X
      simpa only [eqToHom_refl] using left X) n

/-- The right unit of the complete nerve retains the base unit transport. -/
theorem changeNerveMap_comparison_right_unit_of_target_eq {F F' : A ⥤ B} {I : B ⥤ B}
    (same : F' = F) (unit : I ≅ 𝟭 B) (tower : F ⋙ I ≅ F')
    (right : ∀ X, tower.hom.app X ≫ eqToHom (Functor.congr_obj same X) = unit.hom.app (F.obj X))
    (n : ℕ) :
    changeNerveMapIso tower n ≪≫ eqToIso (congrArg (fun L => changeNerveMap L n) same) =
      Functor.isoWhiskerLeft (changeNerveMap F n) (changeNerveMapIso unit n) ≪≫
        Functor.rightUnitor (changeNerveMap F n) := by
  subst F'
  simpa only [eqToIso_refl, Iso.trans_refl] using
    changeNerveMap_comparison_right_unit unit tower (by
      intro X
      simpa only [eqToHom_refl] using right X) n

end SHIGURE.SemanticChanges
