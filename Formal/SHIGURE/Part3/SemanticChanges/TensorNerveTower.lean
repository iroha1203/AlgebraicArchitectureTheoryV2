import Formal.SHIGURE.Part3.SemanticChanges.TensorNerveCoefficientCells
import Formal.SHIGURE.Part3.SemanticChanges.EvaluatedCoefficientNerve

/-! # Theorem 7.7. The native nerve compositor for arbitrary total evaluations -/

universe u j h v t w

noncomputable section

namespace SHIGURE.SemanticChanges.CoefficientTheoryFamily

open CategoryTheory EvaluatedTransport SHIGURE.ConstrainedChanges.NativeDecoratedTransport

open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {B : Type u} [Category.{v} B] {J : Type j} [Category.{h} J]
  (P : CoefficientTheoryFamily.{u,j,v,h,w,t} B J)
  {R S T : B} (b : R ⟶ S) (c : S ⟶ T)
  (n : ℕ) {X Y Z : Type*} [Category* X] [Category* Y] [Category* Z]

local notation "nerve" Q:max => ChangeNerveGroupoid (TotalCategory (P.obj ⟨Q⟩)) n
local notation "act" f:max => changeNerveMap (Pseudofunctor.CoGrothendieck.map (P.map (Quiver.Hom.toLoc f))) n
local notation "native" => totalCoefficientFamily P

/-- After evaluation, the two actual path stages use the original total comparison. -/
theorem nativeNerveTower {E : X ⥤ nerve R} {E₁ : Y ⥤ nerve S} {E₂ : Z ⥤ nerve T}
    {L : X ⥤ Y} {M : Y ⥤ Z} {D : X ⥤ nerve T}
    (l : L ⋙ E₁ ≅ E ⋙ act b) (m : M ⋙ E₂ ≅ E₁ ⋙ act c) (r : D ≅ E ⋙ act (b ≫ c)) :
    paste l m ≪≫ Functor.isoWhiskerLeft E
      ((changeNerveMapComp (Pseudofunctor.CoGrothendieck.map (P.map (Quiver.Hom.toLoc b))) (Pseudofunctor.CoGrothendieck.map (P.map (Quiver.Hom.toLoc c))) n).symm ≪≫
        changeNerveMapIso ((Pseudofunctor.CoGrothendieck.mapCompIso (P.map b.toLoc) (P.map c.toLoc)).symm ≪≫
          TotalModificationTransport.mapModificationIso (P.mapComp b.toLoc c.toLoc).symm) n) ≪≫ r.symm =
    readTower (changeNerveFamily native n) b.toLoc c.toLoc (E := E) l
      (Functor.associator L M E₂ ≪≫ Functor.isoWhiskerLeft L m ≪≫
        (Functor.associator L E₁ (act c)).symm) r :=
  readTower_nerve native n b.toLoc c.toLoc
    (L := L) (M := M) (E := E) (E₁ := E₁) (E₂ := E₂) (D := D)
    (γ := (Pseudofunctor.CoGrothendieck.mapCompIso (P.map b.toLoc) (P.map c.toLoc)).symm ≪≫
          TotalModificationTransport.mapModificationIso (P.mapComp b.toLoc c.toLoc).symm) l m r
    (CoefficientTheoryFamily.nativeTotalTower_eq P R b c)

end SHIGURE.SemanticChanges.CoefficientTheoryFamily
