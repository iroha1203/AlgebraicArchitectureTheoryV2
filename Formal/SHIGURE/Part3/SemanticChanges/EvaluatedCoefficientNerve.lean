import Formal.SHIGURE.Part3.SemanticChanges.EvaluatedCoefficientUnits
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedCoherence

/-! # Passing the coefficient readout through the whole nerve

## Implementation notes

Theorem 7.7 inserts the native unit and compositor vertex by vertex. Keep
the evaluation squares independent of the particular fixed fibers so the
same comparison is available after any sequence of changes.
-/

universe u v w z

noncomputable section

namespace SHIGURE.SemanticChanges.EvaluatedTransport

open CategoryTheory CategoryTheory.Bicategory

variable {B : Type u} [Category.{v} B]
  (F : Pseudofunctor (LocallyDiscrete B) Cat.{w,z})
  {a b c d : LocallyDiscrete B} {X : Type*} [Category* X]

variable (n : ℕ) {E : X ⥤ ChangeNerveGroupoid (F.obj a) n}
local notation "nerve[" f "]" => changeNerveMap (Cat.Hom.toFunctor (F.map f)) n

/-- The unit at every vertex gives the evaluated path unit. -/
theorem readUnit_nerve {I : X ⥤ ChangeNerveGroupoid (F.obj a) n}
    (i : I ≅ E ⋙ nerve[𝟙 a])
    {η : (F.map (𝟙 a)).toFunctor ≅ 𝟭 (F.obj a)}
    (cell : Cat.Hom.toNatIso (F.mapId a) = η) :
    i ≪≫ Functor.isoWhiskerLeft E (changeNerveMapIso η n ≪≫ changeNerveMapId _ n) ≪≫
      Functor.rightUnitor E =
    readUnit (changeNerveFamily F n) (a := a) (E := E) i := by
  rw [← cell]
  rfl

variable {Y Z : Type*} [Category* Y] [Category* Z]
  {L : X ⥤ Y} {M : Y ⥤ Z}
  {E₁ : Y ⥤ ChangeNerveGroupoid (F.obj b) n}
  {E₂ : Z ⥤ ChangeNerveGroupoid (F.obj c) n}

/-- The pasting at the path level is the composite of the native comparison
and the two evaluation squares, without any fullness assumption on evaluation. -/
theorem readTower_nerve (f : a ⟶ b) (g : b ⟶ c)
    {D : X ⥤ ChangeNerveGroupoid (F.obj c) n}
    (l : L ⋙ E₁ ≅ E ⋙ nerve[f]) (m : M ⋙ E₂ ≅ E₁ ⋙ nerve[g]) (r : D ≅ E ⋙ nerve[f ≫ g])
    {γ : (F.map f).toFunctor ⋙ (F.map g).toFunctor ≅ (F.map (f ≫ g)).toFunctor}
    (cell : (Cat.Hom.toNatIso (F.mapComp f g)).symm = γ) :
    paste l m ≪≫ Functor.isoWhiskerLeft E
      ((changeNerveMapComp (F.map f).toFunctor (F.map g).toFunctor n).symm ≪≫
        changeNerveMapIso γ n) ≪≫ r.symm =
    readTower (changeNerveFamily F n) f g (E := E) l
      (Functor.associator L M E₂ ≪≫ Functor.isoWhiskerLeft L m ≪≫
        (Functor.associator L E₁ nerve[g]).symm) r := by
  rw [← cell]
  apply Iso.ext
  apply NatTrans.ext
  funext x
  simp only [readTower, paste, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.assoc, Category.id_comp]
  rw [← Category.assoc _ _ (r.inv.app x)]
  rfl

end SHIGURE.SemanticChanges.EvaluatedTransport
