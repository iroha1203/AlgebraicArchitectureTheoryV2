import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedCoherence

/-! # Identity routes under fully faithful evaluation -/

noncomputable section

namespace SHIGURE.SemanticChanges.EvaluatedTransport

open CategoryTheory

variable {X Y A B : Type*} [Category* X] [Category* Y] [Category* A] [Category* B]
  {E₀ : X ⥤ A} {E₁ : Y ⥤ B} {L : X ⥤ Y} {F : A ⥤ B}
  (faithful : E₁.FullyFaithful) (evaluation : L ⋙ E₁ ≅ E₀ ⋙ F)

/-- The left unit route is the lift of the left unitor of the original evaluation. -/
theorem lift_leftUnitor :
    Functor.leftUnitor L =
      lift faithful (paste (unit E₀) evaluation) evaluation (Functor.leftUnitor F) := by
  apply lift_unique
  apply Iso.ext
  apply NatTrans.ext
  funext x
  simp only [paste, unit, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.leftUnitor_hom_app, Functor.rightUnitor_inv_app,
    Functor.id_obj, Functor.comp_obj, Category.id_comp, Category.comp_id]
  rw [E₁.map_id, Category.id_comp, F.map_id, Category.comp_id]

/-- The right unit route is the lift of the right unitor of the original evaluation. -/
theorem lift_rightUnitor :
    Functor.rightUnitor L =
      lift faithful (paste evaluation (unit E₁)) evaluation (Functor.rightUnitor F) := by
  apply lift_unique
  apply Iso.ext
  apply NatTrans.ext
  funext x
  simp only [paste, unit, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.leftUnitor_hom_app, Functor.rightUnitor_hom_app, Functor.rightUnitor_inv_app,
    Functor.id_obj, Functor.id_map, Functor.comp_obj, Category.id_comp, Category.comp_id]
  rw [E₁.map_id, Category.id_comp]

end SHIGURE.SemanticChanges.EvaluatedTransport
