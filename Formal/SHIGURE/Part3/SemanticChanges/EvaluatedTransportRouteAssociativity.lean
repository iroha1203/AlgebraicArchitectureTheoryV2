import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedCoherence

/-! # Reassociation of three original evaluated routes -/

noncomputable section

namespace SHIGURE.SemanticChanges.EvaluatedTransport

open CategoryTheory

variable {V W X Y A B C D : Type*}
  [Category* V] [Category* W] [Category* X] [Category* Y]
  [Category* A] [Category* B] [Category* C] [Category* D]
  {E : V ⥤ A} {E₁ : W ⥤ B} {E₂ : X ⥤ C} {E₃ : Y ⥤ D}
  {L : V ⥤ W} {M : W ⥤ X} {N : X ⥤ Y}
  {F : A ⥤ B} {G : B ⥤ C} {H : C ⥤ D}

/-- Reassociation gives the same pasting of each original evaluation square. -/
theorem paste_associator
    (first : L ⋙ E₁ ≅ E ⋙ F) (second : M ⋙ E₂ ≅ E₁ ⋙ G) (third : N ⋙ E₃ ≅ E₂ ⋙ H) :
    Functor.isoWhiskerRight (Functor.associator L M N) E₃ ≪≫ paste first (paste second third) =
      paste (paste first second) third ≪≫ Functor.isoWhiskerLeft E (Functor.associator F G H) := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  simp only [paste, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.comp_obj, Functor.comp_map, Functor.map_comp,
    Category.id_comp, Category.comp_id, Category.assoc]
  rw [E₃.map_id, Category.id_comp]


/-- The actual reassociation of the original routes is the lift of the
same reassociation of their evaluated functors. -/
theorem lift_associator (faithful : E₃.FullyFaithful)
    (first : L ⋙ E₁ ≅ E ⋙ F) (second : M ⋙ E₂ ≅ E₁ ⋙ G) (third : N ⋙ E₃ ≅ E₂ ⋙ H) :
    Functor.associator L M N =
      lift faithful (paste (paste first second) third) (paste first (paste second third))
        (Functor.associator F G H) :=
  lift_unique faithful _ _ _ _ (paste_associator first second third)

end SHIGURE.SemanticChanges.EvaluatedTransport
