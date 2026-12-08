import Formal.SHIGURE.Part3.SemanticChanges.EvaluatedTransportComparisonPasting

/-! # The inverse of a reflected comparison reflects the inverse of the original comparison -/

noncomputable section

namespace SHIGURE.SemanticChanges.EvaluatedTransport

open CategoryTheory

variable {X Y A B : Type*} [Category* X] [Category* Y] [Category* A] [Category* B]
  {E₀ : X ⥤ A} {E₁ : Y ⥤ B} {L R : X ⥤ Y} {M N : A ⥤ B}

/-- Reversing a lifted comparison keeps the same reverse semantic comparison and evaluation squares. -/
theorem lift_symm (faithful : E₁.FullyFaithful)
    (left : L ⋙ E₁ ≅ E₀ ⋙ M) (right : R ⋙ E₁ ≅ E₀ ⋙ N) (semantic : M ≅ N) :
    (lift faithful left right semantic).symm = lift faithful right left semantic.symm := by
  apply lift_unique
  apply Iso.ext
  apply NatTrans.ext
  funext x
  let a := lift faithful left right semantic
  have pasted : E₁.map (a.hom.app x) ≫ right.hom.app x =
      left.hom.app x ≫ semantic.hom.app (E₀.obj x) :=
    congrArg (fun e => e.hom.app x) (lift_paste faithful left right semantic)
  have originalInverse : a.hom.app x ≫ a.inv.app x = 𝟙 _ := (a.app x).hom_inv_id
  have semanticInverse : semantic.hom.app (E₀.obj x) ≫ semantic.inv.app (E₀.obj x) = 𝟙 _ :=
    (semantic.app (E₀.obj x)).hom_inv_id
  change E₁.map (a.inv.app x) ≫ left.hom.app x = right.hom.app x ≫ semantic.inv.app (E₀.obj x)
  apply (cancel_epi (E₁.map (a.hom.app x))).mp
  calc
    E₁.map (a.hom.app x) ≫ (E₁.map (a.inv.app x) ≫ left.hom.app x) = left.hom.app x := by
      rw [← Category.assoc, ← E₁.map_comp, originalInverse, E₁.map_id, Category.id_comp]
    _ = E₁.map (a.hom.app x) ≫ (right.hom.app x ≫ semantic.inv.app (E₀.obj x)) := by
      rw [← Category.assoc, pasted, Category.assoc, semanticInverse]
      exact (Category.comp_id (left.hom.app x)).symm

end SHIGURE.SemanticChanges.EvaluatedTransport
