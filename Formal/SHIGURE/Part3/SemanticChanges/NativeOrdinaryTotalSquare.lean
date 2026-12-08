import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorTotalConsumers

/-! # Commuting ordinary row squares on the whole total category -/

noncomputable section

namespace SHIGURE.SemanticChanges.NativeFixedReduct
open CategoryTheory CategoryTheory.Bicategory Opposite
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- The original row composition equality supplies the corresponding whole total square. -/
theorem ordinaryTotalSquare {I : Type*} [Category I]
    {A B C D : Iᵒᵖ ⥤ Cat} {top : A ⟶ B} {right : B ⟶ D} {left : A ⟶ C} {bottom : C ⟶ D}
    (square : top ≫ right = left ≫ bottom) :
    Pseudofunctor.CoGrothendieck.map (ordinaryChange top) ⋙
        Pseudofunctor.CoGrothendieck.map (ordinaryChange right) =
      Pseudofunctor.CoGrothendieck.map (ordinaryChange left) ⋙
        Pseudofunctor.CoGrothendieck.map (ordinaryChange bottom) := by
  calc
    _ = Pseudofunctor.CoGrothendieck.map (ordinaryChange (top ≫ right)) := by
      rw [ordinary_change_comp, Pseudofunctor.CoGrothendieck.map_comp_eq]
    _ = Pseudofunctor.CoGrothendieck.map (ordinaryChange (left ≫ bottom)) := by rw [square]
    _ = _ := by rw [ordinary_change_comp, Pseudofunctor.CoGrothendieck.map_comp_eq]

end SHIGURE.SemanticChanges.NativeFixedReduct
