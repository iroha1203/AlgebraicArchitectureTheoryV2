import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedEdgeTransport

/-! # Read long edges through the actual pasted evaluations of two functors -/

universe u v w z q r a b c d

namespace SHIGURE.SemanticChanges

open CategoryTheory

/-- A pasted evaluation of two actual transports reads the original long
edge after applying each original functor. -/
theorem evaluatedTransport_comp_edge
    {C : Type u} [Category.{v} C] {D : Type w} [Category.{z} D] {P : Type q} [Category.{r} P]
    {X : Type a} [Category.{b} X] {Y : Type c} [Category.{d} Y]
    {n : ℕ} (F : C ⥤ D) (G : D ⥤ P) {E : X ⥤ ChangeNerveGroupoid C n}
    {E' : Y ⥤ ChangeNerveGroupoid P n} {L : X ⥤ Y}
    (square : L ⋙ E' ≅ E ⋙ (changeNerveMap F n ⋙ changeNerveMap G n))
    (x : X) (i j : Fin (n + 1)) (h : i ≤ j) :
    let comparison := square.hom.app x
    changeNerveEdge (E'.obj (L.obj x)) i j h ≫ (comparison.iso.app j).hom =
      (comparison.iso.app i).hom ≫ G.map (F.map (changeNerveEdge (E.obj x) i j h)) := by
  dsimp only
  exact changeNerveEdge_comparison (C := P) (square.hom.app x) i j h

end SHIGURE.SemanticChanges
