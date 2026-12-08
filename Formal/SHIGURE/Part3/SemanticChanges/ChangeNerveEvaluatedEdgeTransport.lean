import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveTransport

/-! # Read the original long edge through an evaluated transport square -/

universe u v w z a b c d

namespace SHIGURE.SemanticChanges

open CategoryTheory

/-- After reading a transported path through its actual evaluation square,
the edge between any two vertices is the native image of the original composite. -/
theorem evaluatedTransport_edge {C : Type u} [Category.{v} C] {D : Type w} [Category.{z} D]
    {X : Type a} [Category.{b} X] {Y : Type c} [Category.{d} Y]
    {n : ℕ} (F : C ⥤ D) {E : X ⥤ ChangeNerveGroupoid C n}
    {E' : Y ⥤ ChangeNerveGroupoid D n} {L : X ⥤ Y}
    (square : L ⋙ E' ≅ E ⋙ changeNerveMap F n)
    (x : X) (i j : Fin (n + 1)) (h : i ≤ j) :
    let comparison := square.hom.app x
    changeNerveEdge (E'.obj (L.obj x)) i j h ≫ (comparison.iso.app j).hom =
      (comparison.iso.app i).hom ≫ F.map (changeNerveEdge (E.obj x) i j h) := by
  dsimp only
  exact changeNerveEdge_comparison (C := D) (square.hom.app x) i j h

end SHIGURE.SemanticChanges
