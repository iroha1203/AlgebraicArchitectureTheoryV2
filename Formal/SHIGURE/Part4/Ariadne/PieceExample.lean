import Formal.SHIGURE.Part4.Ariadne.PieceAction
import Formal.SHIGURE.Part4.Ariadne.CellDiagramCoverExample
import Formal.SHIGURE.Part4.Ariadne.AdjustmentExample

/-! # Restricted repairs and discarded coordinates in Construction 11.2 -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample
universe u
variable {G : Type u} [CommGroup G]

/-- On the subpresentation missing the three-cell, the same correction works. -/
theorem local_equation (g : G) :
    boundary.d1 (selection G) (boundary.cut1 (selection G) (rightOnly g)) =
      -boundary.delta (frame g) := by
  rw [Closed.d1_cut, right_equation, map_neg]
  rfl

/-- This equation also corrects the actual retained operations. -/
theorem local_repaired (g : G) (f : boundary.faces) :
    Operations.path (boundary.adjusted (selection G)
      (boundary.cut1 (selection G) (rightOnly g))) (cells.left f.val) ≫
      arrow ((frame g).compare f.val) =
    Operations.path (boundary.adjusted (selection G)
      (boundary.cut1 (selection G) (rightOnly g))) (cells.right f.val) :=
  (boundary.adjusted_iff (frame g) _).mpr (local_equation g) f

/-- Dropping a three-cell need not remove the obstruction to leaving
the edge operations unchanged. -/
theorem local_unchanged (g : G) (h : g ≠ 1) :
    boundary.d1 (selection G) 0 ≠ -boundary.delta (frame g) := by
  rw [map_zero, ne_eq, eq_comm, neg_eq_zero]
  exact fun e => h ((delta_iff g ()).mp (congrFun e ⟨(), trivial⟩))

/-- The subpresentation retaining only the first loop. -/
def firstLoop : Closed cells where
  vertices := Set.univ
  edges := {e | (e.2.2 : Bool) = false}
  faces := ∅
  triples := ∅
  edge _ _ := ⟨trivial, trivial⟩
  face _ h := False.elim h
  triple _ h := False.elim h

/-- The correction cannot be detected after discarding the other loop. -/
theorem discarded (g : G) : firstLoop.cut1 (selection G) (rightOnly g) = 0 := by
  funext e
  change rightOnly g e.val = 0
  have he : (e.val.2.2 : Bool) = false := e.property
  simp only [rightOnly, he, Bool.false_eq_true, if_false]

end SHIGURE.Ariadne.ReferenceExample
