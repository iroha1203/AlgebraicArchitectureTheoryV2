import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverSupport
import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverAtlas
import Formal.SHIGURE.Part4.DeformationsObstructions.FreeCellsLocal

/-! # Cell coordinates for a horizontal row of the projection kernels -/

noncomputable section
namespace SHIGURE.Ariadne.CellCover
open CategoryTheory Opposite Quiver Cech
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {K : Cells.{u,v,s,r} V}
  {I : Type} (U : I → Closed K)

open LocalKernel
variable [Finite I] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  (P : Closed K) {R : Selection p q X} (H : Frame K R)
variable [LinearOrder I] (h : Closed.Covers U)

/-- A common universe for the names of the four kinds of cells.
The individual coefficient groups stay in the original hom universe. -/
abbrev RowData (d : ℕ) :=
  Coordinates.{0,max u v s r,max u v s r t,max u v s r t,t,max u v s r t}
    ((atlas U P H).row d) ((P.relative H).X d) ((atlas U P H).cuts d)

/-- The horizontal row through the relative vertex group. -/
def vertexRow : RowData U P H 0 where
  J := FreeCells.Index.{u,max u v s r t} P.vertices
  G x := AddCommGrpCat.of (R.A x.down.val)
  support x := {i | x.down.val ∈ (U i).vertices}
  covered x := h.vertices x.down.val
  ambient := FreeCells.ambient R.A P.vertices
  piece a := FreeCells.onPiece R.A P.vertices _ _ (fun x => vertices U a x.down.val)
  project _ _ _ := rfl
  natural _ := (atlas U P H).cuts_res 0 _



end SHIGURE.Ariadne.CellCover
