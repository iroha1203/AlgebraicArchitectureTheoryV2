import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverRow

/-! # The relative edge group in the ordered cover -/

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

/-- Restrict the original edge coefficients to the free names in the overlap. -/
def edgeRow : RowData U P H 1 where
  J := FreeCells.Index.{max u v,max u v s r t} P.edges
  G x := AddCommGrpCat.of ((fun e : Edge V => R.A e.2.1) x.down.val)
  support x := {i | x.down.val ∈ (U i).edges}
  covered x := h.edges x.down.val
  ambient := FreeCells.ambient (fun e : Edge V => R.A e.2.1) P.edges
  piece a := FreeCells.onPiece (fun e : Edge V => R.A e.2.1) P.edges _ _ (fun x =>
    edges U a x.down.val)
  project _ _ _ := rfl
  natural l := (atlas U P H).cuts_res 1 l



end SHIGURE.Ariadne.CellCover
