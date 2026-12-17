import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverRow

/-! # The relative face group in the ordered cover -/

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

/-- Restrict the original face coefficients to the free names in the overlap. -/
def faceRow : RowData U P H 2 where
  J := FreeCells.Index.{s,max u v s r t} P.faces
  G x := AddCommGrpCat.of ((fun f : K.F => R.A (K.tgt f)) x.down.val)
  support x := {i | x.down.val ∈ (U i).faces}
  covered x := h.faces x.down.val
  ambient := FreeCells.ambient (fun f : K.F => R.A (K.tgt f)) P.faces
  piece a := FreeCells.onPiece (fun f : K.F => R.A (K.tgt f)) P.faces _ _ (fun x =>
    faces U a x.down.val)
  project _ _ _ := rfl
  natural l := (atlas U P H).cuts_res 2 l



end SHIGURE.Ariadne.CellCover
