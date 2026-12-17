import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverRow

/-! # The relative three-cell group in the ordered cover -/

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

/-- Restrict the original three-cell coefficients to the free names in the overlap. -/
def tripleRow : RowData U P H 3 where
  J := FreeCells.Index.{r,max u v s r t} P.triples
  G x := AddCommGrpCat.of ((fun g : K.G => R.A (K.finish g)) x.down.val)
  support x := {i | x.down.val ∈ (U i).triples}
  covered x := h.triples x.down.val
  ambient := FreeCells.ambient (fun g : K.G => R.A (K.finish g)) P.triples
  piece a := FreeCells.onPiece (fun g : K.G => R.A (K.finish g)) P.triples _ _ (fun x =>
    triples U a x.down.val)
  project _ _ _ := rfl
  natural l := (atlas U P H).cuts_res 3 l



end SHIGURE.Ariadne.CellCover
