import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverRow

/-! # Above the last three-cell the product is empty -/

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

/-- The higher groups of the global and local complexes are trivial.
There are no cells of these dimensions in Construction 11.2. -/
def tailRow (d : ℕ) : RowData U P H (d+4) where
  J := PEmpty
  G _ := AddCommGrpCat.of PUnit
  support _ := ∅
  covered j := j.elim
  ambient := by change PUnit ≃+ _; exact AddEquiv.ofUnique
  piece _ := by change PUnit ≃+ _; exact AddEquiv.ofUnique
  project _ _ j := j.val.elim
  natural l := (atlas U P H).cuts_res (d+4) l



end SHIGURE.Ariadne.CellCover
