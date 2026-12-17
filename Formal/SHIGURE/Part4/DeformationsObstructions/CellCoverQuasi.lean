import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverRowEdge
import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverRowFace
import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverRowTriple
import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverTail
import Formal.SHIGURE.Part4.DeformationsObstructions.AtlasQuasi

/-! # The quasi-isomorphism for all projection-kernel repairs in Section 12.4 -/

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

/-- Assemble the four relative products and the zero tail. -/
def rows : ∀ d, RowData U P H d
  | 0 => vertexRow U P H h
  | 1 => edgeRow U P H h
  | 2 => faceRow U P H h
  | 3 => tripleRow U P H h
  | d+4 => tailRow U P H d

include h in
/-- The ambient relative complex computes the cohomology of the
ordered Čech total complex, including the specified translation groups.
Only the cover condition is needed in addition to the original frame. -/
theorem quasi : QuasiIso (atlas U P H).compare :=
  (atlas U P H).quasi (rows U P H h)



end SHIGURE.Ariadne.CellCover
