import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverData
import Formal.SHIGURE.Part4.Ariadne.ParallelInputCover
import Formal.SHIGURE.Part4.DeformationsObstructions.CechCoverVertex

/-! # The named edges on the overlap of Example 11.18 -/

noncomputable section
namespace SHIGURE.Ariadne.CellCover
open CategoryTheory Opposite Quiver Cech
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {K : Cells.{u,v,s,r} V}
  {I : Type} (U : I → Closed K)


namespace Test
open ParallelEdges

/-- The two pieces with face indices in increasing order. -/
def both : Simplex (Fin 2) 1 := (OrderIso.refl _).toOrderEmbedding

/-- The two faces of Example 11.18 with the common free operation. -/
def two (i : Fin 2) : Closed cells := region (decide (i = 1))

/-- The shared edge survives in the actual Čech diagram. -/
theorem shared : Sum.inr (.inl e) ∈ (Cech.overlap (sets two) both).val :=
  fun _ => Or.inl rfl

/-- A parallel edge with the very same endpoints need not survive. -/
theorem separate : Sum.inr (.inl (side false)) ∉ (Cech.overlap (sets two) both).val := by
  intro h
  have p : side false = e ∨ side false = side true := h 1
  exact p.elim (side_ne _) (fun eq => Bool.false_ne_true (side_injective eq))

end Test

end SHIGURE.Ariadne.CellCover
