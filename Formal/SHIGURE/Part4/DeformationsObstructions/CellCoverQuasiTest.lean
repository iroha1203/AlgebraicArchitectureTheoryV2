import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverQuasi
import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverTest
import Formal.SHIGURE.Part4.Ariadne.ParallelInputOps

/-! # Comparison for the two prescribed sides of Example 11.18 -/

noncomputable section
namespace SHIGURE.Ariadne.CellCover
open CategoryTheory Opposite Quiver Cech
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {K : Cells.{u,v,s,r} V}
  {I : Type} (U : I → Closed K)


namespace Test
open ParallelEdges

/-- The ordered pair retains all generators, even when their endpoints agree. -/
theorem covered : Closed.Covers two where
  vertices _ := ⟨0,trivial⟩
  edges d := by
    rcases ParallelEdges.edges d with rfl | ⟨i,rfl⟩
    · exact ⟨0,Or.inl rfl⟩
    cases i
    · exact ⟨0,Or.inr rfl⟩
    · exact ⟨1,Or.inr rfl⟩
  faces i := by
    change Bool at i
    cases i
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  triples i := i.elim

/-- Repeating the first piece would omit the second comparison. -/
theorem missing : ¬ Closed.Covers (fun _ : Fin 2 => two 0) := by
  intro h
  obtain ⟨_,e⟩ := h.faces true
  exact Bool.false_ne_true (show true = false from e).symm

/-- Both shifts are arbitrary, including incompatible shifts. -/
theorem comparison (v : Bool → F) :
    QuasiIso (atlas two fixed (ParallelEdges.diagram v)).compare :=
  quasi two fixed (ParallelEdges.diagram v) covered

end Test

end SHIGURE.Ariadne.CellCover
