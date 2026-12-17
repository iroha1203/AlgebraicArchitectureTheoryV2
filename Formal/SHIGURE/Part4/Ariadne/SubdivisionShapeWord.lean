import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapeGraph

/-! # Replacing a primitive edge and its contexts in Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open Quiver
universe u v r s
variable {V : Type u} [Quiver.{v} V] (e : Edge V) {K : Cells.{u,v,r,s} V}

/-- The word assigned to the original edge b has its original
endpoints. Only the selected edge expands to the path through mid. -/
def word (b : Edge V) : Path (Node.old (e := e) b.1) (Node.old b.2.1) := by
  classical
  by_cases h : b = e
  · subst b
    exact pair e
  · exact (keep e ⟨b, h⟩).2.2.toPath

/-- Read the word at the replaced name. -/
theorem word_self : word e e = pair e := by
  classical
  unfold word
  simp

/-- Every surviving name is sent to its single occurrence. -/
theorem word_other (b : Rest e) : word e b.val = (keep e b).2.2.toPath := by
  classical
  unfold word
  simp [b.property]

/-- The typed substitution acts at every occurrence and in both contexts. -/
def insert : Substitute V (Node e) where
  vertex := Node.old
  edge := word e

/-- No new face equations are imposed by subdividing an edge. -/
def extra : Faces (Node e) where
  F := Empty
  src := Empty.elim
  tgt := Empty.elim
  left f := Empty.elim f
  right f := Empty.elim f

/-- All old faces and scripts, with the new paths on both sides. -/
abbrev shape (K : Cells V) := (insert e).cells K (extra e)

end SHIGURE.Ariadne.Subdivision
