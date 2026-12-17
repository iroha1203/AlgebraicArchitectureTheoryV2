import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapeWord
import Formal.SHIGURE.Part4.Ariadne.CellDiagramExample

/-! # Subdividing just one of two parallel loops in Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open Quiver
universe u v r s
variable {V : Type u} [Quiver.{v} V] (e : Edge V) {K : Cells.{u,v,r,s} V}

open CellExample

/-- The two parallel loops are distinct despite their common endpoints. -/
def loop (a : Bool) : Edge (SingleObj Bool) := ⟨vertex, vertex, a⟩

/-- Exactly one loop expands. The other remains one step. -/
theorem loop_lengths :
    (word (loop true) (loop true)).length = 2 ∧
    (word (loop true) (loop false)).length = 1 := by
  have h : loop false ≠ loop true :=
    fun w => Bool.false_ne_true (congrArg (fun b : Edge (SingleObj Bool) => b.2.2) w)
  rw [word_self, show word (loop true) (loop false) = _ from word_other (loop true) ⟨_, h⟩]
  exact ⟨rfl, rfl⟩

/-- The two comparisons in the three-cell survive word substitution. -/
theorem loop_script :
    letI := (shape (loop true) cells).toFaces.steps
      ((shape (loop true) cells).start ()) ((shape (loop true) cells).finish ())
    ((shape (loop true) cells).upper ()).length = 2 :=
  (Substitute.script_length (insert (loop true)) cells (extra (loop true)) (cells.upper ())).trans
    script_lengths.1

end SHIGURE.Ariadne.Subdivision
