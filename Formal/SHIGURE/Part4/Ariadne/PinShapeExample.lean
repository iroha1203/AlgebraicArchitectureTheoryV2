import Formal.SHIGURE.Part4.Ariadne.PinShapeNames
import Formal.SHIGURE.Part4.Ariadne.ScopeExample

/-! # Applying Proposition 11.10 to the two loops of `ReferenceExample.layout` -/

namespace SHIGURE.Ariadne.Pin
open Quiver
universe u v w t r s i j
variable {V : Type u} [Quiver.{v} V]
variable {K : Cells.{u,v,r,s} V} (D : Layout K)

open CellExample ReferenceExample

/-- The second edge, and only that edge, gains a parallel copy. -/
theorem eligible (a : Bool) :
    (∃ e : Free layout, e.val = ⟨vertex, vertex, a⟩) ↔ a = true := by
  cases a with
  | false =>
    refine ⟨fun h => ?_, fun h => False.elim (Bool.false_ne_true h)⟩
    obtain ⟨e, he⟩ := h
    exact False.elim (e.property (he.symm ▸ (show
      (⟨vertex, vertex, false⟩ : Edge (Quiver.SingleObj Bool)) ∈ layout.P.edges from rfl)))
  | true => exact ⟨fun _ => rfl, fun _ => ⟨⟨⟨vertex, vertex, true⟩, Ne.symm Bool.false_ne_true⟩, rfl⟩⟩

/-- Both named rewrites in the old three-cell survive. -/
theorem retained :
    letI := (shape layout).toFaces.steps ((shape layout).start ()) ((shape layout).finish ())
    ((shape layout).upper ()).length = 2 :=
  (Substitute.script_length (embed layout) cells (extra layout) (cells.upper ())).trans
    script_lengths.1

end SHIGURE.Ariadne.Pin
