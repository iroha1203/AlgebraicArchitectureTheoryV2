import Formal.SHIGURE.Part4.Ariadne.ParallelRelativeClass

/-! # Surjectivity after releasing the two fixed operations in Example 11.18 -/

noncomputable section
namespace SHIGURE.Ariadne.ParallelEdges
open AffineTower Quiver

open Piece
variable (v : Bool → F)
local notation "R" => ops v
local notation "D" => selection R R

/-- Both fixed side coordinates are now available independently.
Use zero on the common edge and minus the desired value on each side. -/
def backsolve (q : Bool → F) : released.rel1 D :=
  ⟨(arrays R R (fun d : Edge Vertex => d.2.1)).symm (values 0 (-q)),
    show released.cut1 D _ = 0 from funext fun d => d.property.elim⟩

/-- The same differential, evaluated on the chosen three shifts. -/
theorem backsolve_read (q : Bool → F) (i : cells.F) :
    label R R Vertex.t ((released.rd1 D (backsolve v q)).val i) = q i := by
  have h := congrFun (edge_labels R R cells (backsolve v q).val) i
  have he : arrays R R (fun d : Edge Vertex => d.2.1) (backsolve v q).val = values 0 (-q) :=
    LinearEquiv.apply_symm_apply _ _
  rw [he] at h
  refine h.symm.trans ((absolute_d v (values 0 (-q)) i).trans ?_)
  change 0 - -q i = q i
  rw [zero_sub,neg_neg]

/-- Without the fixed part, every face vector is an actual differential. -/
theorem released_onto : Function.Surjective (released.rd1 D) := by
  intro w
  refine ⟨backsolve v (fun i => label R R Vertex.t (w.val i)), ?_⟩
  apply Subtype.ext
  funext i
  exact (label R R Vertex.t).injective (backsolve_read v _ i)

end SHIGURE.Ariadne.ParallelEdges
