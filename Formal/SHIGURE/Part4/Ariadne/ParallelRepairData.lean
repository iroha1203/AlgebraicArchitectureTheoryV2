import Formal.SHIGURE.Part4.Ariadne.ParallelInputCover
import Formal.SHIGURE.Part4.Ariadne.ParallelInputDiff
import Formal.SHIGURE.Part4.Ariadne.LocalRepairRecovery

/-! # Relative cochains of the three parallel edges in Example 11.18 -/

noncomputable section
namespace SHIGURE.Ariadne.ParallelEdges
open AffineTower Quiver

open Piece
variable (v : Bool → F)
local notation "R" => ops v
local notation "D" => selection R R

/-- The common edge coordinate, read from an actual relative cochain. -/
def common (a : fixed.rel1 D) : F := label R R Vertex.t (a.val e)

/-- A relative cochain vanishes on both prescribed edges. -/
theorem side_zero (a : fixed.rel1 D) (i : Bool) : a.val (side i) = 0 :=
  congrFun (show fixed.cut1 D a.val = 0 from a.property) ⟨side i,i,rfl⟩

/-- Reading the shared coordinate loses no other information. -/
theorem common_injective : Function.Injective (common v) := by
  intro a b h
  apply Subtype.ext
  funext d
  rcases edges d with rfl | ⟨i,rfl⟩
  · exact (label R R Vertex.t).injective h
  · rw [side_zero, side_zero]

/-- The common edge can be assigned an arbitrary shift. -/
def place (u : F) : fixed.rel1 D := by
  let h := (arrays R R (fun d : Edge Vertex => d.2.1)).symm (values u 0)
  refine ⟨h, ?_⟩
  change fixed.cut1 D h = 0
  funext d
  rcases d with ⟨_,i,rfl⟩
  change (label R R Vertex.t).symm 0 = 0
  exact map_zero _

/-- Every common value occurs. -/
theorem common_place (u : F) : common v (place v u) = u :=
  (label R R Vertex.t).apply_symm_apply _

/-- The actual degree-one differential has diagonal image. -/
theorem face_read (a : fixed.rel1 D) (i : cells.F) :
    label R R Vertex.t ((fixed.rd1 D a).val i) = common v a := by
  let w := arrays R R (fun d : Edge Vertex => d.2.1) a.val
  have hz : w (side i) = 0 := by
    change label R R Vertex.t (a.val (side i)) = 0
    rw [side_zero,map_zero]
  have h := absolute_d v w i
  rw [hz, sub_zero] at h
  exact (congrFun (edge_labels R R cells a.val) i).symm.trans h

/-- The actual relative defect retains the negative fixed shift. -/
theorem defect_read (i : cells.F) :
    label R R Vertex.t ((diagram v).delta i) = -v i :=
  (faceDefect_table R R cells (fun _ => 0) (aligned v) i).symm.trans (defect v i)

end SHIGURE.Ariadne.ParallelEdges
