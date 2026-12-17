import Formal.SHIGURE.Part4.Ariadne.ParallelRepairPlans
import Formal.SHIGURE.Part4.Ariadne.ParallelRelativeProjection
import Formal.SHIGURE.Part4.Ariadne.GapCriterion

/-! # One free common edge on the overlap in Example 11.18 -/

noncomputable section
namespace SHIGURE.Ariadne.ParallelEdges
open AffineTower Quiver

open Piece
variable (v : Bool → F)
local notation "R" => ops v
local notation "D" => selection R R
local notation "W" => LocalKernel.complex fixed overlap (diagram v)
local notation "E" => LocalKernel.C1 fixed overlap D

/-- The only overlap edge is e. -/
def joint : overlap.edges := ⟨e,Or.inl rfl,Or.inl rfl⟩

/-- Both endpoints are fixed, so the local vertex group is zero. -/
theorem vertex_zero (a : LocalKernel.C0 fixed overlap D) : a = 0 :=
  Subtype.ext (funext fun x => (mem_relative _ fixed.vertices _).mp a.property x trivial)

/-- There is no outgoing constraint on an overlap cochain. -/
theorem edge_closed (a : (W).X 1) : (W).d 1 2 a = 0 := by
  rw [LocalKernel.complex_d]
  apply ULift.ext
  apply Subtype.ext
  funext i
  exact ((Set.ext_iff.mp overlap_faces i.val).mp i.property).elim

/-- Evaluate the single unfixed edge. Its inverse restricts the cochain
that puts the given value on the same edge in the whole presentation. -/
def readOverlap : E ≃+ F where
  toFun a := label R R Vertex.t (a.val joint)
  invFun u := LocalKernel.cut1 fixed overlap D (place v u)
  left_inv a := by
    apply Subtype.ext
    funext d
    have hd : d = joint := Subtype.ext ((Set.ext_iff.mp overlap_edges d.val).mp d.property)
    rw [hd]
    exact (label R R Vertex.t).injective (common_place v _)
  right_inv := common_place v
  map_add' a b := map_add (label R R Vertex.t) (a.val joint) (b.val joint)

/-- The actual prescribed difference reads b₂ minus b₁. -/
theorem difference_value :
    readOverlap v (Gap.z (plan v false) (plan v true)) = v true - v false := by
  rw [Gap.z_eq,map_sub]
  exact congrArg₂ (· - ·) (prescribed v true _) (prescribed v false _)

end SHIGURE.Ariadne.ParallelEdges
