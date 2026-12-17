import Formal.SHIGURE.Part4.Ariadne.ParallelOmegaData

/-! # The first cohomology of the actual overlap in Example 11.18 -/

noncomputable section
namespace SHIGURE.Ariadne.ParallelEdges
open AffineTower Quiver

open Piece
variable (v : Bool → F)
local notation "R" => ops v
local notation "D" => selection R R
local notation "W" => LocalKernel.complex fixed overlap (diagram v)
local notation "E" => LocalKernel.C1 fixed overlap D

/-- Project the relative shift of the common edge to the overlap class. -/
def edgeClass : E →+ (W).homology 1 :=
  AddMonoidHom.mk' (fun a => classMap W 1 (edge_closed v) (ULift.up a))
    fun a b => map_add (classMap W 1 (edge_closed v)) (ULift.up a) (ULift.up b)

/-- There are no nonzero coboundaries from the fixed endpoints. -/
theorem edgeClass_injective : Function.Injective (edgeClass v) := by
  intro a b h
  have hz : edgeClass v (a-b) = 0 := by rw [map_sub,h,sub_self]
  obtain ⟨x,hx⟩ := (Gap.cls_zero_iff W 0 (ULift.up (a-b)) (edge_closed v _)).mp hz
  rw [LocalKernel.complex_d] at hx
  have hx' : LocalKernel.d0 fixed overlap D x.down = a - b := congrArg ULift.down hx
  rw [vertex_zero v x.down, map_zero] at hx'
  exact sub_eq_zero.mp hx'.symm

/-- All overlap classes come from a common edge value. -/
def overlapProjection : E ≃+ (W).homology 1 :=
  AddEquiv.ofBijective (edgeClass v) ⟨edgeClass_injective v, by
    intro q
    obtain ⟨x,hx⟩ := classMap_surjective W 1 (edge_closed v) q
    exact ⟨x.down,hx⟩⟩

/-- The native first cohomology group reads exactly one translation. -/
def overlapLine : (W).homology 1 ≃+ F :=
  (overlapProjection v).symm.trans (readOverlap v)

/-- Before quotienting by changes of local repairs, the class has the signed value. -/
theorem overlap_value :
    overlapLine v (Gap.overlapClass (plan v false) (plan v true)) = v true - v false := by
  let z := Gap.z (plan v false) (plan v true)
  change readOverlap v ((overlapProjection v).symm (overlapProjection v z)) = _
  rw [AddEquiv.symm_apply_apply]
  exact difference_value v

end SHIGURE.Ariadne.ParallelEdges
