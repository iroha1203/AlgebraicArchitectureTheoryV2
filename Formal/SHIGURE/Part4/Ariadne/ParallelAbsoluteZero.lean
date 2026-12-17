import Formal.SHIGURE.Part4.Ariadne.ParallelAbsoluteImage

/-! # Absolute vanishing and a nonzero relative obstruction in Example 11.18 -/

noncomputable section
namespace SHIGURE.Ariadne.ParallelEdges
open AffineTower Quiver

open Piece
variable (v : Bool → F)
local notation "R" => ops v
local notation "D" => selection R R

/-- The complex for the empty fixed part has trivial second cohomology. -/
theorem absolute_zero : Subsingleton ((released.relative (diagram v)).homology 2) := by
  let C := released.relative (diagram v)
  apply subsingleton_of_forall_eq 0
  intro q
  obtain ⟨x,hx,rfl⟩ := class_surjective C 2 q
  obtain ⟨y,hy⟩ := released_onto v x.down
  refine (Gap.cls_zero_iff C 1 x hx).mpr ⟨ULift.up y,?_⟩
  unfold C
  rw [Closed.relative_d released (diagram v) 1]
  exact congrArg ULift.up hy

/-- At (0,1), keeping both prescribed operations gives a nonzero class
on precisely the input whose absolute group is zero. -/
theorem fixed_matters :
    let w := inputs 0 1
    Connect.defectClass fixed (diagram w) (law w) (coherent w) ≠ 0 ∧
      Subsingleton ((released.relative (diagram w)).homology 2) := by
  intro w
  refine ⟨fun h => ?_,absolute_zero w⟩
  have k := (solvable w).mp ((obstruction_zero w).mp h)
  exact (zero_ne_one : (0 : F) ≠ 1) k

end SHIGURE.Ariadne.ParallelEdges
