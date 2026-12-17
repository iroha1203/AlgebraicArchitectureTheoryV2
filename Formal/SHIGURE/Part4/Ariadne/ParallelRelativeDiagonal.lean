import Formal.SHIGURE.Part4.Ariadne.ParallelRelativeCycles

/-! # The diagonal image in Example 11.18 -/

noncomputable section
namespace SHIGURE.Ariadne.ParallelEdges
open AffineTower Quiver

open Piece
variable (v : Bool → F)
local notation "R" => ops v
local notation "D" => selection R R

/-- Take the first entry minus the second as in the specified coordinate. -/
def difference : fixed.rel2 D →+ F := entry v false - entry v true

/-- Every diagonal pair occurs, and the difference vanishes only there. -/
theorem same_kernel (a : fixed.rel2 D) :
    projectTwo v a = 0 ↔ difference v a = 0 := by
  rw [projectTwo_zero_iff, difference, AddMonoidHom.sub_apply, sub_eq_zero]
  constructor
  · rintro ⟨b,rfl⟩
    exact (face_read v b false).trans (face_read v b true).symm
  · intro h
    refine ⟨place v (entry v false a), entry_ext v (fun i => ?_)⟩
    have k := (face_read v (place v (entry v false a)) i).trans (common_place v _)
    cases i
    · exact k
    · exact k.trans h

/-- Put a desired difference on the first face alone. -/
def firstOnly (u : F) : fixed.rel2 D :=
  ⟨fun i => (label R R Vertex.t).symm (inputs u 0 i),
    show fixed.cut2 D _ = 0 from funext fun i => i.property.elim⟩

/-- All obstruction values are represented. -/
theorem difference_first (u : F) : difference v (firstOnly v u) = u := by
  change label R R Vertex.t ((label R R Vertex.t).symm u) -
    label R R Vertex.t ((label R R Vertex.t).symm 0) = u
  rw [AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply,sub_zero]

end SHIGURE.Ariadne.ParallelEdges
