import Formal.SHIGURE.Part4.Ariadne.ParallelRepairData
import Formal.SHIGURE.Part4.Ariadne.ParallelRelativeProjection
import Formal.SHIGURE.Part4.Ariadne.ConnectData

/-! # All native two-cocycles in Example 11.18 -/

noncomputable section
namespace SHIGURE.Ariadne.ParallelEdges
open AffineTower Quiver

open Piece
variable (v : Bool → F)
local notation "R" => ops v
local notation "D" => selection R R
local notation "C" => fixed.relative (diagram v)

/-- Read one face in the original translation coordinates. -/
def entry (i : Bool) : fixed.rel2 D →+ F :=
  AddMonoidHom.mk' (fun a => label R R Vertex.t (a.val i)) fun a b =>
    map_add (label R R Vertex.t) (a.val i) (b.val i)

/-- The two entries determine the cochain. -/
theorem entry_ext {a b : fixed.rel2 D} (h : ∀ i, entry v i a = entry v i b) : a = b :=
  Subtype.ext (funext fun i => (label R R Vertex.t).injective (h i))

/-- No triple relation cuts down the group of two-cochains. -/
theorem closed_two (a : (C).X 2) : (C).d 2 3 a = 0 := by
  rw [Closed.relative_d]
  apply ULift.ext
  exact Subtype.ext (funext fun i => i.elim)

/-- Projection from the two face entries to native relative cohomology. -/
def projectTwo : fixed.rel2 D →+ (C).homology 2 :=
  AddMonoidHom.mk' (fun a => classMap C 2 (closed_two v) (ULift.up a))
    fun a b => map_add (classMap C 2 (closed_two v)) (ULift.up a) (ULift.up b)

/-- Every cohomology class is represented by a pair of entries. -/
theorem projectTwo_onto : Function.Surjective (projectTwo v) := by
  intro q
  obtain ⟨x,hx⟩ := classMap_surjective C 2 (closed_two v) q
  exact ⟨x.down,hx⟩

/-- Vanishing means that the two entries are the differential of one correction. -/
theorem projectTwo_zero_iff (a : fixed.rel2 D) :
    projectTwo v a = 0 ↔ ∃ b : fixed.rel1 D, fixed.rd1 D b = a := by
  refine (Gap.cls_zero_iff C 1 (ULift.up a) (closed_two v _)).trans ?_
  rw [Closed.relative_d]
  exact ⟨fun ⟨b,h⟩ => ⟨b.down,congrArg ULift.down h⟩,
    fun ⟨b,h⟩ => ⟨ULift.up b,congrArg ULift.up h⟩⟩

end SHIGURE.Ariadne.ParallelEdges
