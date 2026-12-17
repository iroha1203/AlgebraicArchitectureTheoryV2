import Formal.SHIGURE.Part4.Ariadne.ParallelRepairData
import Formal.SHIGURE.Part4.Ariadne.LocalKernelComplex

/-! # Reading a single face of Example 11.18 -/

noncomputable section
namespace SHIGURE.Ariadne.ParallelEdges
open AffineTower Quiver

open Piece
variable (v : Bool → F)
local notation "R" => ops v
local notation "D" => selection R R
variable (i : Bool)

/-- The retained common edge determines every local relative cochain. -/
def readLocal (a : LocalKernel.C1 fixed (region i) D) : F :=
  label R R Vertex.t (a.val ⟨e,Or.inl rfl⟩)

/-- The relative restriction to a face retains the common coordinate. -/
theorem read_cut (a : fixed.rel1 D) :
    readLocal v i (LocalKernel.cut1 fixed (region i) D a) = common v a := rfl

/-- The unshared side has prescribed correction zero. -/
theorem read_injective : Function.Injective (readLocal v i) := by
  intro a b h
  apply Subtype.ext
  funext d
  rcases d with ⟨d,hd⟩
  change d = e ∨ d = side i at hd
  rcases hd with rfl | rfl
  · exact (label R R Vertex.t).injective h
  · exact ((mem_relative _ fixed.edges _).mp a.property _ ⟨i,rfl⟩).trans
      ((mem_relative _ fixed.edges _).mp b.property _ ⟨i,rfl⟩).symm

/-- The retained face reads the entire local correction. -/
theorem local_d (a : LocalKernel.C1 fixed (region i) D) :
    label R R Vertex.t (((region i).d1 D a.val) ⟨i,rfl⟩) = readLocal v i a := by
  obtain ⟨w,rfl⟩ := project_surjective (fun d : Edge Vertex => (D).A d.2.1)
    fixed.edges (region i).edges a
  change label R R Vertex.t (((region i).d1 D ((region i).cut1 D w.val)) ⟨i,rfl⟩) = _
  rw [Closed.d1_cut]
  exact face_read v w i

/-- The local equation holds exactly at the value of the prescribed side. -/
theorem local_iff (a : LocalKernel.C1 fixed (region i) D) :
    (region i).d1 D a.val = -(region i).delta (diagram v) ↔ readLocal v i a = v i := by
  have h : Function.Injective (fun r : (region i).C2 D => label R R Vertex.t (r ⟨i,rfl⟩)) := by
    intro r s he
    funext f
    rcases f with ⟨f,hf⟩
    change f = i at hf
    subst f
    exact (label R R Vertex.t).injective he
  rw [← h.eq_iff]
  change label R R Vertex.t _ = label R R Vertex.t (-((diagram v).delta i)) ↔ _
  rw [local_d,map_neg,defect_read,neg_neg]

end SHIGURE.Ariadne.ParallelEdges
