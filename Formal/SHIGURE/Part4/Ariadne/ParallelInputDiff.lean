import Formal.SHIGURE.Part4.Ariadne.ParallelInputOps

/-! # The relative and unrestricted matrices in Example 11.18 -/

noncomputable section
namespace SHIGURE.Ariadne.ParallelEdges
open AffineTower Quiver

variable (v : Bool → F)

/-- Reading the actual affine tables on the two sides gives minus the fixed value. -/
theorem defect (i : cells.F) :
    faceDefect (table ∘ ops v) cells (fun _ => 0) i = -v i := by
  change 0 + (0 + 0) - (v i + 0) = -v i
  simp

/-- With both vertices fixed there is no degree-zero freedom. -/
theorem degree_zero (a : Vertex → F) (h : ∀ x ∈ fixed.vertices, a x = 0) :
    a = 0 ∧ vertexTest (table ∘ ops v) a = 0 := by
  have eq : a = 0 := funext fun x => h x trivial
  refine ⟨eq, ?_⟩
  subst a
  funext d
  change 0 - (ops v d 0 - ops v d 0) = 0
  rw [sub_self,sub_zero]

/-- Before imposing fixedness, both side entries can be subtracted independently. -/
theorem absolute_d (a : Edge Vertex → F) (i : cells.F) :
    edgeTest (table ∘ ops v) cells a i = a e - a (side i) := by
  change 0 + 0 - (0 + 0) + a e - (v i + 0 - (v i + 0) + a (side i)) = _
  abel

/-- Vanishing on the fixed sides leaves exactly the diagonal. -/
theorem relative_d (a : Edge Vertex → F) (h : ∀ d ∈ fixed.edges, a d = 0) (i : cells.F) :
    edgeTest (table ∘ ops v) cells a i = a e := by
  rw [absolute_d, h _ ⟨i,rfl⟩, sub_zero]

/-- Each diagonal entry is realized with the fixed operations unchanged. -/
theorem diagonal (u : F) :
    (∀ d ∈ fixed.edges, values u 0 d = 0) ∧
    ∀ i, edgeTest (table ∘ ops v) cells (values u 0) i = u := by
  have h : ∀ d ∈ fixed.edges, values u 0 d = 0 := by
    rintro _ ⟨i,rfl⟩
    rfl
  exact ⟨h,relative_d v _ h⟩

end SHIGURE.Ariadne.ParallelEdges
