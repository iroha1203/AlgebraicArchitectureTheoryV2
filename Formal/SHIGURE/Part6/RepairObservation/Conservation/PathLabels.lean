import Formal.SHIGURE.Part6.RepairObservation.Conservation.PathOrders
import Formal.SHIGURE.Part4.Ariadne.AffineDiffRelative

/-! # Actual vertex and edge coordinates of Example 11.15

## Implementation notes

The two ambient edge labels give all of F². At degree zero reading
the middle label is bijective because both endpoints are fixed and
the inverse-image restriction is vacuous in full scope.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation.Path
open Quiver AffineTower TwoStep

local notation "𝓡" => selection ops ops
local notation "lin" => scalar ops ops

/-- Evaluate both named path coordinates. -/
def pair : (Edge Vertex → F) ≃ₗ[F] F × F where
  toFun f := (f e1, f e2)
  invFun v := values v.1 v.2
  left_inv := values_read
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Every assignment to the two edges is allowed at full permission. -/
theorem all_edges (h : (𝓡).C1) : h ∈ design.C1 𝓡 Set.univ :=
  ⟨funext fun i => (show i.val ∈ (∅ : Set (Edge Vertex)) from i.property).elim,
   fun e he => (he (Set.mem_univ e)).elim⟩

/-- The original full edge space is the stated two-dimensional space. -/
def edgeChart : Freeze.edges design (R := 𝓡) F Set.univ ≃ₗ[F] F × F :=
  (LinearEquiv.ofTop _ (top_unique (fun h _ => all_edges h))).trans
    ((arrays ops ops (fun e : Edge Vertex => e.2.1)).trans pair)

/-- Reading the middle vertex defines a linear parameter. -/
def atMiddle : Freeze.vertices design F lin Set.univ →ₗ[F] F :=
  (LinearMap.proj Vertex.w).comp ((arrays ops ops id).toLinearMap.comp
    (Freeze.vertices design F lin Set.univ).subtype)

/-- The endpoint restrictions uniquely restore the full list of vertex labels. -/
theorem vertices (b : Freeze.vertices design F lin Set.univ) :
    arrays ops ops id b.val = TwoStep.middle (atMiddle b) :=
  (middle_iff _).mp ((arrays_fixed_iff ops ops id design.P.vertices b.val).mp b.property.1)

/-- The full vertex space consists of one freely chosen middle label. -/
def vertexChart : Freeze.vertices design F lin Set.univ ≃ₗ[F] F :=
  LinearEquiv.ofBijective atMiddle (by
    constructor
    · intro a b e
      apply Subtype.ext
      apply (arrays ops ops id).injective
      rw [vertices, vertices, e]
    · intro t
      let a := (arrays ops ops id).symm (TwoStep.middle t)
      have ha : arrays ops ops id a = TwoStep.middle t := (arrays ops ops id).apply_symm_apply _
      have hf : a ∈ design.P.rel0 𝓡 := by
        apply (arrays_fixed_iff ops ops id design.P.vertices a).mpr
        rw [ha]
        exact (middle_iff _).mpr rfl
      exact ⟨⟨a, hf, all_edges _⟩, congrFun ha Vertex.w⟩)

/-- The two edge entries change by t and −t, respectively. -/
theorem differential (b : Freeze.vertices design F lin Set.univ) :
    edgeChart (Freeze.vertexD design F lin Set.univ b) = (vertexChart b, -vertexChart b) := by
  change pair (arrays ops ops (fun e : Edge Vertex => e.2.1) ((𝓡).d0 b.val)) = _
  rw [← vertex_labels, vertices]
  exact congrArg pair (motion (atMiddle b))

/-- All path scopes have zero degree-one differential. -/
theorem no_faces (S : Set design.Candidate) : Freeze.edgeD design F lin S = 0 :=
  LinearMap.ext fun _ => Subtype.ext (funext fun i => (show Empty from i).elim)

end SHIGURE.Ariadne.Conservation.Path
