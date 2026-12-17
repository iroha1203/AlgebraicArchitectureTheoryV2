import Formal.SHIGURE.Part4.DeformationsObstructions.TurnGraphReach
import Formal.SHIGURE.Part4.DeformationsObstructions.CechCoverVertex

/-! # Tree covers in the intersection diagram of Theorem 12.6 -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}

open Cech
namespace Graph
variable {G : Graph V E} {U : I → Set (V ⊕ E)}

/-- The hypotheses on the graph cover, with no solutions or action data. -/
structure Cover (G : Graph V E) (U : I → Set (V ⊕ E)) : Prop where
  /-- Endpoints accompany each edge of every member. -/
  closed : ∀ j, G.Closed (U j)
  /-- The members cover every vertex and every edge. -/
  covers : ∀ z, ∃ j, z ∈ U j
  /-- The undirected graph underlying each member is a tree. -/
  tree : ∀ j, G.Tree (U j)
  /-- Every nonempty intersection is connected. -/
  connected : ∀ A : Region U, A.val.Nonempty → G.Connected A.val

namespace Cover
variable (c : G.Cover U)
include c

/-- Every object of the diagram is a closed subgraph. -/
theorem region (A : Region U) : G.Closed A.val := by
  obtain ⟨A,S,_,rfl⟩ := A
  intro e he
  have h := fun j hj => c.closed j e (Set.mem_iInter₂.mp he j hj)
  exact ⟨Set.mem_iInter₂.mpr fun j hj => (h j hj).1,
    Set.mem_iInter₂.mpr fun j hj => (h j hj).2⟩

/-- The covered region is the whole graph. -/
theorem whole_eq : whole U = Set.univ :=
  Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (c.covers x)

/-- Every ordered zero-simplex supports an actual tree. -/
theorem member [LinearOrder I] (z : Simplex I 0) : G.Tree (overlap U z).val := by
  rw [overlap_vertex]
  exact c.tree _

end Cover
end Graph

end SHIGURE.Rotation
