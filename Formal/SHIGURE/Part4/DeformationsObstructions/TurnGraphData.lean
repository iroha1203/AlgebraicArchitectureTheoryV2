import Mathlib.Logic.Relation
import Mathlib.Data.Set.Basic

/-! # Directed cells and underlying trees for the cyclic family in Section 12.4

## Implementation notes

Vertices and edges are distinct cells. Using named edges retains loops
and parallel edges. Undirected reachability is the equivalence closure
of incidence along the present edges. A tree is a nonempty connected
graph in which deleting any edge disconnects its endpoints.
 -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}

/-- A directed graph with specified sets of vertices and edges. -/
structure Graph (V : Type u) (E : Type v) where
  /-- Source of each edge. -/
  src : E → V
  /-- Target of each edge. -/
  dst : E → V

namespace Graph
variable (G : Graph V E) (A : Set (V ⊕ E))

/-- Closedness means that both endpoints accompany each edge. -/
def Closed : Prop :=
  ∀ e : E, Sum.inr e ∈ A → Sum.inl (G.src e) ∈ A ∧ Sum.inl (G.dst e) ∈ A

/-- The incidence relation on a set of cells, before forgetting orientations. -/
def arrow (x y : V) : Prop :=
  ∃ e : E, Sum.inr e ∈ A ∧ G.src e = x ∧ G.dst e = y

/-- Undirected reachability through a finite chain, independent of orientations. -/
abbrev Reach := Relation.EqvGen (G.arrow A)

/-- Any two vertices of the region can be joined, vacuously so in the empty case. -/
def Connected : Prop :=
  ∀ x y : V, Sum.inl x ∈ A → Sum.inl y ∈ A → G.Reach A x y

/-- A tree on a closed region has no loops or parallel edges. -/
def Tree : Prop :=
  (∃ x : V, Sum.inl x ∈ A) ∧ G.Connected A ∧
    ∀ e : E, Sum.inr e ∈ A → ¬ G.Reach (A \ {Sum.inr e}) (G.src e) (G.dst e)

end Graph

end SHIGURE.Rotation
