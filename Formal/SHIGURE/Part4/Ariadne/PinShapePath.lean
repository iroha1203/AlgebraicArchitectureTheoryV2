import Formal.SHIGURE.Part4.Ariadne.CellDiagramClosed

/-! # Substituting typed paths for edge names in Proposition 11.10

## Implementation notes

The inclusion of an old edge is a single step for the point
environment. Allowing a word also supports the two-step replacement
in Theorem 11.12 without changing the treatment of rewrite contexts.
-/

namespace SHIGURE.Ariadne
open Quiver
universe u v w t r s i j
variable {V : Type u} [Quiver.{v} V] {W : Type w} [Quiver.{t} W]

/-- Give a new name to each vertex and a typed word to each edge. -/
structure Substitute (V : Type u) [Quiver.{v} V] (W : Type w) [Quiver.{t} W] where
  /-- Images of the original vertices. -/
  vertex : V → W
  /-- Images of primitive edges, retaining their endpoints. -/
  edge : ∀ e : Edge V, Path (vertex e.1) (vertex e.2.1)

namespace Substitute
variable (m : Substitute V W) {x y z : V}

/-- Replace every occurrence of an edge, in travel order. -/
def path {x : V} : ∀ {y : V}, Path x y → Path (m.vertex x) (m.vertex y)
  | _, .nil => .nil
  | _, .cons p e => (path p).comp (m.edge ⟨_, _, e⟩)

/-- Substitution acts on the empty context by the empty context. -/
theorem path_nil (x : V) : m.path (Path.nil : Path x x) = Path.nil := rfl

/-- A single substitution step appends precisely the assigned word. -/
theorem path_cons (p : Path x y) (e : y ⟶ z) :
    m.path (p.cons e) = (m.path p).comp (m.edge ⟨y, z, e⟩) := rfl

/-- Substitution respects both contexts of a rewrite. -/
theorem path_comp (p : Path x y) (q : Path y z) :
    m.path (p.comp q) = (m.path p).comp (m.path q) := by
  induction q with
  | nil => rfl
  | cons q e ih => rw [Path.comp_cons, path_cons, path_cons, ih, Path.comp_assoc]

end Substitute
end SHIGURE.Ariadne
