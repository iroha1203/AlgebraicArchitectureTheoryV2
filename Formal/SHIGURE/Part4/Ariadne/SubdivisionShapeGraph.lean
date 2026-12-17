import Formal.SHIGURE.Part4.Ariadne.PinShapeScript
import Formal.SHIGURE.Part4.Ariadne.ScopeData

/-! # The graph of an internal subdivision in Theorem 11.12

## Implementation notes

The two endpoint indices of a new link are explicit. Replacing only
the chosen name, instead of replacing a pair of vertices, handles
both loops and parallel arrows without any simplicity hypothesis.
-/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open Quiver
universe u v r s
variable {V : Type u} [Quiver.{v} V] (e : Edge V) {K : Cells.{u,v,r,s} V}

/-- The vertices of the subdivision consist of the old vertices and
one fresh vertex. Indexing by e selects the new quiver. -/
inductive Node (e : Edge V) where
  /-- An original vertex. -/
  | old (x : V)
  /-- The new intermediate vertex. -/
  | mid

/-- The primitive names not being replaced. -/
abbrev Rest := {b : Edge V // b ≠ e}

/-- The new quiver has exactly the two new links and the surviving names. -/
inductive Link (e : Edge V) : Node e → Node e → Type (max u v) where
  /-- Keep the old endpoints and name. -/
  | keep (b : Rest e) : Link e (.old b.val.1) (.old b.val.2.1)
  /-- From the old source to the new vertex. -/
  | first : Link e (.old e.1) .mid
  /-- From the new vertex to the old target. -/
  | second : Link e .mid (.old e.2.1)

/-- Paths in this quiver use mathlib's path concatenation. -/
instance graph : Quiver (Node e) := ⟨Link e⟩

/-- The occurrence of an unchanged edge in the new presentation. -/
def keep (b : Rest e) : Edge (Node e) := ⟨_, _, Link.keep b⟩

/-- The new first edge with both endpoints recorded. -/
def first : Edge (Node e) := ⟨_, _, Link.first⟩

/-- The new second edge with both endpoints recorded. -/
def second : Edge (Node e) := ⟨_, _, Link.second⟩

/-- The subdivision path in travel order, including for a loop. -/
def pair : Path (Node.old (e := e) e.1) (Node.old e.2.1) :=
  (Path.nil.cons Link.first).cons Link.second

end SHIGURE.Ariadne.Subdivision
