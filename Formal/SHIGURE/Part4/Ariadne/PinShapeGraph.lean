import Formal.SHIGURE.Part4.Ariadne.PinShapeScript
import Formal.SHIGURE.Part4.Ariadne.ScopeData

/-! # Parallel edges in the point environment of Proposition 11.10

## Implementation notes

A second name for a loop or a parallel edge must carry the exact
original name. A disjoint sum in each hom type retains the two
endpoints, and the subtype in its second summand prevents copies
of fixed edges. The vertex wrapper changes only the quiver instance.
-/

namespace SHIGURE.Ariadne.Pin
open Quiver
universe u v w t r s i j
variable {V : Type u} [Quiver.{v} V]
variable {K : Cells.{u,v,r,s} V} (D : Layout K)

/-- A separate vertex type keeps the new quiver instance local
to the enlarged presentation. No vertex is added. -/
structure Node (D : Layout K) where
  /-- The old vertex. -/
  val : V

/-- Exactly one parallel name is added per nonfixed edge. -/
instance graph : Quiver.{v} (Node D) where
  Hom x y := (x.val ⟶ y.val) ⊕
    {e : x.val ⟶ y.val // (⟨x.val, y.val, e⟩ : Edge V) ∉ D.P.edges}

/-- The edges to be tested include always allowed edges. -/
abbrev Free := {e : Edge V // e ∉ D.P.edges}

/-- Keep each old edge with its own name. -/
def old (e : Edge V) : Edge (Node D) :=
  ⟨⟨e.1⟩, ⟨e.2.1⟩, Sum.inl e.2.2⟩

/-- The parallel copy of a nonfixed edge. -/
def copy (e : Free D) : Edge (Node D) :=
  ⟨⟨e.val.1⟩, ⟨e.val.2.1⟩, Sum.inr ⟨e.val.2.2, e.property⟩⟩

/-- Retain each primitive word with its original edge names. -/
def embed : Substitute V (Node D) where
  vertex x := ⟨x⟩
  edge e := (old D e).2.2.toPath

/-- The extra comparison names have the same endpoints as the
tested edges, and compare the original with its copy in that order. -/
def extra : Faces (Node D) where
  F := Free D
  src e := ⟨e.val.1⟩
  tgt e := ⟨e.val.2.1⟩
  left e := (old D e.val).2.2.toPath
  right e := (copy D e).2.2.toPath

/-- The enlarged presentation of Proposition 11.10. -/
abbrev shape : Cells (Node D) := (embed D).cells K (extra D)

end SHIGURE.Ariadne.Pin
