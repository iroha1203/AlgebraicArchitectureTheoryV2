import Formal.SHIGURE.Part4.Ariadne.CellDiagramSupport

/-! # Closed parts and covers of the typed presentation in Construction 11.2

## Implementation notes

A part keeps the original names as subsets in each degree. This allows
a cochain on a piece to be indexed by subtypes of the same names as a
global cochain. Requiring the endpoints separately includes isolated
vertices and handles cells with empty boundary paths.
-/

namespace SHIGURE.Ariadne
open Quiver
universe u v w t
variable {V : Type u} [Quiver.{v} V] {s t' : V}

/-- A subpresentation containing the full boundaries of all its cells. -/
structure Closed (K : Cells V) where
  /-- Retained vertices. -/
  vertices : Set V
  /-- Retained edges with their original names. -/
  edges : Set (Edge V)
  /-- Retained faces. -/
  faces : Set K.F
  /-- Retained three-cells. -/
  triples : Set K.G
  /-- Both endpoints of a retained edge belong. -/
  edge : ∀ e ∈ edges, e.1 ∈ vertices ∧ e.2.1 ∈ vertices
  /-- Both paths of an included face belong. -/
  face : ∀ f ∈ faces, K.src f ∈ vertices ∧ K.tgt f ∈ vertices ∧
    Along edges (K.left f) ∧ Along edges (K.right f)
  /-- All applications in both scripts of a retained three-cell belong. -/
  triple : ∀ g ∈ triples, K.start g ∈ vertices ∧ K.finish g ∈ vertices ∧
    Along edges (K.initial g) ∧ Along edges (K.final g) ∧
    During edges faces (K.upper g) ∧ During edges faces (K.lower g)

namespace Closed
variable {K : Cells V} {I : Type w}

/-- Containment in all four degrees. -/
def Sub (U W : Closed K) : Prop :=
  U.vertices ⊆ W.vertices ∧ U.edges ⊆ W.edges ∧ U.faces ⊆ W.faces ∧ U.triples ⊆ W.triples

/-- Every generator belongs to the same region. -/
theorem Sub.refl (U : Closed K) : Sub U U :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩

/-- Chain inclusions of closed presentations degree by degree. -/
theorem Sub.trans {U W T : Closed K} (h : Sub U W) (g : Sub W T) : Sub U T :=
  ⟨h.1.trans g.1, h.2.1.trans g.2.1, h.2.2.1.trans g.2.2.1, h.2.2.2.trans g.2.2.2⟩

/-- Coverage is checked on every cell, including isolated vertices. -/
structure Covers (U : I → Closed K) : Prop where
  /-- All vertices occur. -/
  vertices : ∀ v, ∃ i, v ∈ (U i).vertices
  /-- All edge names occur. -/
  edges : ∀ e, ∃ i, e ∈ (U i).edges
  /-- All face names occur. -/
  faces : ∀ f, ∃ i, f ∈ (U i).faces
  /-- All three-cell names occur. -/
  triples : ∀ g, ∃ i, g ∈ (U i).triples

/-- A finite closed cover has finitely many members, without a
finiteness assumption on the sets covered. -/
def FiniteCover (U : I → Closed K) : Prop := Finite I ∧ Covers U

end Closed
end SHIGURE.Ariadne
