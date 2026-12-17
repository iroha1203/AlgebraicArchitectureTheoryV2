import Mathlib.Algebra.Field.ZMod
import Formal.SHIGURE.Part4.Ariadne.CellDiagramExample
import Formal.SHIGURE.Part4.Ariadne.AffineLawFrame

/-! # Two comparisons of three parallel operations in Example 11.18 -/

noncomputable section
namespace SHIGURE.Ariadne.ParallelEdges
open AffineTower Quiver

/-- Scalars of the translation group. -/
abbrev F := ZMod 2

/-- The common source and target of all three operations. -/
inductive Vertex
  /-- Source. -/
  | s
  /-- Target. -/
  | t

/-- The free edge and one fixed edge for each of the two faces. -/
inductive Link : Vertex → Vertex → Type
  /-- The common edge. -/
  | e : Link .s .t
  /-- The fixed side for the indicated face. -/
  | side (i : Bool) : Link .s .t

/-- No further primitive arrows. -/
instance graph : Quiver.{0} Vertex where
  Hom := Link

/-- The only edge that can be repaired. -/
def e : Edge Vertex := ⟨.s,.t,Link.e⟩

/-- The fixed edges a and b are indexed by false and true respectively. -/
def side (i : Bool) : Edge Vertex := ⟨.s,.t,Link.side i⟩

/-- Neither fixed operation is the common edge. -/
theorem side_ne (i : Bool) : side i ≠ e := by intro h; cases h

/-- The fixed names are distinguished by the face index. -/
theorem side_injective : Function.Injective side := by
  intro i j h
  cases h
  rfl

/-- All edges occur in the two comparisons. -/
theorem edges (d : Edge Vertex) : d = e ∨ ∃ i, d = side i := by
  rcases d with ⟨x,y,l⟩
  change Link x y at l
  cases l
  · exact .inl rfl
  · exact .inr ⟨_,rfl⟩

/-- Each comparison has the common operation on its left. -/
def cells : Cells.{0,0,0,0} Vertex where
  F := Bool
  src _ := .s
  tgt _ := .t
  left _ := e.2.2.toPath
  right i := (side i).2.2.toPath
  G := Empty
  start g := g.elim
  finish g := g.elim
  initial g := g.elim
  final g := g.elim
  upper g := g.elim
  lower g := g.elim

end SHIGURE.Ariadne.ParallelEdges
