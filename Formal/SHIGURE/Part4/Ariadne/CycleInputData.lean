import Mathlib.Algebra.Field.ZMod
import Formal.SHIGURE.Part4.Ariadne.CellDiagramExample
import Formal.SHIGURE.Part4.Ariadne.AffineLawFrame

/-! # Two opposite arrows in Example 11.16 -/

noncomputable section
namespace SHIGURE.Ariadne.RoundTrip
open AffineTower Quiver

/-- Scalars for the two-dimensional plane. -/
abbrev F := ZMod 3

/-- The coefficient plane. -/
abbrev A := F × F

/-- The source and target of the outward arrow. -/
inductive Vertex
  /-- The initial point. -/
  | s
  /-- The turning point. -/
  | t

/-- Two directed generators with opposite endpoints. -/
inductive Link : Vertex → Vertex → Type
  /-- Outward. -/
  | e : Link .s .t
  /-- Return. -/
  | f : Link .t .s

/-- Keep only the two primitive operations. -/
instance graph : Quiver.{0} Vertex where
  Hom := Link

/-- The outward edge. -/
def e : Edge Vertex := ⟨.s,.t,Link.e⟩

/-- The return edge. -/
def f : Edge Vertex := ⟨.t,.s,Link.f⟩

/-- Exhaust the actual directed edges. -/
theorem edges (d : Edge Vertex) : d = e ∨ d = f := by
  rcases d with ⟨x,y,a⟩
  change Link x y at a
  cases a
  · exact .inl rfl
  · exact .inr rfl

/-- The cycle has no imposed equation. -/
def cells : Cells.{0,0,0,0} Vertex where
  F := Empty
  src i := i.elim
  tgt i := i.elim
  left i := i.elim
  right i := i.elim
  G := Empty
  start g := g.elim
  finish g := g.elim
  initial g := g.elim
  final g := g.elim
  upper g := g.elim
  lower g := g.elim

/-- Finiteness of the cycle for Theorem 11.7. -/
theorem finite_cells : cells.IsFinite where
  vertices := Finite.of_surjective (fun i : Bool => if i then Vertex.t else .s) (by
    rintro (_|_)
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩)
  edges := Finite.of_surjective (fun i : Bool => if i then f else e) (by
    intro d
    rcases edges d with rfl | rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩)
  faces := by change Finite Empty; infer_instance
  triples := by change Finite Empty; infer_instance

end SHIGURE.Ariadne.RoundTrip
