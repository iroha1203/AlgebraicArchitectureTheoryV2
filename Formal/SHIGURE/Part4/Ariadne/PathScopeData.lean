import Mathlib.Algebra.Field.ZMod
import Formal.SHIGURE.Part4.Ariadne.CellDiagramExample
import Formal.SHIGURE.Part4.Ariadne.AffineLawFrame

/-! # The directed path with fixed endpoints in Example 11.15 -/

noncomputable section
namespace SHIGURE.Ariadne.TwoStep
open AffineTower Quiver

/-- The field and the affine line of translations. -/
abbrev F := ZMod 3

/-- The two endpoints and the shared vertex are distinct. -/
inductive Vertex
  /-- Fixed source. -/
  | p
  /-- Shared free middle vertex. -/
  | w
  /-- Fixed target. -/
  | q

/-- The two original typed arrows. -/
inductive Link : Vertex → Vertex → Type
  /-- From the fixed source to the middle. -/
  | first : Link .p .w
  /-- From the middle to the fixed target. -/
  | last : Link .w .q

/-- There are no other generating edges. -/
instance graph : Quiver.{0} Vertex where
  Hom := Link

/-- The first named edge. -/
def e1 : Edge Vertex := ⟨.p,.w,Link.first⟩

/-- The second named edge. -/
def e2 : Edge Vertex := ⟨.w,.q,Link.last⟩

/-- The names exhaust the dependent sum over the endpoints. -/
theorem edges (d : Edge Vertex) : d = e1 ∨ d = e2 := by
  rcases d with ⟨x,y,f⟩
  change Link x y at f
  cases f
  · exact .inl rfl
  · exact .inr rfl

/-- No faces or higher cells are imposed on the path. -/
def cells : Cells.{0,0,0,0} Vertex where
  F := Empty
  src f := f.elim
  tgt f := f.elim
  left f := f.elim
  right f := f.elim
  G := Empty
  start g := g.elim
  finish g := g.elim
  initial g := g.elim
  final g := g.elim
  upper g := g.elim
  lower g := g.elim

/-- Finiteness for the generation theorem. -/
theorem finite_cells : cells.IsFinite where
  vertices := Finite.of_surjective (fun i : Fin 3 => ![Vertex.p,.w,.q] i) (by
    rintro (_|_|_)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩)
  edges := Finite.of_surjective (fun i : Bool => if i then e2 else e1) (by
    intro d
    rcases edges d with rfl | rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩)
  faces := by change Finite Empty; infer_instance
  triples := by change Finite Empty; infer_instance

end SHIGURE.Ariadne.TwoStep
