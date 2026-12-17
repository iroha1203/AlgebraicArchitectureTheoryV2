import Formal.SHIGURE.Part4.Ariadne.CellDiagramExample
import Formal.SHIGURE.Part4.Ariadne.AffineLawFrame

/-! # The repeated loop and the empty word in Example 11.17 -/

noncomputable section
namespace SHIGURE.Ariadne.DoubleLoop
open AffineTower Quiver

/-- The two primitive loop names. -/
inductive Name
  /-- The reflection traversed twice. -/
  | a
  /-- The final candidate. -/
  | b

/-- The single vertex. -/
abbrev p := SingleObj.star Name

/-- Realize a name at the unique vertex. -/
def loop (n : Name) : Edge (SingleObj Name) := ⟨p,p,n⟩

/-- No other edges are present. -/
theorem edges (d : Edge (SingleObj Name)) : d = loop .a ∨ d = loop .b := by
  rcases d with ⟨⟨⟩,⟨⟩,_|_⟩
  · exact .inl rfl
  · exact .inr rfl

/-- One face traverses the reflection twice, then the candidate. -/
def cells : Cells.{0,0,0,0} (SingleObj Name) where
  F := Unit
  src _ := p
  tgt _ := p
  left _ := ((loop .a).2.2.toPath.cons (loop .a).2.2).cons (loop .b).2.2
  right _ := .nil
  G := Empty
  start g := g.elim
  finish g := g.elim
  initial g := g.elim
  final g := g.elim
  upper g := g.elim
  lower g := g.elim

/-- The complete finite input. -/
theorem finite_cells : cells.IsFinite where
  vertices := by change Finite Unit; infer_instance
  edges := by
    let u : Bool → Edge (SingleObj Name) := fun i => if i then loop .b else loop .a
    apply Finite.of_surjective u
    intro d
    rcases edges d with rfl | rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  faces := by change Finite Unit; infer_instance
  triples := by change Finite Empty; infer_instance

end SHIGURE.Ariadne.DoubleLoop
