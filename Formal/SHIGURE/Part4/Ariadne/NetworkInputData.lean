import Formal.SHIGURE.Part4.Ariadne.CellDiagramExample
import Formal.SHIGURE.Part4.Ariadne.AffineLawFrame

/-! # Six named loops and both actual faces of Example 11.14 -/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower Quiver

/-- The six names use the same source and target. -/
inductive Name
  /-- The shared, always allowed edge. -/
  | e
  /-- The repeated internal edge. -/
  | a
  /-- The candidate shared by both faces. -/
  | b
  /-- The candidate occurring only in the second face. -/
  | c
  /-- The fixed right side of the first face. -/
  | rx
  /-- The fixed right side of the second face. -/
  | ry

/-- The sole vertex of the presentation. -/
abbrev p := SingleObj.star Name

/-- Each primitive operation is a loop at the common fixed point. -/
def loop (n : Name) : Edge (SingleObj Name) := ⟨p, p, n⟩

/-- Keep distinct names even though all endpoints agree. -/
def name (e : Edge (SingleObj Name)) : Name := e.2.2

/-- No further operations occur in the presentation. -/
theorem loop_name (e : Edge (SingleObj Name)) : loop (name e) = e := by
  rcases e with ⟨⟨⟩,⟨⟩,_⟩
  rfl

/-- The two words are stored in travel order, so both occurrences
of the same internal loop must be evaluated. -/
def cells : Cells.{0,0,0,0} (SingleObj Name) where
  F := Bool
  src _ := p
  tgt _ := p
  left
    | false => (loop .b).2.2.toPath.cons (loop .e).2.2
    | true => ((((loop .c).2.2.toPath.cons (loop .a).2.2).cons
        (loop .b).2.2).cons (loop .a).2.2).cons (loop .e).2.2
  right
    | false => (loop .rx).2.2.toPath
    | true => (loop .ry).2.2.toPath
  G := Empty
  start g := g.elim
  finish g := g.elim
  initial g := g.elim
  final g := g.elim
  upper g := g.elim
  lower g := g.elim

/-- This presentation is finite in all four degrees. -/
theorem finite_cells : cells.IsFinite where
  vertices := by change Finite Unit; infer_instance
  edges := by
    let a : Fin 6 → Name := ![.e,.a,.b,.c,.rx,.ry]
    have h : Function.Surjective a := by
      rintro (_|_|_|_|_|_)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩
      · exact ⟨5,rfl⟩
    letI := Finite.of_surjective a h
    exact Finite.of_surjective loop fun e => ⟨_, loop_name e⟩
  faces := by change Finite Bool; infer_instance
  triples := by change Finite Empty; infer_instance

end SHIGURE.Ariadne.Network
