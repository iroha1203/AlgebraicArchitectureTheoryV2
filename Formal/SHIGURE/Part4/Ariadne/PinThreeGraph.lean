import Formal.SHIGURE.Part4.Ariadne.PinContextActual
import Mathlib.Algebra.Field.ZMod

/-! # Two affine regions in the example of Proposition 11.10

## Implementation notes

We start with one fixed vertex and two unfixed loops z and y.
The second region uses the word yy in place of y. E indexes
additional free internal loops and I indexes isolated internal
vertices, so Empty removes either extension independently.
-/

noncomputable section
namespace SHIGURE.Ariadne.Pin.Three
open AffineTower Quiver
variable (E I : Type)

/-- The three-element field, also used as its own affine space. -/
abbrev F := ZMod 3

/-- Distinct primitive names even though all endpoints coincide. -/
inductive Name (E : Type)
  /-- The shared loop. -/
  | z
  /-- The internal candidate. -/
  | y
  /-- An unconstrained internal loop. -/
  | extra (e : E)

/-- Only the common vertex is fixed. -/
inductive Node (E I : Type)
  /-- The endpoint of every loop. -/
  | base
  /-- An optional free vertex. -/
  | isolated (i : I)

/-- An isolated vertex has no incident edge. -/
instance graph : Quiver.{0} (Node E I) where
  Hom x y := {_n : Name E // x = .base ∧ y = .base}

/-- The loop with a given name. -/
def loop (n : Name E) : Edge (Node E I) :=
  ⟨.base, .base, ⟨n, rfl, rfl⟩⟩

/-- Read the name without identifying parallel loops. -/
def name (e : Edge (Node E I)) : Name E := e.2.2.val

/-- Every edge has both endpoints fixed, even after adding vertices. -/
theorem loop_name (e : Edge (Node E I)) : loop E I (name E I e) = e := by
  rcases e with ⟨x, y, f⟩
  change {_n : Name E // x = .base ∧ y = .base} at f
  rcases f with ⟨n, rfl, rfl⟩
  rfl

/-- Choose the right side y or yy of the comparison with z. -/
def rhs (b : Bool) : Path (Node.base : Node E I) .base :=
  let a := (loop E I .y).2.2
  if b then a.toPath.cons a else a.toPath

/-- A single face and no three-cells. -/
def cells (b : Bool) : Cells.{0,0,0,0} (Node E I) where
  F := Unit
  src _ := .base
  tgt _ := .base
  left _ := (loop E I .z).2.2.toPath
  right _ := rhs E I b
  G := Empty
  start g := g.elim
  finish g := g.elim
  initial g := g.elim
  final g := g.elim
  upper g := g.elim
  lower g := g.elim

end SHIGURE.Ariadne.Pin.Three
