import Formal.SHIGURE.Part4.Ariadne.PinThreeGraph

/-! # The sole internal candidate in the example of Proposition 11.10 -/

noncomputable section
namespace SHIGURE.Ariadne.Pin.Three
open AffineTower Quiver
variable (E I : Type)

variable (b : Bool)

/-- The vertex is fixed but z is always allowed. Only y is a candidate. -/
def layout : Layout (cells E I b) where
  P := {
    vertices := {.base}
    edges := ∅
    faces := ∅
    triples := ∅
    edge _ h := False.elim h
    face _ h := False.elim h
    triple _ h := False.elim h
  }
  candidates := {loop E I .y}
  outside _ _ h := False.elim h

/-- A Boolean chooses either internal permission set. -/
def scope (allow : Bool) : Set (layout E I b).Candidate := fun _ => allow = true

/-- Identity operations before any corrections. -/
def unit : Edge (Node E I) → (F ≃ᵃ[F] F) := fun _ => 1

/-- Both words have identity linear part before correction. -/
theorem align (f : (cells E I b).F) :
    (word (unit E I) ((cells E I b).left f)).linear =
      (word (unit E I) ((cells E I b).right f)).linear := by
  cases b <;> rfl

/-- All comparisons are identities. -/
abbrev data := frame (unit E I) (unit E I) (cells E I b) (fun _ => 0) (align E I b)

/-- There are no further coherence conditions in this presentation. -/
theorem coherent : (data E I b).Coherent := fun g => Empty.elim g

/-- The two possible permission sets on the repair groupoid. -/
abbrev Obj (allow : Bool) := Repair (data E I b) (layout E I b) (scope E I b allow)

/-- Read the three-element field coordinates of an actual repair. -/
def read (allow : Bool) : Obj E I b allow → Edge (Node E I) → F :=
  value (layout E I b) (unit E I) (unit E I) (fun _ => 0) (align E I b)

/-- One or two occurrences of the internal candidate. -/
def mul (a : F) : F := if b then a + a else a

/-- The second word gives exactly twice the candidate. -/
theorem twice (a : F) : mul true a = 2 * a := (two_mul a).symm

end SHIGURE.Ariadne.Pin.Three
