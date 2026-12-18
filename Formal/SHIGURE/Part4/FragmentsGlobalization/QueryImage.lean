import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryMerge
import Formal.SHIGURE.Part1.StructureMaps

/-! # State images and the input tuples of preservation laws in Section 13.1

## Implementation notes

A sheet is indexed by actual source states, so it can omit states
without extending a partial map arbitrarily. A tuple check records a
target tuple and all its component images. Appending the output to
the tuple lets the converse use finite coverage once per check.
-/

noncomputable section
namespace SHIGURE.Queries
universe u v w t r z
variable {sig : Signature.{u}} {A B : Structure sig}

/-- All states of the source, with their sorts. -/
abbrev State (A : Structure sig) := Σ s, A.carrier s

/-- The image of a source state must lie in its own sort. -/
abbrev Target (B : Structure sig) (k : State A) := B.carrier k.1

/-- A partial sheet only reading images of the stated inputs. -/
abbrev Images (B : Structure sig) (S : Set (State A)) :=
  Sheet (Target (A := A) B) S

/-- The image tuple is supplied by the given sheet, component by component. -/
def showsTuple {S : Set (State A)} (g : Images B S) {Γ : List sig.SortType}
    (x : Assignment A.carrier Γ) (y : Assignment B.carrier Γ) : Prop :=
  ∀ s (i : Var Γ s), ∃ p : (⟨s,x i⟩ : State A) ∈ S, g _ p = y i

/-- The image of a specified output must occur in the same sheet. -/
def showsValue {S : Set (State A)} (g : Images B S) {s : sig.SortType}
    (x : A.carrier s) (y : B.carrier s) : Prop :=
  ∃ p : (⟨s,x⟩ : State A) ∈ S, g _ p = y

end SHIGURE.Queries
