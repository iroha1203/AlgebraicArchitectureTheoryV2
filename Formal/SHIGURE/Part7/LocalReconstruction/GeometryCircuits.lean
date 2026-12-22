import Formal.SHIGURE.Part7.LocalReconstruction.GeometryConfigurations

/-! # Finite signed observations and detector syntax (Example 22.2b)

## Implementation notes

A probe is a list, retaining order and repetitions for exact matching.
The semantics of a binary probe includes both membership tests. Reading
a detector on a list is independent of testing the list against an object.
Thus acceptance cannot inspect the residual it is supposed to refute.
-/

namespace SHIGURE.Reconstruction.Geometry.Circuit

universe u

/-- The three kinds of configuration query with one or two Atom names. -/
inductive Query (A : Type u)
  /-- Is the Atom present? -/
  | member (x : A)
  /-- Are both Atoms present and related? -/
  | related (x y : A)
  /-- Are both Atoms present and identified? -/
  | identified (x y : A)

variable {A : Type u}

/-- Read one positive query on a configuration. -/
def Query.holds (q : Query A) (c : Configuration A) : Prop :=
  match q with
  | .member x => c.member x
  | .related x y => c.member x ∧ c.member y ∧ c.related x y
  | .identified x y => c.member x ∧ c.member y ∧ c.identified x y

/-- Unary observations only test the family. -/
theorem Query.member_iff (x : A) (c : Configuration A) :
    (member x).holds c ↔ c.member x := Iff.rfl

/-- A raw relation off the family does not suffice. -/
theorem Query.related_iff (x y : A) (c : Configuration A) :
    (related x y).holds c ↔ c.member x ∧ c.member y ∧ c.related x y := Iff.rfl

/-- A raw identification off the family does not suffice. -/
theorem Query.identified_iff (x y : A) (c : Configuration A) :
    (identified x y).holds c ↔ c.member x ∧ c.member y ∧ c.identified x y := Iff.rfl

/-- A finite sequence of queries paired with required signs. -/
abbrev Datum (A : Type u) := List (Query A × Bool)

/-- Every signed observation in the sequence agrees with the configuration. -/
def Matches (d : Datum A) (c : Configuration A) : Prop :=
  ∀ q sign, (q, sign) ∈ d → (q.holds c ↔ sign = true)

/-- The empty list matches any configuration. -/
theorem matches_nil (c : Configuration A) : Matches [] c :=
  fun _ _ h => False.elim (List.not_mem_nil h)

/-- Matching a nonempty sequence tests its head and every remaining sign. -/
theorem matches_cons (q : Query A) (b : Bool) (d : Datum A) (c : Configuration A) :
    Matches ((q, b) :: d) c ↔ (q.holds c ↔ b = true) ∧ Matches d c := by
  constructor
  · exact fun h => ⟨h q b List.mem_cons_self, fun r s hr => h r s (List.mem_cons_of_mem _ hr)⟩
  · intro h r s hr
    rcases List.mem_cons.mp hr with hq | ht
    · cases hq
      exact h.1
    · exact h.2 r s ht

/-- Finite syntax for a detector, separate from its one-sided correctness test. -/
inductive Code (A : Type u)
  /-- Accept no input. -/
  | reject
  /-- Accept exactly one specified signed list. -/
  | exactly (pattern : Datum A)
  /-- Accept the union of two finite tests. -/
  | either (left right : Code A)

/-- Truth of the acceptance bit. This definition needs no decidable equality on Atoms. -/
def Code.Accepts : Code A → Datum A → Prop
  | .reject, _ => False
  | .exactly pattern, d => pattern = d
  | .either l r, d => l.Accepts d ∨ r.Accepts d

/-- A rejecting code cannot produce a certificate of failure. -/
theorem Code.reject_never (d : Datum A) : ¬ reject.Accepts d := fun h => h

/-- Exact acceptance retains order, sign and multiplicity. -/
theorem Code.exactly_iff (p d : Datum A) : (exactly p).Accepts d ↔ p = d := Iff.rfl

/-- Either branch may witness acceptance. -/
theorem Code.either_iff (l r : Code A) (d : Datum A) :
    (either l r).Accepts d ↔ l.Accepts d ∨ r.Accepts d := Iff.rfl

end SHIGURE.Reconstruction.Geometry.Circuit
