import Formal.SHIGURE.Part1.ValueFragments

/-! # Complete input records in Section 13.1

## Implementation notes

The observation domain records which inputs were queried. An answer
to a partial query is a Part, whose domain and value are available
even in a carrier without a default element. Using an optional output
for total queries too would allow spurious undefined answers.
-/

noncomputable section
namespace SHIGURE.Queries
universe u v w t r z
variable {sig : Signature.{u}} {X : sig.SortType → Type u}

/-- Actual tuples on fixed carriers, including tuples on which a partial
operation might not have a value. -/
inductive Input (X : sig.SortType → Type u) where
  /-- One total operation input. -/
  | total (f : sig.Total) (xs : Assignment X (sig.totalArity f).inputs)
  /-- One relation query. -/
  | relation (r : sig.Rel) (xs : Assignment X (sig.relInputs r))
  /-- Domain membership and the output if defined. -/
  | partialOp (p : sig.Partial) (xs : Assignment X (sig.partialArity p).inputs)
  /-- One quantity input. -/
  | quantity (q : sig.Quantity) (xs : Assignment X (sig.quantityArity q).inputs)

/-- The type of answers ensures totality exactly where required. -/
def Answer : Input (sig := sig) X → Type u
  | .total f _ => X (sig.totalArity f).output
  | .relation _ _ => ULift.{u} Prop
  | .partialOp p _ => Part (X (sig.partialArity p).output)
  | .quantity q _ => X (sig.quantityArity q).output

/-- All the table entries on this family of carriers. -/
abbrev Table (X : sig.SortType → Type u) := ∀ i : Input (sig := sig) X, Answer i

/-- Query the actual Chapter 1 structure. -/
def read (A : Structure sig) : Table (sig := sig) A.carrier
  | .total f xs => A.total f xs
  | .relation r xs => ULift.up (xs ∈ A.relation r)
  | .partialOp p xs => A.applyOp (.partialOp p) xs
  | .quantity q xs => A.quantity q xs

end SHIGURE.Queries
