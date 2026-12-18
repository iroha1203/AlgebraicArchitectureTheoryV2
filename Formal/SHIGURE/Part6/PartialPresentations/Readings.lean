import Formal.SHIGURE.Part6.PartialPresentations.Connectives
import Formal.SHIGURE.Part6.PartialPresentations.PresentationCompletion

/-! # The input to strong Kleene evaluation (Construction 18.5)

## Implementation notes

Term values have a separate state for undefinedness. A reading table
indexes primitive facts by the exact typed tuples of Part 1. Its local
validity condition concerns only primitive lookups. Neither evaluation of
composite expressions nor preservation by logical operations is an input.
-/

namespace SHIGURE.Observation

universe u
variable {α : Type u} {σ : Signature.{u}} {F : Frame σ}

/-- The three possible statuses of a term. Only one carries a value. -/
inductive Estimate (α : Type u)
  | known (a : α)
  | undefined
  | unknown

/-- Compatibility with the graph of classical evaluation. -/
def Estimate.Correct (v : Estimate α) (p : α → Prop) : Prop :=
  (∀ a, v = .known a → p a) ∧ (v = .undefined → ∀ a, ¬ p a)

/-- A known reading must be realized. -/
@[simp] theorem Estimate.known_iff (a : α) (p : α → Prop) :
    (known a).Correct p ↔ p a := by simp [Correct]

/-- A definitely undefined term has no classical output. -/
@[simp] theorem Estimate.undefined_iff (p : α → Prop) :
    undefined.Correct p ↔ ∀ a, ¬ p a := by simp [Correct]

/-- Unconfirmed data impose no classical constraint. -/
@[simp] theorem Estimate.unknown_correct (p : α → Prop) : unknown.Correct p := by
  simp [Correct]

/-- Primitive observations, before substituting terms for their arguments. -/
structure Readings (F : Frame σ) where
  /-- Output status on an actual tuple. -/
  output : (e : Operation σ) → Assignment F.carrier e.arity.inputs →
    Estimate (F.carrier e.arity.output)
  /-- Recorded relation membership. -/
  rel : (r : σ.Rel) → Assignment F.carrier (σ.relInputs r) → Truth
  /-- Recorded membership in the domain of a partial operation. -/
  domain : (p : σ.Partial) → Assignment F.carrier (σ.partialArity p).inputs → Truth
  /-- Recorded graph membership at one proposed output. -/
  graph : (e : Operation σ) → Assignment F.carrier e.arity.inputs → F.carrier e.arity.output → Truth

/-- A candidate realizes the primitive readings. -/
structure Readings.Agrees (d : Readings F) (w : World F) : Prop where
  /-- The term lookup and graph agree when conclusive. -/
  output : ∀ e x, (d.output e x).Correct (w.model.Graph e x)
  /-- Relation bits are correct. -/
  rel : ∀ r x, (d.rel r x).Allows (x ∈ w.model.relation r)
  /-- Domain bits are correct. -/
  domain : ∀ p x, (d.domain p x).Allows (x ∈ w.model.partialDomain p)
  /-- Graph bits are correct even on inputs with no result. -/
  graph : ∀ e x y, (d.graph e x y).Allows (w.model.Graph e x y)

end SHIGURE.Observation
