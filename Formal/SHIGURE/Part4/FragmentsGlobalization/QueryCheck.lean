import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryImage

/-! # Local checks at all preservation inputs of Section 13.1 -/

noncomputable section
namespace SHIGURE.Queries
universe u v w t r z
variable {sig : Signature.{u}} {A B : Structure sig}

/-- Each check needs just the tuple and the output at one input.
For a partial operation we inspect all tuples in the source domain.
There is no reflection requirement at undefined arguments. -/
structure Checks {I : Type v} {S : I → Set (State A)} (g : ∀ i, Images B (S i)) : Prop where
  /-- Both sides of each operation square occur together. -/
  total (f : sig.Total) (x : Assignment A.carrier (sig.totalArity f).inputs) :
    ∃ i y, showsTuple (g i) x y ∧ showsValue (g i) (A.total f x) (B.total f y)
  /-- Every relation instance is tested. -/
  relation (r : sig.Rel) (x : Assignment A.carrier (sig.relInputs r)) :
    x ∈ A.relation r → ∃ i y, showsTuple (g i) x y ∧ y ∈ B.relation r
  /-- The target tuple must lie in the domain and give the recorded value. -/
  partialOp (p : sig.Partial) (x : A.partialDomain p) :
    ∃ i, ∃ y : B.partialDomain p, showsTuple (g i) x.val y.val ∧
      showsValue (g i) (A.partialValue p x) (B.partialValue p y)
  /-- Quantities include the same output test as total operations. -/
  quantity (q : sig.Quantity) (x : Assignment A.carrier (sig.quantityArity q).inputs) :
    ∃ i y, showsTuple (g i) x y ∧ showsValue (g i) (A.quantity q x) (B.quantity q y)

end SHIGURE.Queries
