import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryDecode
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryMerge

/-! # Finite record semantics of atoms in Section 13.1

## Implementation notes

An unrecorded entry gives no positive evidence. This differs from
recording the absence of a value. Under disjunction and existential
quantification only the evidence for one branch or witness is needed.
We therefore test every witnessed antecedent for a later witnessed
conclusion. We do not assume finitary detection of a false existential.
-/

noncomputable section
namespace SHIGURE.Queries
universe u v w t r z
variable {sig : Signature.{u}} {X : sig.SortType → Type u}
  {Γ : List sig.SortType}

/-- Evidence for one recorded entry, supplied either locally or globally. -/
abbrev Facts (X : sig.SortType → Type u) := ∀ k : Input (sig := sig) X, Answer k → Prop

/-- The record need only supply the entry used in this atom. -/
def atom (R : Facts (sig := sig) X) (e : Assignment X Γ) : Atomic sig Γ → Prop
  | .eq x y => e x = e y
  | .rel r v => R (.relation r (e.pull v)) ⟨True⟩
  | .domain p v => ∃ y, R (.partialOp p (e.pull v)) (Part.some y)
  | .graph (.total f) v y => R (.total f (e.pull v)) (e y)
  | .graph (.partialOp p) v y => R (.partialOp p (e.pull v)) (Part.some (e y))
  | .graph (.quantity q) v y => R (.quantity q (e.pull v)) (e y)

/-- Existential witnesses live in the full fixed carrier, even for
the interpretation based on a finite set of recorded inputs. -/
def verified (R : Facts (sig := sig) X) :
    {Δ : List sig.SortType} → Formula sig Δ → Assignment X Δ → Prop
  | _, .truth, _ => True
  | _, .falsehood, _ => False
  | _, .atom a, e => atom R e a
  | _, .conj p q, e => verified R p e ∧ verified R q e
  | _, .disj p q, e => verified R p e ∨ verified R q e
  | _, @Formula.ex _ _ s p, e => ∃ x : X s, verified R p (.cons x e)

/-- A sheet entails exactly its recorded entries. -/
def supplied {S : Set (Input (sig := sig) X)} (a : Sheet Answer S) : Facts (sig := sig) X :=
  fun k x => ∃ h : k ∈ S, a k h = x

/-- A complete table supplies a unique answer for every key. -/
def all (a : Table (sig := sig) X) : Facts (sig := sig) X := fun k x => a k = x

end SHIGURE.Queries
