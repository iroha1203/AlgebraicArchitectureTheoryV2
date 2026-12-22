import Formal.SHIGURE.Part4.DoubleDescent.DomainLawsInclusion
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainObjects

/-! # Inclusion Laws on affine coefficient tables in Theorem 22.2a(1)

## Implementation notes

Use the very same typed pair of declarations as Setting 10.1. The input
list can contain repetitions or be empty. Each side can independently
refer to a relation or to the domain of a partial operation. The local
test compares two primitive answers at the same tensor, without a factor
map or a premise about the assembled structure.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorDomains.Inclusions

open TensorRealization TensorDomainStructure DomainLaws
open SHIGURE.TensorDomains (Slot inputs)

variable {R : Type u} [CommRing R] {σ : Signature.{u}} {ss : List σ.SortType}

/-- The actual submodule at a declaration of the affine diagram. -/
def slot (A : Diagrams R σ) :
    (d : Slot σ) → Submodule R (InputTensor R A.carrier (inputs σ d))
  | .inl r => A.rel r
  | .inr p => A.dom p

/-- Put the specified submodule in the common input tensor of the clause. -/
def declared (A : Diagrams R σ) (d : At σ ss) :
    Submodule R (InputTensor R A.carrier ss) :=
  d.property ▸ slot A d.val

/-- The actual submodule order imposes no choice of a factorization. -/
def Holds (A : Diagrams R σ) (c : Clause σ) : Prop :=
  declared A c.2.1 ≤ declared A c.2.2

/-- Look up the independent membership table at a single declaration. -/
def field (A : Object R σ) :
    (d : Slot σ) → DomainTables R (InputTensor R A.ordinary.assemble.carrier (inputs σ d))
  | .inl r => A.rel r
  | .inr p => (A.op p).domain

/-- Restate a membership query on the input list shared by the two sides. -/
def entry (A : Object R σ) (d : At σ ss) :
    DomainTables R (InputTensor R A.ordinary.assemble.carrier ss) :=
  d.property ▸ field A d.val

/-- Compare just the two answers, universally over the common input tensor. -/
def Tests (A : Object R σ) (c : Clause σ) : Prop :=
  ∀ x, (entry A c.2.1).member.value x → (entry A c.2.2).member.value x

/-- No information is lost when moving a declaration into a typed clause. -/
theorem declared_mk (A : Diagrams R σ) (d : Slot σ) :
    declared A (ss := inputs σ d) ⟨d, rfl⟩ = slot A d := rfl

/-- The relation declaration denotes the corresponding submodule. -/
theorem slot_relation (A : Diagrams R σ) (r : σ.Rel) :
    slot A (.inl r) = A.rel r := rfl

/-- The partial declaration denotes its domain and forgets its values. -/
theorem slot_partial (A : Diagrams R σ) (p : σ.Partial) :
    slot A (.inr p) = A.dom p := rfl

/-- The primitive answer detects membership in the actual named submodule. -/
theorem entry_iff (A : Object R σ) (d : At σ ss) (x) :
    (entry A d).member.value x ↔ x ∈ declared A.assemble d := by
  obtain ⟨d, rfl⟩ := d
  cases d with
  | inl r => exact A.relation_iff r x
  | inr p => exact A.domain_iff p x

/-- Compare a pair of submodules by the actual order relation. -/
theorem holds_iff (A : Diagrams R σ) (c : Clause σ) :
    Holds A c ↔ declared A c.2.1 ≤ declared A c.2.2 := Iff.rfl

/-- The table implication preserves and reflects each inclusion Law. -/
theorem tests_iff (A : Object R σ) (c : Clause σ) :
    Tests A c ↔ Holds A.assemble c := by
  constructor
  · intro h x hx
    exact (entry_iff A _ x).mp (h x ((entry_iff A _ x).mpr hx))
  · intro h x hx
    exact (entry_iff A _ x).mpr (h ((entry_iff A _ x).mp hx))

end SHIGURE.Reconstruction.TensorDomains.Inclusions
