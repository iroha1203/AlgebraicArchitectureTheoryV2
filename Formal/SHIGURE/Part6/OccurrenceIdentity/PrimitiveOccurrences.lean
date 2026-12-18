import Formal.SHIGURE.Part1.Signature

/-! # Primitive occurrences and their functional closure (17.1–17.2)

## Implementation notes

The carrier family is a parameter so a fixed value sort uses its prescribed type
literally. Rows are Chapter 1 assignments. Placing the output first in a graph row
lets us split it with head and tail, and use one signed table API for all records.
A structure would force totality on missing inputs. Only the partial domain
convention is imposed on these data.
-/

namespace SHIGURE.Occurrence

universe u

/-- The three kinds of signed tables in Definition 17.1. -/
inductive Table (σ : Signature.{u}) where
  | graph (e : Operation σ)
  | domain (p : σ.Partial)
  | relation (r : σ.Rel)

variable {σ : Signature.{u}} {E : σ.SortType → Type u}

/-- Context of a signed record, with graph output included. -/
def Table.context : Table σ → List σ.SortType
  | .graph e => e.arity.output :: e.arity.inputs
  | .domain p => (σ.partialArity p).inputs
  | .relation r => σ.relInputs r

/-- The records of Definition 17.1 on the given carriers. Missing rows are unconstrained. -/
structure System {σ : Signature.{u}} (E : σ.SortType → Type u) where
  /-- Sorts whose assigned carrier is the prescribed value set. -/
  fixed : Set σ.SortType
  /-- Requested identifications, before equivalence closure. -/
  request : ∀ s, E s → E s → Prop
  /-- Positive and explicit negative records, indexed by true and false respectively. -/
  rows : Bool → (t : Table σ) → Set (Assignment E t.context)
  /-- Recording a partial value records membership of its input in the domain. -/
  output_domain : ∀ p x, x ∈ rows true (.graph (.partialOp p)) →
    x.tail ∈ rows true (.domain p)

/-- Coordinatewise relation on Chapter 1 assignments, including the empty product. -/
def Related (θ : ∀ s, Setoid (E s)) {Γ : List σ.SortType} (x y : Assignment E Γ) : Prop :=
  ∀ ⦃s⦄ (i : Var Γ s), (θ s).r (x i) (y i)

/-- Coordinatewise quotient map for the record images of Theorem 17.2. -/
def project (θ : ∀ s, Setoid (E s)) {Γ : List σ.SortType} (x : Assignment E Γ) :
    Assignment (fun s => Quotient (θ s)) Γ :=
  ⟨fun {s} i => Quotient.mk (θ s) (x i)⟩

/-- The kernel of the tuple projection is the product relation. -/
theorem project_eq_iff (θ : ∀ s, Setoid (E s)) {Γ : List σ.SortType} (x y : Assignment E Γ) :
    project θ x = project θ y ↔ Related θ x y := by
  constructor
  · intro h s i
    exact Quotient.exact (congrArg (fun z => z.get i) h)
  · intro h
    exact Assignment.ext fun i => Quotient.sound (h i)

namespace System

variable (P : System (σ := σ) E) (θ : ∀ s, Setoid (E s))

/-- Equation (17.1) uses only pairs of recorded outputs. -/
def Functional : Prop :=
  ∀ (e : Operation σ) (x y : Assignment E (Table.graph e).context),
    x ∈ P.rows true (.graph e) → y ∈ P.rows true (.graph e) →
    Related θ x.tail y.tail → (θ e.arity.output).r x.head y.head

/-- Inclusion of the requests, independent of consistency. -/
def Extends : Prop :=
  ∀ s x y, P.request s x y → (θ s).r x y

/-- The two tests of Theorem 17.2, before forming quotient images. -/
def Compatible : Prop :=
  (∀ s ∈ P.fixed, ∀ x y, (θ s).r x y → x = y) ∧
  ∀ t x y, x ∈ P.rows true t → y ∈ P.rows false t → ¬ Related θ x y

/-- Ordinary set image of either sign of any primitive table. -/
def imageRows (b : Bool) (t : Table σ) : Set (Assignment (fun s => Quotient (θ s)) t.context) :=
  project θ '' P.rows b t

/-- Distinguishing values and disjoint signed images on the actual quotients. -/
def Separated : Prop :=
  (∀ s ∈ P.fixed, Function.Injective (Quotient.mk (θ s))) ∧
  ∀ t x, x ∈ P.imageRows θ true t → x ∉ P.imageRows θ false t

/-- The intersection construction of Theorem 17.2, for arbitrary occurrence sets. -/
def closure (s : σ.SortType) : Setoid (E s) where
  r x y := ∀ φ : ∀ t, Setoid (E t), P.Extends φ → P.Functional φ → (φ s).r x y
  iseqv := {
    refl := fun x φ _ _ => (φ s).refl x
    symm := fun h φ a b => (φ s).symm (h φ a b)
    trans := fun h k φ a b => (φ s).trans (h φ a b) (k φ a b) }

/-- Theorem 17.2, every generating pair belongs to the intersection. -/
theorem closure_extends : P.Extends P.closure :=
  fun s x y h _ a _ => a s x y h

/-- Theorem 17.2, each upper bound identifies the recorded outputs. -/
theorem closure_functional : P.Functional P.closure := by
  intro e x y hx hy h φ a b
  exact b e x y hx hy fun _ i => h i φ a b

/-- Theorem 17.2, leastness in each sort, also for inconsistent systems. -/
theorem closure_le (a : P.Extends θ) (b : P.Functional θ) (s) {x y : E s}
    (h : (P.closure s).r x y) : (θ s).r x y := h θ a b

end System
end SHIGURE.Occurrence
