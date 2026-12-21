import Formal.SHIGURE.Part7.LocalReconstruction.FiniteTables
import Formal.SHIGURE.Part1.Models

/-! # Primitive slots and the two graph conditions of Construction 22.1

## Implementation notes

The carriers vary with the object and never with its finite support.
Membership uses a lifted proposition, with its two possible values by
propositional extensionality. This avoids a decidability requirement on
the original relations. Quantities and nullary total operations
have slots in their own output types. The value of a constant is a
second way to read the same output as its total graph. We check the
two entries against each other in condition 1, using only singletons.
-/

universe u

namespace SHIGURE.Reconstruction

/-- The primitive items of Construction 22.1 on a fixed family of carriers. -/
inductive Slot {σ : Signature.{u}} (X : σ.SortType → Type u) : Type u
  /-- Every pair of arguments and candidate result for a total operation. -/
  | total (f : σ.Total) (x : Assignment X (σ.totalArity f).inputs) (y : X (σ.totalArity f).output)
  /-- A constant value can be read without listing candidate outputs. -/
  | constant (f : σ.Total) (nullary : (σ.totalArity f).inputs = [])
      (x : Assignment X (σ.totalArity f).inputs)
  /-- Truth of a relation at this tuple. -/
  | relation (r : σ.Rel) (x : Assignment X (σ.relInputs r))
  /-- The domain bit is independent of the partial graph before validation. -/
  | domain (p : σ.Partial) (x : Assignment X (σ.partialArity p).inputs)
  /-- Every pair of arguments and candidate result for a partial operation. -/
  | partialOp (p : σ.Partial) (x : Assignment X (σ.partialArity p).inputs)
      (y : X (σ.partialArity p).output)
  /-- Quantities and marked constants retain values. -/
  | quantity (q : σ.Quantity) (x : Assignment X (σ.quantityArity q).inputs)

variable {σ : Signature.{u}} {X : σ.SortType → Type u}

/-- Membership bits and actual output values can occur in the same table. -/
def Slot.Value : Slot (σ := σ) X → Type u
  | .total .. | .relation .. | .domain .. | .partialOp .. => ULift.{u} Prop
  | .constant f _ _ => X (σ.totalArity f).output
  | .quantity q _ => X (σ.quantityArity q).output

/-- The table data in Construction 22.1 before any conditions on operations or Laws. -/
abbrev Primitive {σ : Signature.{u}} (X : σ.SortType → Type u) :=
  Tables (Slot.Value (σ := σ) (X := X))

namespace Primitive

/-- Relation membership from a singleton. -/
def relation (a : Primitive (σ := σ) X) (r : σ.Rel) :
    Set (Assignment X (σ.relInputs r)) := {x | (a.value (.relation r x)).down}

/-- Membership in a partial domain from a singleton. -/
def domain (a : Primitive (σ := σ) X) (p : σ.Partial) :
    Set (Assignment X (σ.partialArity p).inputs) := {x | (a.value (.domain p x)).down}

/-- The graph used by the term evaluator, including the graph of a marked quantity. -/
def graph (a : Primitive (σ := σ) X) (o : Operation σ) :
    Assignment X o.arity.inputs → X o.arity.output → Prop :=
  match o with
  | .total f => fun x y => (a.value (.total f x y)).down
  | .partialOp p => fun x y => (a.value (.partialOp p x y)).down
  | .quantity q => fun x y => a.value (.quantity q x) = y

/-- Conditions 1 and 2 use only the entries of the table. For arity zero the
recorded value is required to be the unique output in condition 1. -/
structure Valid (a : Primitive (σ := σ) X) : Prop where
  /-- Every total graph is single-valued and everywhere defined. -/
  total : ∀ f, GraphPresentation.IsTotal (graph a (.total f))
  /-- The two readings of a nullary symbol name the same value. -/
  constant : ∀ f h x, graph a (.total f) x (a.value (.constant f h x))
  /-- Every partial graph has exactly the marked domain and is single-valued there. -/
  partialOp : ∀ p, GraphPresentation.IsPartial (domain a p) (graph a (.partialOp p))

/-- Read off all finite tables of a Part 1 structure. -/
def read (A : Structure σ) : Primitive (σ := σ) A.carrier :=
  Tables.read fun s => match s with
  | .total f x y => ULift.up (A.Graph (.total f) x y)
  | .constant f _ x => A.total f x
  | .relation r x => ULift.up (x ∈ A.relation r)
  | .domain p x => ULift.up (x ∈ A.partialDomain p)
  | .partialOp p x y => ULift.up (A.Graph (.partialOp p) x y)
  | .quantity q x => A.quantity q x

/-- Reading preserves and reflects the primitive operation graph on every tuple. -/
theorem graph_read (A : Structure σ) (o : Operation σ) (x y) :
    graph (read A) o x y ↔ A.Graph o x y := by
  cases o with
  | total | partialOp => exact Iff.rfl
  | quantity q => exact (A.graph_quantity_iff q x y).symm

/-- A structure supplies both graph conditions directly by Equation (1.1). -/
theorem valid_read (A : Structure σ) : Valid (read A) :=
  ⟨GraphPresentation.total_valid A, fun f _ x => (A.graph_total_iff f x _).mpr rfl,
    GraphPresentation.partial_valid A⟩

/-- Assemble from unique outputs. No operation or witness is supplied to this function. -/
noncomputable def assemble (a : Primitive (σ := σ) X) (h : Valid a) : Structure σ where
  carrier := X
  total f x := Classical.choose ((h.total f).2 x)
  relation := relation a
  partialDomain := domain a
  partialValue p x := Classical.choose ((h.partialOp p).2.2 x x.property)
  quantity q x := a.value (.quantity q x)

/-- A membership bit of a valid graph is recovered in both directions, also off the domain. -/
theorem graph_assemble (a : Primitive (σ := σ) X) (h : Valid a) (o : Operation σ) (x y) :
    graph a o x y ↔ (assemble a h).Graph o x y := by
  cases o with
  | total f =>
    rw [Structure.graph_total_iff]
    have h₁ : graph a (.total f) x ((assemble a h).total f x) :=
      Classical.choose_spec ((h.total f).2 x)
    exact ⟨fun h₂ => (h.total f).1 h₁ h₂, fun e => e ▸ h₁⟩
  | quantity q => exact ((assemble a h).graph_quantity_iff q x y).symm
  | partialOp p =>
    rw [Structure.graph_partial_iff]
    have h₁ (hx : x ∈ domain a p) :
        graph a (.partialOp p) x ((assemble a h).partialValue p ⟨x, hx⟩) :=
      Classical.choose_spec ((h.partialOp p).2.2 x hx)
    constructor
    · intro hy
      have hx := (h.partialOp p).2.1 x y hy
      exact ⟨hx, (h.partialOp p).1 (h₁ hx) hy⟩
    · rintro ⟨hx, rfl⟩
      exact h₁ hx

/-- The value reconstructed from the total graph is the value recorded in a single slot. -/
theorem assemble_constant (a : Primitive (σ := σ) X) (h : Valid a)
    (f : σ.Total) (hf : (σ.totalArity f).inputs = []) (x) :
    (assemble a h).total f x = a.value (.constant f hf x) :=
  ((assemble a h).graph_total_iff f x _).mp
    ((graph_assemble a h (.total f) x _).mp (h.constant f hf x))

/-- Theorem 22.2. Restriction compatibility upgrades singleton recovery to every finite support. -/
theorem read_assemble (a : Primitive (σ := σ) X) (h : Valid a) :
    read (assemble a h) = a := by
  apply Tables.ext
  intro s
  cases s with
  | relation | domain | quantity => rfl
  | constant f hf x => exact assemble_constant a h f hf x
  | total f x y => exact congrArg ULift.up (propext (graph_assemble a h (.total f) x y).symm)
  | partialOp p x y =>
    exact congrArg ULift.up (propext (graph_assemble a h (.partialOp p) x y).symm)

/-- The structure round trip recovers every primitive component on its original carriers. -/
theorem assemble_read (A : Structure σ) : assemble (read A) (valid_read A) = A := by
  let B := assemble (read A) (valid_read A)
  have graphs (o : Operation σ) (x y) : B.Graph o x y ↔ A.Graph o x y :=
    (graph_assemble _ (valid_read A) o x y).symm.trans (graph_read A o x y)
  refine Structure.ext rfl ?_ HEq.rfl HEq.rfl ?_ HEq.rfl
  · refine heq_of_eq (funext fun f => funext fun x => ?_)
    exact (B.graph_total_iff _ _ _).mp
      ((graphs (.total f) x _).mpr ((A.graph_total_iff f x _).mpr rfl))
  · refine heq_of_eq (funext fun p => funext fun x => ?_)
    have hx := (graphs (.partialOp p) x.val _).mpr ((A.graph_partial_iff p x.val _).mpr
      ⟨x.property, rfl⟩)
    exact ((B.graph_partial_iff _ _ _).mp hx).choose_spec

end Primitive
end SHIGURE.Reconstruction
