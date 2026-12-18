import Formal.SHIGURE.Part6.PartialPresentations.World

/-! # Partial presentations and the completion fiber of Definition 18.1

## Implementation notes

A value entry is a positive graph requirement. A membership entry stores
one bit and can therefore specify absence as well as presence. Omitting an
entry puts no restriction on that item. Lifting Bool allows the same slot
interface at every carrier universe. Equality of types enforces the typing
of slot references. Extra reference and structure-class constraints belong
to the fixed background. No Law being evaluated is an argument to Comp.
-/

namespace SHIGURE.Observation

universe u
variable {σ : Signature.{u}} {F : Frame σ}

/-- Either a known value or a reference to a slot of the same type. -/
inductive Source (F : Frame σ) (α : Type u)
  | known (a : α)
  | slot (ξ : F.Slot) (type : F.Value ξ = α)

/-- Read every occurrence of a given name from the same assignment. -/
def Source.read {α : Type u} (w : World F) : Source F α → α
  | .known a => a
  | .slot ξ h => cast h (w.slot ξ)

/-- Boolean membership data can themselves be shared. -/
abbrev Flag (F : Frame σ) := Source F (ULift.{u} Bool)

/-- A single typed record on the fixed carriers. -/
inductive Entry (F : Frame σ)
  | output (e : Operation σ) (x : Assignment F.carrier e.arity.inputs)
      (y : Source F (F.carrier e.arity.output))
  | relation (r : σ.Rel) (x : Assignment F.carrier (σ.relInputs r)) (bit : Flag F)
  | domain (p : σ.Partial) (x : Assignment F.carrier (σ.partialArity p).inputs) (bit : Flag F)
  | graph (e : Operation σ) (x : Assignment F.carrier e.arity.inputs)
      (y : F.carrier e.arity.output) (bit : Flag F)

/-- The primitive item agrees with the record and its possibly shared value. -/
def Entry.Matches (w : World F) : Entry F → Prop
  | .output e x y => w.model.Graph e x (y.read w)
  | .relation r x b => x ∈ w.model.relation r ↔ (b.read w).down = true
  | .domain p x b => x ∈ w.model.partialDomain p ↔ (b.read w).down = true
  | .graph e x y b => w.model.Graph e x y ↔ (b.read w).down = true

/-- A recorded output, including a value slot, imposes domain membership. -/
theorem Entry.output_partial_iff (w : World F) (p : σ.Partial) (x y) :
    Entry.Matches w (.output (.partialOp p) x y) ↔
      ∃ hx : x ∈ w.model.partialDomain p, w.model.partialValue p ⟨x, hx⟩ = y.read w :=
  w.model.graph_partial_iff _ _ _

/-- Explicit undefinedness rules out every pair, without adding an output value. -/
theorem Entry.undefined_iff (w : World F) (p : σ.Partial) (x) :
    Entry.Matches w (.domain p x (.known ⟨false⟩)) ↔
      ∀ y, Entry.Matches w (.graph (.partialOp p) x y (.known ⟨false⟩)) := by
  simp only [Matches, Source.read, Bool.false_eq_true, iff_false]
  exact w.undefined_iff p x

/-- A structural background and the separately removable records. -/
structure Presentation (F : Frame σ) where
  /-- Declared structural and reference conditions. -/
  background : Set (World F)
  /-- No condition is imposed merely by a missing entry. -/
  records : Set (Entry F)

namespace Presentation

/-- The structural completion fiber of Definition 18.1. -/
def Comp (P : Presentation F) : Set (World F) :=
  {w | w ∈ P.background ∧ ∀ e ∈ P.records, Entry.Matches w e}

/-- Check the fixed background once and every specified record against the same world. -/
theorem mem_comp (P : Presentation F) (w) :
    w ∈ P.Comp ↔ w ∈ P.background ∧ ∀ e ∈ P.records, Entry.Matches w e := Iff.rfl

/-- Removing records with fixed background can only enlarge the fiber. -/
theorem comp_anti {B : Set (World F)} {s t : Set (Entry F)} (h : s ⊆ t) :
    (Presentation.mk B t).Comp ⊆ (Presentation.mk B s).Comp :=
  fun _ hw => ⟨hw.1, fun e he => hw.2 e (h he)⟩

end Presentation
end SHIGURE.Observation
