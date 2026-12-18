import Formal.SHIGURE.Part6.ObservationRevision.Revision

/-! # Typed common items and source families (Definition 19.8)

## Implementation notes

The item identifies the input or membership question independently of
the prescribed answer. Each source supplies a list of local names and
typed answers, with an explicit map to common items. Different names
may identify the same item. Even within one source, the same name may
occur with several answers. Finite procedures take a complete enumeration
of the source indices. The union laws hold for arbitrary index sets.
-/

namespace SHIGURE.Observation

universe u v w
variable {σ : Signature.{u}} {F : Frame σ} {ι : Type v}

/-- A common primitive item before any value is assigned. -/
inductive Item (F : Frame σ)
  | output (e : Operation σ) (x : Assignment F.carrier e.arity.inputs)
  | relation (r : σ.Rel) (x : Assignment F.carrier (σ.relInputs r))
  | domain (p : σ.Partial) (x : Assignment F.carrier (σ.partialArity p).inputs)
  | graph (e : Operation σ) (x : Assignment F.carrier e.arity.inputs)
      (y : F.carrier e.arity.output)

/-- The sort of answers, including membership bits. -/
def Item.Answer : Item F → Type u
  | .output e _ => F.carrier e.arity.output
  | _ => ULift.{u} Bool

/-- Resolve a local observation to a record of Definition 18.1. -/
def Item.record : (i : Item F) → Source F i.Answer → Entry F
  | .output e x, a => .output e x a
  | .relation r x, a => .relation r x a
  | .domain p x, a => .domain p x a
  | .graph e x y, a => .graph e x y a

/-- Every record of Chapter 18 can be contributed by a source. -/
theorem Item.represents (e : Entry F) : ∃ i : Item F, ∃ a, i.record a = e := by
  cases e with
  | output e x a => exact ⟨.output e x, a, rfl⟩
  | relation r x a => exact ⟨.relation r x, a, rfl⟩
  | domain p x a => exact ⟨.domain p x, a, rfl⟩
  | graph e x y a => exact ⟨.graph e x y, a, rfl⟩

/-- Source-local identifiers and their explicit common interpretation. -/
structure Sources (F : Frame σ) (ι : Type v) where
  /-- The same structural conditions for every selection. -/
  background : Set (World F)
  /-- Each source may use its own naming system. -/
  Name : ι → Type w
  /-- Source names may coincide after mapping to common items. -/
  identify : ∀ i, Name i → Item F
  /-- Every listed answer, with its common type. -/
  records : ∀ i, List ((a : Name i) × Source F (identify i a).Answer)

namespace Sources
variable (D : Sources F ι)

/-- Resolve one list, retaining all occurrences. -/
def entries (i : ι) : List (Entry F) :=
  (D.records i).map fun p => (D.identify i p.1).record p.2

/-- Union for J, without priorities between source indices. -/
def join (J : Set ι) : Presentation F :=
  ⟨D.background, {e | ∃ i ∈ J, e ∈ D.entries i}⟩

/-- The individual presentation of a source. -/
def single (i : ι) : Presentation F := D.join {i}

/-- Every selected record must hold in the very same completion. -/
theorem mem_join (J : Set ι) (x : World F) :
    x ∈ (D.join J).Comp ↔
      x ∈ D.background ∧ ∀ i ∈ J, ∀ e ∈ D.entries i, Entry.Matches x e := by
  rw [Presentation.mem_comp]
  refine ⟨fun h => ⟨h.1, fun i hi e he => h.2 e ⟨i, hi, he⟩⟩, ?_⟩
  rintro ⟨hb, h⟩
  refine ⟨hb, ?_⟩
  rintro e ⟨i, hi, he⟩
  exact h i hi e he

/-- Individual presentations are finite lists with the fixed background. -/
theorem mem_single (i : ι) (x : World F) :
    x ∈ (D.single i).Comp ↔ x ∈ D.background ∧ ∀ e ∈ D.entries i, Entry.Matches x e := by
  simp [single, mem_join]

/-- Overlapping and contradictory prescriptions are retained monotonically. -/
theorem adds {J K : Set ι} (h : J ⊆ K) : (D.join J).Adds (D.join K) := by
  refine ⟨?_, Set.Subset.rfl⟩
  rintro e ⟨i, hi, he⟩
  exact ⟨i, h hi, he⟩

end Sources
end SHIGURE.Observation
