import Formal.SHIGURE.Part6.ObservationRevision.Sources
import Formal.SHIGURE.Part7.LocalReconstruction.FiniteTables

/-! # Gluing partial presentations on a fixed carrier (Proposition 19.14)

Resolve names in all presentations by the same typed assignment. A report
is a relation, so distinct occurrences of an item need not be consistent.
Completeness includes coverage and equality on overlaps. The output of a
partial operation is required only at an input marked as defined, as in
Definition 18.1. Absence of its domain bit is different from a false bit.

## Implementation notes

A source in Proposition 19.14 can report two answers at one item. Representing each
report by a partial function would enforce consistency before the overlap test. The
separate requirement predicate also permits an undefined partial operation to have no
reported output.
-/

noncomputable section

universe u v w t

namespace SHIGURE.Reconstruction.Coverage

open Observation

variable {K : Type u} {V : K → Type v} {I : Type w}

/-- Partial reports with possibly different domains, repetitions and overlaps. -/
abbrev Reports (I : Type w) (V : K → Type v) := I → (k : K) → V k → Prop

/-- Membership in the union of the reports. -/
def Seen (D : Reports I V) (k : K) (x : V k) : Prop := ∃ i, D i k x

/-- Both intra-report functionality and agreement between different reports. -/
def Agree (D : Reports I V) : Prop :=
  ∀ i j k x y, D i k x → D j k y → x = y

/-- Test coverage only at those items that can carry a value. -/
structure Complete (D : Reports I V) (required : K → Prop) : Prop where
  covered : ∀ k, required k → ∃ x, Seen D k x
  agree : Agree D

/-- Ordinary coverage of a dependent family, for example the graph of a map. -/
abbrev Cover (D : Reports I V) := Complete D (fun _ => True)

variable {D : Reports I V} {required : K → Prop}

/-- Agreement on all pairs of sources is precisely uniqueness of each observed value in the
union. -/
theorem agree_iff :
    Agree D ↔ ∀ k x y, Seen D k x → Seen D k y → x = y := by
  refine ⟨?_,fun h i j k x y hx hy => h k x y ⟨i,hx⟩ ⟨j,hy⟩⟩
  rintro h k x y ⟨i,hx⟩ ⟨j,hy⟩
  exact h i j k x y hx hy

namespace Complete

variable (h : Complete D required)

/-- Select an actual answer from a reporting presentation. -/
def answer (k : K) (hk : required k) : V k := Classical.choose (h.covered k hk)

/-- The selected answer at a required item is supplied by a genuine source. -/
theorem reported (k : K) (hk : required k) : Seen D k (h.answer k hk) :=
  Classical.choose_spec (h.covered k hk)

/-- No source priority or choice of identifier affects the answer. -/
theorem seen_iff (k : K) (hk : required k) (x : V k) :
    Seen D k x ↔ h.answer k hk = x :=
  ⟨(agree_iff.mp h.agree k _ x (h.reported k hk)),fun e => e ▸ h.reported k hk⟩

/-- Agreement makes the selected answer equal to any specified contribution. -/
theorem in_report (i : I) (k : K) (hk : required k) (x : V k) (p : D i k x) :
    h.answer k hk = x :=
  (h.seen_iff k hk x).mp ⟨i,p⟩

end Complete

namespace Cover

variable (h : Cover D)

/-- The restrictions to finite sets, with no cardinality assumption on
the index, the answer types, or the collection of sources. -/
def tables : Tables V := Tables.read (fun k => h.answer k trivial)

/-- On each finite support a table entry occurs exactly when it is observed.
The support witness `hk` types this occurrence of `Tables.entry`. Reading a complete
family ignores the choice of membership proof since its entries are restrictions of
one common value. -/
theorem entry_iff (s : Finset K) (k : K) (hk : k ∈ s) (x : V k) :
    h.tables.entry s k hk = x ↔ Seen D k x :=
  (h.seen_iff k trivial x).symm

/-- The primitive table is characterized by its agreement with every report. -/
theorem unique (a : Tables V) : a = h.tables ↔ ∀ i k x, D i k x → a.value k = x := by
  refine ⟨fun e i k x p => e ▸ h.in_report i k trivial x p,fun e => ?_⟩
  apply Tables.ext
  intro k
  obtain ⟨i,hi⟩ := h.reported k trivial
  exact e i k _ hi

/-- Full reports can be decomposed into partial presentations. -/
def singletons (f : ∀ k, V k) : Reports K V := fun i k x => i = k ∧ f k = x

/-- One source per entry covers the full dependent family without conflicts. -/
theorem singleton_cover (f : ∀ k, V k) : Cover (singletons f) :=
  ⟨fun k _ => ⟨f k,k,rfl,rfl⟩,fun _ _ _ _ _ p q => p.2.symm.trans q.2⟩

/-- Joining the singleton observations recovers every entry of the input table. -/
theorem singleton_tables (a : Tables V) : (singleton_cover a.value).tables = a :=
  ((singleton_cover a.value).unique a).mpr (fun _ _ _ h => h.2) |>.symm

end Cover

variable {σ : Signature.{u}} {F : Frame σ}

/-- One assignment for all occurrences, even across different sources. -/
abbrev Names (F : Frame σ) := (ξ : F.Slot) → F.Value ξ

/-- Resolve a typed slot without assuming a structure or a completion. -/
def resolve (z : Names F) {α : Type u} : Source F α → α
  | .known x => x
  | .slot ξ h => cast h (z ξ)

/-- Resolving a source with the world's assignment agrees with the Chapter 18 reading. -/
theorem resolve_slot (a : World F) {α : Type u} (x : Source F α) :
    resolve a.slot x = x.read a := by
  cases x <;> rfl

/-- The partial answers attached to the original Chapter 18 entries. -/
def reports (P : I → Observation.Presentation F) (z : Names F) :
    Reports I (Item.Answer (F := F)) :=
  fun i k x => ∃ a, k.record a ∈ (P i).records ∧ resolve z a = x

/-- The union keeps every background constraint and every original record. -/
def union (P : I → Observation.Presentation F) : Observation.Presentation F where
  background := {a | ∀ i, a ∈ (P i).background}
  records := {r | ∃ i, r ∈ (P i).records}

/-- A common completion of the source family is exactly a completion of its union. -/
theorem mem_union (P : I → Observation.Presentation F) (a : World F) :
    a ∈ (union P).Comp ↔ ∀ i, a ∈ (P i).Comp := by
  refine ⟨fun h i => ⟨h.1 i,fun r hr => h.2 r ⟨i,hr⟩⟩,fun h => ⟨fun i => (h i).1,?_⟩⟩
  rintro r ⟨i,hr⟩
  exact (h i).2 r hr

/-- For a Chapter 19 selection retain the common background even for
an empty family of sources. -/
theorem mem_sources (D : Sources F I) (J : Set I) (a : World F) :
    a ∈ (D.join J).Comp ↔ a ∈ D.background ∧
      a ∈ (union (fun i : J => D.single i.val)).Comp := by
  rw [D.mem_join,mem_union]
  exact ⟨fun h => ⟨h.1,fun i => (D.mem_single i.val a).mpr ⟨h.1,h.2 i.val i.property⟩⟩,
    fun h => ⟨h.1,fun i hi => ((D.mem_single i a).mp (h.2 ⟨i,hi⟩)).2⟩⟩

/-- Exactly the output values outside a partial domain are exempt. The
domain item and every graph item are always required. -/
def Required (E : Reports I (Item.Answer (F := F))) : Item F → Prop
  | .output (.partialOp p) x => Seen E (.domain p x) ⟨true⟩
  | _ => True

/-- Complete and mutually compatible Chapter 18 presentations. -/
abbrev Full (E : Reports I (Item.Answer (F := F))) := Complete E (Required E)

/-- Literal coverage at every item is a special case of Definition 18.1 coverage. -/
theorem full_of_cover {E : Reports I (Item.Answer (F := F))} (h : Cover E) : Full E :=
  ⟨fun i _ => h.covered i trivial,h.agree⟩

end SHIGURE.Reconstruction.Coverage
