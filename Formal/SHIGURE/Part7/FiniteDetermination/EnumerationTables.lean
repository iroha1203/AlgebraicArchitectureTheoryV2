import Formal.SHIGURE.Part6.PartialPresentations.FiniteWorld
import Formal.SHIGURE.Part6.PartialPresentations.WorldEquivalence
import Formal.SHIGURE.Part7.LocalReconstruction.NativeReconstruction

/-! # Exhaustive finite search and replayable failures (Theorem 23.2)

## Implementation notes

Chapter 18 already enumerates independent function tables, Boolean predicates,
optional outputs and assignments to named slots. Reuse that traversal on the
specified carriers. Dependent sums and products let later searches retain
their type, interpretation and witness indices. A traversal can be empty
and can repeat values. Thus no carrier is required to have a default element.

For a negative answer each candidate is identified by its position in the
input traversal. The log lists the checks that failed there. Replay compares
the entire recomputed list in order and requires a failure at every position.
No equality on semantic models or on whole candidate records is needed.
Use Boolean list equality so that comparing long matching prefixes in the
interpreter does not build a recursive chain of equality decisions.
-/

universe u v w

namespace SHIGURE.FiniteDetermination.Search

open Observation

variable {A : Type u} {B : Type v} {C : Type w}

/-- Traverse a dependent sum in type order, retaining the tag of every candidate. -/
def sigma {Y : A → Type v} (e : Enumeration A) (d : ∀ a, Enumeration (Y a)) :
    Enumeration (Σ a, Y a) where
  values := e.values.flatMap fun a => (d a).values.map (Sigma.mk a)
  complete a := List.mem_flatMap.mpr ⟨a.1, e.complete a.1, List.mem_map_of_mem ((d a.1).complete a.2)⟩

/-- Keep both components of a finite product, including all repeated entries. -/
def product (e : Enumeration A) (d : Enumeration B) : Enumeration (A × B) where
  values := e.values.product d.values
  complete _ := List.mem_product.mpr ⟨e.complete _, d.complete _⟩

/-- Enumerate an equivalent coding by applying a specified forward map. -/
def recode (e : Enumeration A) (f : A ≃ B) : Enumeration B :=
  ⟨e.values.map f, fun b => List.mem_map.mpr ⟨f.symm b, e.complete _, f.apply_symm_apply b⟩⟩

/-- Filter on a terminating Boolean test and keep the corresponding semantic proof. -/
def select (e : Enumeration A) {P : A → Prop} (test : A → Bool)
    (ok : ∀ a, test a = true ↔ P a) : Enumeration {a // P a} :=
  let rows := e.values.filter test
  have valid : ∀ a ∈ rows, P a := fun a h => (ok a).mp (List.mem_filter.mp h).2
  ⟨rows.attachWith P valid, fun a => (List.mem_attachWith valid a).mpr
    (List.mem_filter.mpr ⟨e.complete a.val, (ok a.val).mpr a.property⟩)⟩

/-- Exhausting a list with a universal test has exactly the unbounded meaning. -/
theorem all_iff (e : Enumeration A) (test : A → Bool) :
    e.values.all test = true ↔ ∀ a, test a = true := by
  rw [List.all_eq_true]
  exact ⟨fun h a => h a (e.complete a), fun h a _ => h a⟩

/-- Exhausting a list with an existential test introduces no chosen witness. -/
theorem any_iff (e : Enumeration A) (test : A → Bool) :
    e.values.any test = true ↔ ∃ a, test a = true := by
  rw [List.any_eq_true]
  exact ⟨fun ⟨a, _, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨a, e.complete a, h⟩⟩

/-- Universal search over a dependent test. -/
def forallDec (e : Enumeration A) {P : A → Prop} (test : DecidablePred P) :
    Decidable (∀ a, P a) :=
  decidable_of_iff (e.values.all (fun a => @decide (P a) (test a)) = true)
    ((all_iff e _).trans (forall_congr' fun _ => decide_eq_true_iff))

/-- Exhaust all functions and candidate inverses, retaining both inverse laws. -/
def bijections (e : Enumeration A) (d : Enumeration B) [DecidableEq A] [DecidableEq B] :
    Enumeration (A ≃ B) :=
  letI := e.fintype
  letI := d.fintype
  let pairs := product (e.pi fun _ => d) (d.pi fun _ => e)
  let inverse := fun p : (A → B) × (B → A) =>
    (∀ x, p.2 (p.1 x) = x) ∧ (∀ y, p.1 (p.2 y) = y)
  let keep := select pairs (P := inverse)
    (fun p => decide ((∀ x, p.2 (p.1 x) = x) ∧ (∀ y, p.1 (p.2 y) = y)))
    (fun _ => decide_eq_true_iff)
  recode keep
    { toFun := fun p => ⟨p.val.1, p.val.2, p.property.1, p.property.2⟩
      invFun := fun f => ⟨(f, f.symm), f.symm_apply_apply, f.apply_symm_apply⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The kinds of tests in the finite-carrier algorithm, kept separate in the log. -/
inductive Check
  | law | sourceLaw | targetLaw | operation | relation | domain
  | inverse | theory | state | path | naturality | fixedTheory | fixedState
  | parameter | witness | admissible | evaluation | comparison
  deriving DecidableEq

/-- Independently specified semantic condition with a list of failed tests.
Only the list is run during enumeration. -/
structure Scan (P : A → Prop) where
  /-- Rerunning this procedure recomputes every violated check for a given candidate. -/
  failures : A → List Check
  /-- Acceptance and semantic validity agree in both directions. -/
  correct : ∀ a, failures a = [] ↔ P a

namespace Scan

variable {P Q : A → Prop}

/-- A single labeled test. -/
def test (tag : Check) (b : A → Bool) (ok : ∀ a, b a = true ↔ P a) : Scan P where
  failures a := if b a then [] else [tag]
  correct a := by rw [← ok a]; cases b a <;> simp

/-- Record every failure of two independent procedures. -/
def both (s : Scan P) (t : Scan Q) : Scan (fun a => P a ∧ Q a) where
  failures a := s.failures a ++ t.failures a
  correct a := by simp only [List.append_eq_nil_iff, s.correct, t.correct]

/-- Pull the tests back to the relevant component of the larger candidate. -/
def onInput (s : Scan P) (f : B → A) : Scan (fun b => P (f b)) :=
  ⟨fun b => s.failures (f b), fun _ => s.correct _⟩

/-- Keep the actual algorithm when replacing the conclusion by an equivalent specification. -/
def iff (s : Scan P) (h : ∀ a, P a ↔ Q a) : Scan Q :=
  ⟨s.failures, fun a => (s.correct a).trans (h a)⟩

/-- A concrete check of the selected witness in a two-state record. -/
def chosen (b : Bool) : Scan (fun a => a = b) :=
  test .witness (fun a => decide (a = b)) (fun _ => decide_eq_true_iff)

/-- Identity preserves a chosen zero. -/
theorem chosen_zero : (chosen false).failures false = [] := rfl

/-- The same state identity cannot identify distinct selected witnesses. -/
theorem chosen_mismatch : (chosen true).failures false = [.witness] := rfl

variable (s : Scan P) (e : Enumeration A)

/-- Produce all the accepted candidates as a traversable finite list. -/
def solutions : Enumeration {a // P a} :=
  select e (fun a => decide (s.failures a = [])) fun a =>
    decide_eq_true_iff.trans (s.correct a)

/-- The exact input tables paired with the checks failed at each one. -/
def report : List (A × List Check) := e.values.map fun a => (a, s.failures a)

/-- Every candidate occurs with exactly its own failed checks. -/
theorem mem_report (a : A) (c : List Check) : (a, c) ∈ s.report e ↔ s.failures a = c := by
  constructor
  · intro h
    obtain ⟨_, _, eq⟩ := List.mem_map.mp h
    cases eq
    rfl
  · rintro rfl
    exact List.mem_map_of_mem (f := fun a => (a, s.failures a)) (e.complete a)

/-- The serialized certificate lists failures by input position. The original
traversal supplies the candidate codes at all those positions. -/
def log : List (List Check) := e.values.map s.failures

/-- Re-evaluate all tests and compare the log, retaining no unchecked success claims. -/
def replay (rows : List (List Check)) : Bool :=
  (rows == s.log e) && rows.all (fun row => !row.isEmpty)

/-- Even if the log has been supplied externally, successful replay proves nonexistence. -/
theorem replay_iff (rows : List (List Check)) :
    s.replay e rows = true ↔ rows = s.log e ∧ ¬ ∃ a, P a := by
  rw [replay, Bool.and_eq_true, beq_iff_eq]
  refine and_congr_right fun h => ?_
  rw [h, log, List.all_map, all_iff, not_exists]
  simp only [Function.comp_apply, Bool.not_eq_true', ← Bool.not_eq_true, List.isEmpty_iff, s.correct]

/-- A failed exhaustive search has a certificate whose entries can all be recomputed. -/
theorem replay_log : s.replay e (s.log e) = true ↔ ¬ ∃ a, P a :=
  (s.replay_iff e _).trans (and_iff_right rfl)

/-- The ordered list contains a failure at each position precisely when
the range of the search contains no acceptable candidate. -/
theorem rejects_iff :
    (s.log e).all (fun row => !row.isEmpty) = true ↔ ¬ ∃ a, P a := by
  have h := s.replay_log e
  rw [replay, Bool.and_eq_true, beq_iff_eq, and_iff_right rfl] at h
  exact h

/-- A search either returns all records and a first one, or returns a complete rejection log. -/
inductive Answer (d : Scan P) (candidates : Enumeration A)
  | found (first : {a // P a}) (all : Enumeration {a // P a})
  | absent (rows : List (List Check)) (verified : d.replay candidates rows = true)

/-- Run the complete computation. The branching is on the computed list of survivors. -/
def run : Answer s e :=
  let keep := s.solutions e
  if h : keep.values.isEmpty = true then
    .absent (s.log e) ((s.replay_log e).mpr (by
      rintro ⟨a, ha⟩
      have hm := keep.complete ⟨a, ha⟩
      rw [List.isEmpty_iff.mp h] at hm
      contradiction))
  else .found (keep.values.head (mt List.isEmpty_iff.mpr h)) keep

end Scan

/-- Finite input for a single native theory. The frame specifies carriers and
the ranges of all freely chosen names and parameters. It contains no structures. -/
structure Inventory (T : Theory.{u}) where
  /-- The ranges that are shared by candidates of this type. -/
  frame : Frame T.signature
  /-- Enumerations of the symbols, carriers and slot entries with their lookup tests. -/
  data : frame.FiniteData
  /-- Actual finite sort names. -/
  sorts : Enumeration T.signature.SortType
  /-- Equality for indexing families of state maps and for reindexing. -/
  sortEq : DecidableEq T.signature.SortType
  /-- Every required Law, including all its quantified variables. -/
  laws : Enumeration T.LawName

namespace Inventory

variable {T : Theory.{u}} (d : Inventory T)

/-- Before Law checking, enumerate the primitive tables and all slot assignments. -/
def candidates : Enumeration (World d.frame) := d.data.worlds

/-- Semantic exhaustiveness on the specified carriers with the specified slot values.
Classical encoding of an arbitrary mathematical relation occurs only in this proof. -/
theorem exhaustive (A : Structure T.signature) (h : A.carrier = d.frame.carrier)
    (z : ∀ i, d.frame.Value i) :
    ∃ w ∈ d.candidates.values, w.model = A ∧ w.slot = z :=
  ⟨World.ofModel A h z, d.candidates.complete _, World.model_ofModel _ _ _,
    World.slot_ofModel _ _ _⟩

/-- The raw function, relation, partial and quantity tables already pass all
of the graph conditions of Construction 22.1. -/
theorem graph_conditions (w : World d.frame) :
    Reconstruction.Primitive.Valid (Reconstruction.Primitive.read w.model) :=
  Reconstruction.Primitive.valid_read w.model

/-- Reconstruction from those graph slots is literally the original primitive structure. -/
theorem assemble (w : World d.frame) :
    Reconstruction.Primitive.assemble (Reconstruction.Primitive.read w.model)
      (d.graph_conditions w) = w.model :=
  Reconstruction.Primitive.assemble_read _

end Inventory

end SHIGURE.FiniteDetermination.Search
