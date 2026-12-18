import Formal.SHIGURE.Part6.PartialPresentations.PresentationCompletion

/-! # Shared outputs and explicit absence in Definition 18.1

## Implementation notes

Two nullary symbols have the same output sort and distinct graphs. This
isolates the effect of a shared name from uniqueness within a single graph.
The total output, the partial table and the slot vary independently in the
candidate worlds. All three presentations retain the same total record
and vary only the information given about the partial operation.
-/

namespace SHIGURE.Observation.PartialExamples

/-- A total and a partial constant on one sort for the §18.1 examples. -/
abbrev sig : Signature.{0} where
  SortType := Unit
  Total := Unit
  Rel := Empty
  Partial := Unit
  Quantity := Empty
  totalArity := fun _ => ⟨[], ()⟩
  relInputs := Empty.elim
  partialArity := fun _ => ⟨[], ()⟩
  quantityArity := Empty.elim

/-- Both graphs take values in the same fixed two-element carrier as the slot. -/
abbrev frame : Frame sig := ⟨fun _ => Bool, Set.univ, Unit, fun _ => Bool⟩

/-- A candidate from §18.1 with total value `t`, partial table `p` and assignment `z`. -/
def candidate (t : Bool) (p : Option Bool) (z : Bool) : World frame where
  total := fun _ _ => t
  relation := fun r => nomatch r
  partialOp := fun _ _ => p
  quantity := fun q => nomatch q
  slot := fun _ => z

/-- The first occurrence of the slot specifies the total output. -/
def totalEntry : Entry frame := .output (.total ()) .empty (.slot () rfl)

/-- The second occurrence specifies the partial output at its sole input. -/
def partialEntry : Entry frame := .output (.partialOp ()) .empty (.slot () rfl)

/-- An explicit negative domain bit in the sense of Definition 18.1. -/
def absentEntry : Entry frame := .domain () .empty (.known ⟨false⟩)

/-- The two occurrences of the slot belong to distinct records. -/
theorem entries_ne : totalEntry ≠ partialEntry := by
  intro h
  cases h

/-- The total record reads the slot in the candidate under consideration. -/
theorem matches_total_iff (w : World frame) :
    Entry.Matches w totalEntry ↔ w.model.total () .empty = w.slot () :=
  w.model.graph_total_iff _ _ _

/-- The output slot alone forces domain membership and fixes the value there. -/
theorem matches_partial_iff (w : World frame) :
    Entry.Matches w partialEntry ↔ ∃ h : Assignment.empty ∈ w.model.partialDomain (),
      w.model.partialValue () ⟨.empty, h⟩ = w.slot () :=
  Entry.output_partial_iff w () .empty (.slot () rfl)

/-- The negative record tests actual domain membership in the Part 1 structure. -/
theorem matches_absent_iff (w : World frame) :
    Entry.Matches w absentEntry ↔ Assignment.empty ∉ w.model.partialDomain () := by
  change (Assignment.empty ∈ w.model.partialDomain () ↔ false = true) ↔ _
  simp

/-- Both outputs are observed through the same name in Definition 18.1. -/
def shared : Presentation frame := ⟨Set.univ, {totalEntry, partialEntry}⟩

/-- The partial operation has no record in this presentation. -/
def unrecorded : Presentation frame := ⟨Set.univ, {totalEntry}⟩

/-- The partial operation is explicitly undefined at its sole input. -/
def absent : Presentation frame := ⟨Set.univ, {totalEntry, absentEntry}⟩

/-- The two record tests characterize the shared completion fiber. -/
theorem mem_shared_iff (w : World frame) :
    w ∈ shared.Comp ↔ Entry.Matches w totalEntry ∧ Entry.Matches w partialEntry := by
  rw [Presentation.mem_comp]
  simp [shared]

/-- Sharing forces the partial operation to be defined with the total output. -/
theorem defined_eq_of_mem_shared {w : World frame} (hw : w ∈ shared.Comp) :
    ∃ h : Assignment.empty ∈ w.model.partialDomain (),
      w.model.partialValue () ⟨.empty, h⟩ = w.model.total () .empty := by
  obtain ⟨ht, hp⟩ := (mem_shared_iff w).mp hw
  obtain ⟨h, he⟩ := (matches_partial_iff w).mp hp
  exact ⟨h, he.trans ((matches_total_iff w).mp ht).symm⟩

/-- Each Boolean value can realize both occurrences of the name. -/
theorem equal_outputs_mem_shared (b : Bool) : candidate b (some b) b ∈ shared.Comp :=
  (mem_shared_iff _).mpr ⟨(matches_total_iff _).mpr rfl,
    (matches_partial_iff _).mpr ⟨rfl, rfl⟩⟩

/-- Each output can match separately, but no slot assignment fits both. -/
theorem different_outputs :
    Entry.Matches (candidate false (some true) false) totalEntry ∧
    Entry.Matches (candidate false (some true) true) partialEntry ∧
    ∀ z, candidate false (some true) z ∉ shared.Comp := by
  refine ⟨(matches_total_iff _).mpr rfl, (matches_partial_iff _).mpr ⟨rfl, rfl⟩,
    fun z hw => ?_⟩
  obtain ⟨_, he⟩ := defined_eq_of_mem_shared hw
  exact Bool.false_ne_true he.symm

/-- With no partial record, only the total record restricts the completion. -/
theorem mem_unrecorded_iff (w : World frame) :
    w ∈ unrecorded.Comp ↔ w.model.total () .empty = w.slot () := by
  rw [Presentation.mem_comp, ← matches_total_iff]
  simp [unrecorded]

/-- The two completions agree on all recorded data and disagree on definedness. -/
theorem unrecorded_allows_both :
    (candidate false (some true) false ∈ unrecorded.Comp ∧
      Assignment.empty ∈ (candidate false (some true) false).model.partialDomain ()) ∧
    (candidate false none false ∈ unrecorded.Comp ∧
      Assignment.empty ∉ (candidate false none false).model.partialDomain ()) :=
  ⟨⟨(mem_unrecorded_iff _).mpr rfl, rfl⟩,
    ⟨(mem_unrecorded_iff _).mpr rfl, Bool.false_ne_true⟩⟩

/-- The explicit record cuts out exactly the undefined completions. -/
theorem mem_absent_iff (w : World frame) :
    w ∈ absent.Comp ↔ w ∈ unrecorded.Comp ∧ Assignment.empty ∉ w.model.partialDomain () := by
  rw [Presentation.mem_comp, mem_unrecorded_iff, ← matches_total_iff, ← matches_absent_iff]
  simp [absent]

/-- In Definition 18.1 every graph pair is absent when the domain bit is false. -/
theorem no_graph_of_mem_absent {w : World frame} (hw : w ∈ absent.Comp) :
    ∀ y, ¬ w.model.Graph (.partialOp ()) .empty y :=
  (w.undefined_iff () .empty).mp ((mem_absent_iff w).mp hw).2

/-- Explicit absence retains just the undefined example, which fails the output record. -/
theorem absent_examples :
    candidate false (some true) false ∉ absent.Comp ∧
    candidate false none false ∈ absent.Comp ∧
    candidate false none false ∉ shared.Comp := by
  obtain ⟨⟨_, hd⟩, hu⟩ := unrecorded_allows_both
  refine ⟨fun h => ((mem_absent_iff _).mp h).2 hd, (mem_absent_iff _).mpr hu, fun h => ?_⟩
  exact hu.2 (defined_eq_of_mem_shared h).choose

end SHIGURE.Observation.PartialExamples
