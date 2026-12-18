import Formal.SHIGURE.Part6.PartialPresentations.Independent

/-! # Two-slot examples for the independence hypothesis of Theorem 18.8

## Implementation notes

Two nullary total operations record Boolean outputs via distinct slot names.
Each atom tests an actual operation output in the Part 1 model. Reading
the slot directly would bypass the records in the locality argument.
Both presentations use the same records and formula. Equality of the two
slots is a switchable background condition of Definition 18.1. Identifying
their names instead would also change the read-once test.

The implication from the first atom to the second uses each name once.
Only the assignment (true, false) refutes it, and equality excludes this
assignment while retaining both outcomes for each atom separately.
-/

namespace SHIGURE.Observation.IndependentExamples

/-- Two constants on a common sort for the examples of Theorem 18.8. -/
abbrev sig : Signature.{0} where
  SortType := Unit
  Total := Bool
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity := fun _ => ⟨[], ()⟩
  relInputs := Empty.elim
  partialArity := Empty.elim
  quantityArity := Empty.elim

/-- Definition 18.1 with two names ranging over the fixed output carrier. -/
abbrev frame : Frame sig := ⟨fun _ => Bool, Set.univ, Bool, fun _ => Bool⟩

/-- Record the output of constant `i` using the slot with the same index. -/
def record (i : Bool) : Entry frame := .output (.total i) .empty (.slot i rfl)

/-- The parameter selects whether the background of Definition 18.1 links the names. -/
def presentation (linked : Bool) : Presentation frame where
  background := {w | linked = true → w.slot false = w.slot true}
  records := Set.range record

/-- The fiber of Definition 18.1 tests both graphs against the same assignment. -/
theorem mem_comp_iff (linked : Bool) (w : World frame) :
    w ∈ (presentation linked).Comp ↔
      (linked = true → w.slot false = w.slot true) ∧
      ∀ i : Bool, w.model.total i .empty = w.slot i := by
  rw [Presentation.mem_comp]
  constructor
  · exact fun h => ⟨h.1, fun i =>
      (w.model.graph_total_iff _ _ _).mp (h.2 (record i) ⟨i, rfl⟩)⟩
  · rintro ⟨h, he⟩
    refine ⟨h, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (w.model.graph_total_iff _ _ _).mpr (he i)

/-- Extend an assignment to the two constant tables of Definition 18.1. -/
def candidate (x : Bool → Bool) : World frame where
  total := fun i _ => x i
  relation := fun r => nomatch r
  partialOp := fun p => nomatch p
  quantity := fun q => nomatch q
  slot := x

/-- Only the background can prevent this extension from being a completion. -/
theorem candidate_mem_iff (linked : Bool) (x : Bool → Bool) :
    candidate x ∈ (presentation linked).Comp ↔ (linked = true → x false = x true) :=
  (mem_comp_iff _ _).trans ⟨And.left, fun h => ⟨h, fun _ => rfl⟩⟩

/-- Both diagonal assignments survive either choice of background. -/
theorem diagonal_mem (linked b : Bool) :
    candidate (fun _ => b) ∈ (presentation linked).Comp :=
  (candidate_mem_iff _ _).mpr fun _ => rfl

/-- The nonemptiness premise of Theorem 18.8 follows from the false diagonal. -/
theorem comp_nonempty (linked : Bool) : (presentation linked).Comp.Nonempty :=
  ⟨_, diagonal_mem linked false⟩

/-- Classical atomic reading of the recorded constant at the fixed empty input. -/
def sat (i : Bool) (w : World frame) : Prop := w.model.total i .empty = true

/-- The graph record supplies atomic locality for Theorem 18.8 on both fibers. -/
theorem sat_iff {linked : Bool} {w : World frame} (hw : w ∈ (presentation linked).Comp)
    (i : Bool) : sat i w ↔ w.slot i = true := by
  rw [sat, ((mem_comp_iff _ _).mp hw).2 i]

/-- Both outcomes occur on each fiber, so the unknown reading is exact at every leaf. -/
theorem atom_complete (linked i : Bool) :
    value (presentation linked).Comp (sat i) = some .unknown :=
  (value_unknown (comp_nonempty linked) _).mpr
    ⟨⟨_, diagonal_mem linked true, rfl⟩, ⟨_, diagonal_mem linked false, Bool.false_ne_true⟩⟩

/-- Implication written with the connectives of Theorem 18.8. -/
def implication : QF Bool := .disj (.neg (.atom false)) (.atom true)

/-- Each leaf uses exactly the slot specified by its output record. -/
def use (i : Bool) : List frame.Slot := [i]

/-- The atomic locality premise of Theorem 18.8 holds even on the linked fiber. -/
theorem sat_congr {linked : Bool} (i : Bool) {w z : World frame}
    (hw : w ∈ (presentation linked).Comp) (hz : z ∈ (presentation linked).Comp)
    (he : ∀ j ∈ use i, w.slot j = z.slot j) : sat i w ↔ sat i z := by
  rw [sat_iff hw, sat_iff hz, he i List.mem_cons_self]

/-- Read-once syntax is independent of the choice of background. -/
theorem slots_nodup : (implication.atoms.flatMap use).Nodup := by
  change [false, true].Nodup
  decide

/-- Every product assignment extends when the background is unrestricted. -/
theorem independent : implication.Independent (presentation false) (fun a => {i | i ∈ use a}) := by
  intro x _
  exact ⟨candidate x, (candidate_mem_iff _ _).mpr (fun h => (Bool.false_ne_true h).elim),
    fun _ _ => rfl⟩

/-- The assignment refuting the implication is realizable leaf by leaf only. -/
theorem not_independent : ¬ implication.Independent (presentation true) (fun a => {i | i ∈ use a}) := by
  intro h
  have hleaf : ∀ a ∈ implication.atoms, ∃ w ∈ (presentation true).Comp,
      ∀ i ∈ use a, w.slot i = !i := by
    intro a _
    refine ⟨_, diagonal_mem true (!a), ?_⟩
    intro i hi
    obtain rfl := List.mem_singleton.mp hi
    rfl
  obtain ⟨w, hw, he⟩ := h Bool.not hleaf
  have hf : w.slot false = true := he false (Or.inl List.mem_cons_self)
  have ht : w.slot true = false := he true (Or.inr List.mem_cons_self)
  have hlink := ((mem_comp_iff _ _).mp hw).1 rfl
  rw [hf, ht] at hlink
  exact Bool.false_ne_true hlink.symm

/-- Theorem 18.8 applies to the unrestricted fiber with its two exact unknown readings. -/
theorem complete :
    value (presentation false).Comp (implication.Holds sat) =
      some (implication.eval (fun _ => .unknown)) := by
  exact implication.complete (fun a => {i | i ∈ use a}) sat _ (comp_nonempty false)
    (implication.disjoint_of_nodup use slots_nodup)
    (fun i _ _ hw _ hz => sat_congr i hw hz)
    (fun i _ => atom_complete false i) independent

/-- Without product extension the same read-once formula loses completeness,
although `atom_complete` still applies to both leaves. -/
theorem linked_gap :
    implication.eval (fun _ => .unknown) = .unknown ∧
    value (presentation true).Comp (implication.Holds sat) = some .yes := by
  refine ⟨rfl, (value_yes (comp_nonempty true) _).mpr ?_⟩
  intro w hw
  change ¬ sat false w ∨ sat true w
  rw [sat_iff hw, sat_iff hw, ((mem_comp_iff _ _).mp hw).1 rfl]
  exact (Classical.em _).symm

end SHIGURE.Observation.IndependentExamples
