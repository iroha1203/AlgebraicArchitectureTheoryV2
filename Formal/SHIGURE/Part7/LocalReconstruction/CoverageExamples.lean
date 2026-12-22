import Formal.SHIGURE.Part7.LocalReconstruction.CoverageEntries
import Formal.SHIGURE.Part7.LocalReconstruction.LocalObjects

/-! # A shared item and a separate Law check in Proposition 19.14

Two Chapter 19 sources use a fixed truth bit and a typed reference for
the same nullary relation. A common assignment gives a full, compatible
report and a genuine structural completion. An inconsistent assignment
still covers every item. The independent Law can reject the completion.

## Implementation notes

A single nullary relation isolates disagreement on an overlap in Proposition 19.14. If
the sources had disjoint items, the alternative slot assignments could never conflict.
The impossible sequent checks that structural completion and satisfaction of Laws are
independent.
-/

namespace SHIGURE.Reconstruction.Coverage.Example

open Observation

/-- The nullary predicate supplies a single membership item and no operation entries. -/
abbrev signature : Signature.{0} where
  SortType := Unit
  Total := Empty
  Rel := Unit
  Partial := Empty
  Quantity := Empty
  totalArity := Empty.elim
  relInputs _ := []
  partialArity := Empty.elim
  quantityArity := Empty.elim

/-- Use a two-element carrier and a slot with exactly the type of a truth answer. -/
abbrev frame : Frame signature := ⟨fun _ => Bool, Set.univ, Unit, fun _ => ULift Bool⟩

/-- The fixed and named responses refer to the same item. -/
def key : Item frame := .relation () .empty

/-- Emptiness of the other symbol types rules out every additional item. -/
theorem only (k : Item frame) : k = key := by
  cases k with
  | output o _ | graph o _ _ => cases o <;> contradiction
  | domain p _ => exact Empty.elim p
  | relation r x =>
    cases r
    rw [Assignment.eq_empty x]
    rfl

/-- One source specifies truth directly and the other reads the shared name. -/
def response : Bool → Source frame key.Answer
  | false => .known ⟨true⟩
  | true => .slot () rfl

/-- The Chapter 19 family has two single-entry sources on the same background. -/
def sources : Sources frame Bool where
  background := Set.univ
  Name _ := Unit
  identify _ _ := key
  records i := [⟨(),response i⟩]

/-- Only the assignment to the shared truth slot varies between the two trials. -/
def names (b : Bool) : Names frame := fun _ => ⟨b⟩

/-- The reported answer is exactly the value resolved by this assignment. -/
theorem reported (b i : Bool) (x : key.Answer) :
    reports sources.single (names b) i key x ↔ resolve (names b) (response i) = x := by
  have e : (sources.single i).records = {key.record (response i)} := by
    ext r
    change (∃ j ∈ ({i} : Set Bool), r ∈ [key.record (response j)]) ↔ _
    simp
  unfold reports
  rw [e]
  simp [key, Item.record]

/-- Both slot choices cover every item. -/
theorem covers (b : Bool) (k : Item frame) :
    ∃ x, Seen (reports sources.single (names b)) k x := by
  rw [only k]
  exact ⟨_,false,(reported b false _).mpr rfl⟩

/-- The true assignment gives a consistent covering family. -/
theorem consistent : Cover (reports sources.single (names true)) := by
  refine ⟨fun k _ => covers true k,?_⟩
  intro i j k
  rw [only k]
  intro x y
  rw [reported,reported]
  intro hx hy
  exact hx.symm.trans ((by cases i <;> cases j <;> rfl :
    resolve (names true) (response i) = resolve (names true) (response j)).trans hy)

/-- The same full coverage with contradictory answers cannot be glued. -/
theorem conflicting : ¬ Agree (reports sources.single (names false)) := by
  intro h
  have eq := h false true key _ _ ((reported false false _).mpr rfl) ((reported false true _).mpr rfl)
  exact Bool.false_ne_true (congrArg ULift.down eq).symm

/-- A single common world for the two sources. -/
def point : World frame where
  total t := Empty.elim t
  relation _ _ := true
  partialOp p := Empty.elim p
  quantity q := Empty.elim q
  slot := names true

/-- The world with a true nullary relation realizes the entire family. -/
theorem completion : point ∈ (sources.join Set.univ).Comp := by
  rw [Sources.mem_join]
  refine ⟨trivial,?_⟩
  intro i _ r hr
  change r ∈ [key.record (response i)] at hr
  obtain rfl := List.mem_singleton.mp hr
  cases i <;> exact Iff.rfl

/-- A separately tested sequent can fail in this nonempty completion fiber. -/
def impossible : Law signature := ⟨[], .truth, .falsehood⟩

/-- The independent sequent can fail even when every entry has a common completion. -/
theorem no_law : point ∈ (sources.join Set.univ).Comp ∧ ¬ impossible.Holds point.model := by
  refine ⟨completion,?_⟩
  rw [Law.holds_iff]
  exact fun h => h .empty trivial

end SHIGURE.Reconstruction.Coverage.Example
