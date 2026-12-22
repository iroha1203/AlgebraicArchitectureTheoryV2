import Formal.SHIGURE.Part6.PartialPresentations.PartialExamples
import Formal.SHIGURE.Part7.LocalReconstruction.CoverageAssignments
import Formal.SHIGURE.Part7.LocalReconstruction.CoverageCanonical
import Formal.SHIGURE.Part7.LocalReconstruction.CoverageExamples
import Formal.SHIGURE.Part7.LocalReconstruction.CoverageInfinite

/-! # Independent tests of a joined observation (§19.6)

Use the two-point frame of §18.1. Both candidate worlds have the same total
constant. Removing the partial constant changes exactly which output must be
reported. A third row changes the total constant and fails realization.

## Implementation notes

The singleton sources of Proposition 19.14 provide negative membership bits and
genuine omissions on the same frame. A presentation with only total operations would
miss the conditional coverage requirement for partial outputs.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Coverage.RecordExamples

open Observation PartialExamples Canonical

/-- In the first §18.1 world the two observed constants agree. -/
def present := candidate false (some false) false
/-- In the second world the partial operation has empty domain. -/
def missing := candidate false none false

/-- A contradictory slot assignment destroys agreement even with full coverage. -/
theorem coverage_test :
    Full (reports Example.sources.single (Example.names true)) ∧
      ¬ Full (reports Example.sources.single (Example.names false)) :=
  ⟨full_of_cover Example.consistent, fun h => Example.conflicting h.agree⟩

/-- The graph, including its negative bit at the other value. -/
theorem graph_test :
    Graph (answers present) (.total ()) .empty false ∧
      ¬ Graph (answers present) (.total ()) .empty true := by
  rw [← (realizes present).graph (full present), ← (realizes present).graph (full present),
    present.model.graph_total_iff, present.model.graph_total_iff]
  exact ⟨rfl, Bool.false_ne_true⟩

/-- The output item is redundant precisely because the joined graph is complete. -/
theorem output_test :
    Seen (answers present) (.output (.total ()) .empty) false ∧
      ¬ Seen (answers present) (.output (.total ()) .empty) true := by
  rw [(full present).output_iff (structural present), (full present).output_iff (structural present)]
  exact graph_test

/-- The additional coverage obligation tracks the independent domain bit. -/
theorem domain_test :
    Assignment.empty ∈ Domain (answers present) () ∧
      Assignment.empty ∉ Domain (answers missing) () := by
  rw [← (realizes present).domain (full present), ← (realizes missing).domain (full missing)]
  exact ⟨rfl, Bool.false_ne_true⟩

/-- The joined report with an undefined partial constant is itself complete. -/
theorem required_test :
    Required (answers present) (.output (.partialOp ()) .empty) ∧
      ¬ Required (answers missing) (.output (.partialOp ()) .empty) ∧
      Full (answers missing) :=
  ⟨domain_test.1, domain_test.2, full missing⟩

/-- The realization test actually constrains the native structure. -/
theorem realization_test :
    Realizes (answers present) present ∧
      ¬ Realizes (answers present) (candidate true (some false) false) := by
  refine ⟨realizes present, fun h => ?_⟩
  have e := h (.output (.total ()) .empty) false output_test.1
  exact Ne.symm Bool.false_ne_true
    (((candidate true (some false) false).model.graph_total_iff _ _ _).mp e)

/-- Full coverage and compatibility alone can still fail structural testing. -/
theorem structural_test :
    Structural (answers present) ∧
      (Full (reports InfiniteExample.part (fun _ => 0)) ∧
        ¬ Structural (reports InfiniteExample.part (fun _ => 0))) :=
  ⟨structural present, full_of_cover (InfiniteExample.covered _),
    fun h => InfiniteExample.not_total _ (h.total ())⟩

/-- The nullary term whose graph is queried in both Boolean assignments. -/
def constant : Term sig [] () := .app (sig := sig) (.total ()) (@Term.argsNil sig [])

/-- Term evaluation reads the actual total graph. -/
theorem evaluation_test :
    evaluates (answers present) constant .empty false ∧
      ¬ evaluates (answers present) constant .empty true := by
  unfold constant
  rw [evaluates, evaluates]
  refine ⟨⟨.empty, (fun i => nomatch i), graph_test.1⟩, ?_⟩
  rintro ⟨x, _, h⟩
  rw [Assignment.eq_empty x] at h
  exact graph_test.2 h

/-- The free variable names the proposed output of the nullary operation. -/
def observes : Atomic sig [()] :=
  .graph (sig := sig) (.total ()) (fun i => nomatch i) .here

/-- Supply the observed element at the only variable of the query. -/
def input (b : Bool) : Assignment frame.carrier [()] := .cons b .empty

/-- Evaluating the same atomic query with both one-variable assignments. -/
theorem atom_test :
    atom (answers present) observes (input false) ∧
      ¬ atom (answers present) observes (input true) := by
  have q (b : Bool) :
      atom (answers present) observes (input b) ↔ Graph (answers present) (.total ()) .empty b := by
    let ρ : Renaming ([] : List sig.SortType) [()] := fun i => nomatch i
    change Graph (answers present) (.total ()) ((input b).pull ρ) b ↔ _
    rw [Assignment.eq_empty ((input b).pull ρ)]
  rw [q, q]
  exact graph_test

/-- The positive formula retains the actual answer. -/
theorem formula_test :
    holds (answers present) (.atom observes) (input false) ∧
      ¬ holds (answers present) (.atom observes) (input true) := by
  rw [holds, holds]
  exact atom_test

/-- Checking all assignments rejects the sequent requiring every input to be the constant. -/
theorem law_test :
    checks (answers present) ⟨[()], .atom observes, .atom observes⟩ ∧
      ¬ checks (answers present) ⟨[()], .truth, .atom observes⟩ := by
  refine ⟨fun _ h => h, fun h => formula_test.2 (h (input true) ?_)⟩
  rw [holds]
  trivial

end SHIGURE.Reconstruction.Coverage.RecordExamples

namespace SHIGURE.Reconstruction.Coverage.Example

open Observation

/-- Keep just the source that gives a literal answer to the sole item. -/
def literal (_ : Unit) := sources.single false

/-- Both possible values of the truth slot, kept as independent assignments. -/
def trials : Set (Names frame) := {names false,names true}

/-- A literal answer leaves the unused name free. Including the source that
uses the name makes the same assignments inconsistent with one another. -/
theorem alternatives_test :
    Full (alternatives literal trials) ∧ ¬ Agree (alternatives sources.single trials) := by
  have e (z : trials) (x : key.Answer) :
      alternatives literal trials (z,()) key x ↔ (⟨true⟩ : ULift Bool) = x := by
    change reports sources.single z.val false key x ↔ _
    have hz : z.val = names false ∨ z.val = names true := z.property
    rcases hz with ez | ez <;> rw [ez, reported] <;> exact Iff.rfl
  have mem : names false ∈ trials := Set.mem_insert _ _
  refine ⟨⟨fun k _ => ?_,?_⟩, fun bad => conflicting ?_⟩
  · rw [only k]
    exact ⟨_,(⟨_,mem⟩,()),(e _ _).mpr rfl⟩
  · rintro ⟨z,⟨⟩⟩ ⟨w,⟨⟩⟩ k
    rw [only k]
    exact fun _ _ hx hy => ((e _ _).mp hx).symm.trans ((e _ _).mp hy)
  · exact fun i j => bad (⟨_,mem⟩,i) (⟨_,mem⟩,j)

/-- The same model really occurs in two distinct completions, differing
only in a slot which occurs in none of the selected records. -/
theorem unused_slot :
    ∃ a b : World frame, a ∈ (union literal).Comp ∧ b ∈ (union literal).Comp ∧
      a.slot ≠ b.slot ∧ a.model = b.model := by
  have m (z : Names frame) : {point with slot := z} ∈ (union literal).Comp := by
    apply (mem_union literal _).mpr
    intro i
    apply (sources.mem_single false _).mpr
    refine ⟨trivial,fun r hr => ?_⟩
    change r ∈ [key.record (response false)] at hr
    obtain rfl := List.mem_singleton.mp hr
    exact Iff.rfl
  exact ⟨_,_,m (names false),m (names true),
    fun h => Bool.false_ne_true (congrArg (fun z : Names frame => (z ()).down) h),rfl⟩

end SHIGURE.Reconstruction.Coverage.Example
