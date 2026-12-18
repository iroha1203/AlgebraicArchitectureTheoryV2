import Formal.SHIGURE.Part6.PartialPresentations.PartialExamples
import Formal.SHIGURE.Part6.PartialPresentations.RecordedReadings
import Formal.SHIGURE.Part6.PartialPresentations.TermEstimate

/-! # Strict binding with an unused variable (Construction 18.5)

The same term reads the partial constant of §18.1 and returns its outer
input. Only the partial record changes. The two candidates witnessing
`unrecorded_allows_both` also test agreement and correctness for the
presentation with explicit absence.
-/

namespace SHIGURE.Observation.PartialExamples

/-- The term `let z = p() in x` of Construction 18.5, in context `x`. -/
def unusedBinding : Term sig [()] () :=
  .letBind (.app (.partialOp ()) (Term.argsNil (sig := sig) (Γ := [()]))) (.var (.there .here))

/-- The initializer has no arguments, so strict evaluation first looks up its output. -/
theorem term_unusedBinding (d : Readings frame) (γ : Assignment frame.carrier [()]) :
    d.term unusedBinding γ =
      (d.output (.partialOp ()) .empty).bind (fun _ => .known (γ .here)) := by
  rw [unusedBinding, Readings.term_let, Readings.term_app,
    (Estimates.known_iff _ .empty).mpr (fun i => nomatch i)]
  rfl

/-- A concrete output in place of the domain bit of `absent` in Definition 18.1. -/
def recordedTrue : Presentation frame :=
  ⟨Set.univ, {totalEntry, .output (.partialOp ()) .empty (.known true)}⟩

/-- The concrete record selects exactly the completions with partial value `true`. -/
theorem mem_recordedTrue_iff (w : World frame) :
    w ∈ recordedTrue.Comp ↔ w ∈ unrecorded.Comp ∧ w.partialOp () .empty = some true := by
  rw [Presentation.mem_comp, mem_unrecorded_iff, ← matches_total_iff, ← World.graph_partial]
  simp [recordedTrue, Entry.matches_output_iff, Source.read]

/-- Explicit absence propagates through the unused binding in Construction 18.5. -/
theorem unusedBinding_absent (γ : Assignment frame.carrier [()]) :
    absent.readings.term unusedBinding γ = .undefined := by
  have h : absent.readings.output (.partialOp ()) .empty = .undefined := by
    rw [Presentation.readings_output_undefined_iff, Presentation.not_recordedOutputs_nonempty_iff,
      Presentation.mem_absentInputs_partial_iff]
    simp [absent, totalEntry, absentEntry]
  rw [term_unusedBinding, h]
  rfl

/-- With no partial record the same strict binding remains uncertain. -/
theorem unusedBinding_unrecorded (γ : Assignment frame.carrier [()]) :
    unrecorded.readings.term unusedBinding γ = .unknown := by
  have h : unrecorded.readings.output (.partialOp ()) .empty = .unknown := by
    rw [Presentation.readings_output_unknown_iff, Presentation.not_recordedOutputs_nonempty_iff,
      Presentation.mem_absentInputs_partial_iff]
    simp [unrecorded, totalEntry]
  rw [term_unusedBinding, h]
  rfl

/-- A known initializer permits evaluation of the body at every outer input. -/
theorem unusedBinding_recordedTrue (γ : Assignment frame.carrier [()]) :
    recordedTrue.readings.term unusedBinding γ = .known (γ .here) := by
  have hw := (mem_recordedTrue_iff _).mpr ⟨unrecorded_allows_both.1.1, rfl⟩
  have h : recordedTrue.readings.output (.partialOp ()) .empty = .known true := by
    rw [Presentation.readings_output_known_iff _ ⟨_, hw⟩]
    exact Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rw [term_unusedBinding, h]
  rfl

/-- The undefined candidate realizes all primitive readings of the absence record. -/
theorem agrees_absent : absent.readings.Agrees (candidate false none false) :=
  absent.agrees_readings absent_examples.2.1

/-- Theorem 18.6 certifies the strict result against Part 1 evaluation in this completion. -/
theorem correct_unusedBinding_absent (γ : Assignment frame.carrier [()]) :
    (absent.readings.term unusedBinding γ).Correct
      (unusedBinding.Evaluates (candidate false none false).model γ) :=
  agrees_absent.term _ _

/-- The other candidate permits a classical result, contradicting definite failure. -/
theorem not_correct_unusedBinding_absent (γ : Assignment frame.carrier [()]) :
    ¬ (absent.readings.term unusedBinding γ).Correct
      (unusedBinding.Evaluates (candidate false (some true) false).model γ) := by
  rw [unusedBinding_absent, Estimate.undefined_iff]
  intro h
  refine h (γ .here) ⟨true, ⟨.empty, ?_, ?_⟩, rfl⟩
  · intro t i
    cases i
  · exact (World.graph_partial _ _ _ _).mpr rfl

/-- The term counterexample also refutes primitive agreement by Theorem 18.6. -/
theorem not_agrees_absent : ¬ absent.readings.Agrees (candidate false (some true) false) :=
  fun h => not_correct_unusedBinding_absent (.cons false .empty) (h.term _ _)

end SHIGURE.Observation.PartialExamples
