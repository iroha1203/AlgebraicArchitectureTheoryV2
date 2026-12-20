import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part6.ObservationSufficiency.BasisChange
import Formal.SHIGURE.Part6.ObservationSufficiency.CandidateExamples
import Formal.SHIGURE.Part6.ObservationSufficiency.CoefficientChange
import Formal.SHIGURE.Part6.ObservationSufficiency.CommonTransport
import Formal.SHIGURE.Part6.ObservationSufficiency.DiagonalExample
import Formal.SHIGURE.Part6.ObservationSufficiency.EntryExample
import Formal.SHIGURE.Part6.ObservationSufficiency.Factorization
import Formal.SHIGURE.Part6.ObservationSufficiency.GroupTest
import Formal.SHIGURE.Part6.ObservationSufficiency.Image
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSections
import Formal.SHIGURE.Part6.ObservationSufficiency.MarkExamples
import Formal.SHIGURE.Part6.ObservationSufficiency.MarkedTerms
import Formal.SHIGURE.Part6.ObservationSufficiency.Pointed
import Formal.SHIGURE.Part6.ObservationSufficiency.Readouts
import Formal.SHIGURE.Part6.ObservationSufficiency.Sections

/-! # Kernel audit for queries and common answers (§§20.1–20.3) -/

namespace SHIGURE.AxiomAudit.Part6Observations

/-- The constant reading of Example 20.6 supports a unique decision
about existence, but no common answer. -/
theorem check_existence_and_selection :
    (∃! g : Set.range (fun _ : Bool => ()) → Prop,
      (fun x : Bool => ∃ c : Bool, x = c) =
        g ∘ Set.rangeFactorization (fun _ : Bool => ())) ∧
      ¬ Query.Selects (fun _ : Bool => ()) Eq :=
  ⟨(Query.factor_iff _ _).mpr Query.constant_feasibility.2.1,
    Query.constant_feasibility.2.2.2⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Query.trace_conjugate,
  SHIGURE.Query.conjugate_entry,
  SHIGURE.Query.matrix_change,
  SHIGURE.Query.trace_basis,
  SHIGURE.Query.constant_feasibility,
  SHIGURE.Query.constant_not_sufficient,
  SHIGURE.Query.identity_recovers,
  SHIGURE.Query.empty_factor,
  SHIGURE.Query.readMoving,
  SHIGURE.Query.readMoving_apply,
  SHIGURE.Query.readMoving_word,
  SHIGURE.Query.descendMoving,
  SHIGURE.Query.descendMoving_apply,
  SHIGURE.Query.valueProduct,
  SHIGURE.Query.bundleMoving,
  SHIGURE.Query.bundleMoving_apply,
  SHIGURE.Query.bundleMoving_comp,
  SHIGURE.Query.common_map_iff,
  SHIGURE.Query.commonEquiv,
  SHIGURE.Query.commonEquiv_apply,
  SHIGURE.Query.Diagonal.signature,
  SHIGURE.Query.Diagonal.context,
  SHIGURE.Query.Diagonal.model,
  SHIGURE.Query.Diagonal.permute,
  SHIGURE.Query.Diagonal.family,
  SHIGURE.Query.Diagonal.diagonal,
  SHIGURE.Query.Diagonal.domain_iff,
  SHIGURE.Query.Diagonal.no_input,
  SHIGURE.Query.Diagonal.point,
  SHIGURE.Query.Diagonal.reading,
  SHIGURE.Query.Diagonal.common_reading,
  SHIGURE.Query.entry_changes,
  SHIGURE.Query.Sufficient,
  SHIGURE.Query.factor_iff,
  SHIGURE.Query.Sufficient.refine,
  SHIGURE.Query.test_iff,
  SHIGURE.Query.common,
  SHIGURE.Query.mem_common,
  SHIGURE.Query.pointwise_of_common,
  SHIGURE.Query.choose_common_iff,
  SHIGURE.Query.Selects,
  SHIGURE.Query.selects_iff,
  SHIGURE.Query.selects_eq_iff,
  SHIGURE.Query.predicate_iff,
  SHIGURE.Query.mem_iff_observed_mem,
  SHIGURE.Query.sufficient_mem_iff,
  SHIGURE.Query.factor_mem_iff,
  SHIGURE.Query.fromInputs,
  SHIGURE.Query.generated,
  SHIGURE.Query.generated_apply,
  SHIGURE.Query.image_map,
  SHIGURE.Query.image_factor,
  SHIGURE.Query.toValueImage_surjective,
  SHIGURE.Query.marked_image_map,
  SHIGURE.Query.leftValue,
  SHIGURE.Query.leftValue_apply,
  SHIGURE.Query.rightValue,
  SHIGURE.Query.rightValue_apply,
  SHIGURE.Query.residualValue,
  SHIGURE.Query.residualValue_apply,
  SHIGURE.Query.required_residual_zero,
  SHIGURE.Query.truthValue,
  SHIGURE.Query.truthValue_iff,
  SHIGURE.Query.Marks.signature,
  SHIGURE.Query.Marks.model,
  SHIGURE.Query.Marks.word,
  SHIGURE.Query.Marks.graph_iff,
  SHIGURE.Query.Marks.domain_eq,
  SHIGURE.Query.Marks.no_mark,
  SHIGURE.Query.Marks.empty_target,
  SHIGURE.Query.Marks.point,
  SHIGURE.Query.Marks.forget_contrast,
  SHIGURE.Query.tuples,
  SHIGURE.Query.termDomain,
  SHIGURE.Query.termEvaluation,
  SHIGURE.Query.termEvaluation_mem,
  SHIGURE.Query.markedTerm,
  SHIGURE.Query.markedTerm_apply,
  SHIGURE.Query.markedTerm_map,
  SHIGURE.Query.pointedTerm,
  SHIGURE.Query.forgetTuple,
  SHIGURE.Query.forgetTuple_apply,
  SHIGURE.Query.pointedStates,
  SHIGURE.Query.Marks,
  SHIGURE.Query.Marks.allowed,
  SHIGURE.Query.Marks.inside,
  SHIGURE.Query.Marks.family,
  SHIGURE.Query.Marks.transport,
  SHIGURE.Query.Marks.projection,
  SHIGURE.Query.Marks.mem_range_projection,
  SHIGURE.Query.Marks.reading,
  SHIGURE.Query.Marks.reading_map,
  SHIGURE.Query.Marks.marked,
  SHIGURE.Query.Marks.marked_factors,
  SHIGURE.Query.Marks.movingReading,
  SHIGURE.Query.Marks.movingReading_apply,
  SHIGURE.Query.Marks.movingQuery,
  SHIGURE.Query.Marks.movingQuery_apply,
  SHIGURE.Query.readWord,
  SHIGURE.Query.readWord_eq,
  SHIGURE.Query.readWord_map,
  SHIGURE.Query.Unmarked,
  SHIGURE.Query.unmarked_iff,
  SHIGURE.Query.unmarked_on_image,
  SHIGURE.Query.Unmarked.map,
  SHIGURE.Query.states,
  SHIGURE.Query.wordValue,
  SHIGURE.Query.wordValue_mem,
  SHIGURE.Query.termValue,
  SHIGURE.Query.termValue_mem,
  SHIGURE.Query.readSection,
  SHIGURE.Query.readSection_apply,
  SHIGURE.Query.wordQuery,
  SHIGURE.Query.wordQuery_apply,
  SHIGURE.Query.forgetMarks,
  SHIGURE.Query.forgetMarks_apply,
  SHIGURE.Query.bundle,
  SHIGURE.Query.bundle_apply,
  SHIGURE.Query.observation,
  SHIGURE.Query.observationImage,
  SHIGURE.Query.observationImage_surjective
]

end SHIGURE.AxiomAudit.Part6Observations

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part6Observations
