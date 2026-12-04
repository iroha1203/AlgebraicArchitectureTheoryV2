import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part3.QuotientsSymmetry.QuotientCompletionBase
import Formal.SHIGURE.Part3.QuotientsSymmetry.FixedQuotientCompletion
import Formal.SHIGURE.Part3.QuotientsSymmetry.FixedQuotientCompletionExamples

/-! # Kernel audit for the fixed-quotient completions of Chapter 9.3 -/

namespace SHIGURE.AxiomAudit.Part3FixedQuotientCompletions

/-- Keep the audit namespace nonempty using a kernel-checked proposition. -/
theorem and_true_eq (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.QuotientsSymmetry.WalkingSplit.FixedQuotientCompletion,
  SHIGURE.QuotientsSymmetry.WalkingSplit.quotientIdentification,
  SHIGURE.QuotientsSymmetry.WalkingSplit.quotientSourceIso,
  SHIGURE.QuotientsSymmetry.WalkingSplit.quotientTargetIso,
  SHIGURE.QuotientsSymmetry.WalkingSplit.quotientIdentification_naturality,
  SHIGURE.QuotientsSymmetry.WalkingSplit.completionSection,
  SHIGURE.QuotientsSymmetry.WalkingSplit.completionSection_val,
  SHIGURE.QuotientsSymmetry.WalkingSplit.quotientRestriction_eq,
  SHIGURE.QuotientsSymmetry.WalkingSplit.sectionSplitting,
  SHIGURE.QuotientsSymmetry.WalkingSplit.sectionCompletion,
  SHIGURE.QuotientsSymmetry.WalkingSplit.sectionCompletion_identification_app,
  SHIGURE.QuotientsSymmetry.WalkingSplit.sectionCompletion_sourceIso,
  SHIGURE.QuotientsSymmetry.WalkingSplit.sectionCompletion_targetIso,
  SHIGURE.QuotientsSymmetry.WalkingSplit.completionSection_sectionCompletion,
  SHIGURE.QuotientsSymmetry.WalkingSplit.quotientComparison_source,
  SHIGURE.QuotientsSymmetry.WalkingSplit.quotientComparison_target,
  SHIGURE.QuotientsSymmetry.WalkingSplit.completionSection_eq_of_comparison,
  SHIGURE.QuotientsSymmetry.WalkingSplit.completionSections,
  SHIGURE.QuotientsSymmetry.WalkingSplit.quotientComparison_unique,
  SHIGURE.QuotientsSymmetry.WalkingSplit.quotientNormalizationIso,
  SHIGURE.QuotientsSymmetry.WalkingSplit.quotientNormalizationIso_hom_app_source,
  SHIGURE.QuotientsSymmetry.WalkingSplit.quotientNormalizationIso_hom_app_target,
  SHIGURE.QuotientsSymmetry.WalkingSplit.quotientNormalization_fixed,
  SHIGURE.QuotientsSymmetry.WalkingSplit.quotientNormalization,
  SHIGURE.QuotientsSymmetry.WalkingSplit.quotientComparisonOfSectionEq,
  SHIGURE.QuotientsSymmetry.WalkingSplit.quotientComparison_nonempty_iff,
  SHIGURE.QuotientsSymmetry.WalkingSplit.completionSectionsFullyFaithful,
  SHIGURE.QuotientsSymmetry.WalkingSplit.completionSections_isEquivalence,
  SHIGURE.QuotientsSymmetry.WalkingSplit.strictSectionCompletions,
  SHIGURE.QuotientsSymmetry.WalkingSplit.quotientNormalizationNatIso,
  SHIGURE.QuotientsSymmetry.WalkingSplit.strictSectionCompletionReadoutIso,
  SHIGURE.QuotientsSymmetry.WalkingSplit.fixedQuotientCompletionEquivalence,
  SHIGURE.QuotientsSymmetry.WalkingSplit.fixedQuotientCompletionEquivalence_obj,
  SHIGURE.QuotientsSymmetry.FixedQuotientExamples.system,
  SHIGURE.QuotientsSymmetry.FixedQuotientExamples.quotientSystem,
  SHIGURE.QuotientsSymmetry.FixedQuotientExamples.quotientMap,
  SHIGURE.QuotientsSymmetry.FixedQuotientExamples.chosenSection,
  SHIGURE.QuotientsSymmetry.FixedQuotientExamples.sections_distinct,
  SHIGURE.QuotientsSymmetry.FixedQuotientExamples.quotient_surjective_noninjective,
  SHIGURE.QuotientsSymmetry.FixedQuotientExamples.completion_exists_for_each_section,
  SHIGURE.QuotientsSymmetry.FixedQuotientExamples.no_comparison_between_sections,
  SHIGURE.QuotientsSymmetry.FixedQuotientExamples.hiddenFlip,
  SHIGURE.QuotientsSymmetry.FixedQuotientExamples.quotientHiddenFlip,
  SHIGURE.QuotientsSymmetry.FixedQuotientExamples.twistedCompletion,
  SHIGURE.QuotientsSymmetry.FixedQuotientExamples.twistedCompletion_underlying_diagram,
  SHIGURE.QuotientsSymmetry.FixedQuotientExamples.twistedCompletion_sourceIso,
  SHIGURE.QuotientsSymmetry.FixedQuotientExamples.twistedCompletion_sourceIso_ne_refl,
  SHIGURE.QuotientsSymmetry.FixedQuotientExamples.twistedCompletion_targetIso,
  SHIGURE.QuotientsSymmetry.FixedQuotientExamples.twistedCompletion_readout,
  SHIGURE.QuotientsSymmetry.FixedQuotientExamples.twistedCompletion_actual_values,
  SHIGURE.QuotientsSymmetry.FixedQuotientExamples.twistedCompletion_no_false_comparison,
  SHIGURE.QuotientsSymmetry.FixedQuotientExamples.twistedCompletion_true_comparison,
  SHIGURE.QuotientsSymmetry.FixedQuotientExamples.swap_no_completion,
  SHIGURE.QuotientsSymmetry.FixedQuotientExamples.emptySystem,
  SHIGURE.QuotientsSymmetry.FixedQuotientExamples.empty_completion_exists
]

end SHIGURE.AxiomAudit.Part3FixedQuotientCompletions

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part3FixedQuotientCompletions
