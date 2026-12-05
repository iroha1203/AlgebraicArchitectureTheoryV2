import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part3.SemanticChanges.CopyingChosenContextAdapter
import Formal.SHIGURE.Part3.SemanticChanges.SetContextCoefficientFamily
import Formal.SHIGURE.Part3.SemanticChanges.SpecifiedChosenContextAdapter
import Formal.SHIGURE.Part3.SemanticChanges.SpecifiedChosenContextExamples
import Formal.SHIGURE.Part3.SemanticChanges.TensorChosenContextExamples

/-! # Original chosen declarations and native context restriction audits -/

namespace SHIGURE.AxiomAudit.Part3ChosenDeclarationContexts

/-- Kernel-checked anchor for the original chosen-context audit. -/
theorem audit_anchor (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.SemanticChanges.functorOfPointwiseHEq,
  SHIGURE.SemanticChanges.TheoryRows.reindex,
  SHIGURE.SemanticChanges.TheoryRows.reindexFamily,
  SHIGURE.SemanticChanges.SetTheory.RepresentativeSupported,
  SHIGURE.SemanticChanges.SetTheory.representativeSupported_full,
  SHIGURE.SemanticChanges.SetTheory.inverseLaw_identity_supported,
  SHIGURE.SemanticChanges.SetTheory.inverseLaw_identity_not_supported_empty,
  SHIGURE.SemanticChanges.SetTheory.RepresentativeSupported.restrictedInterpretation,
  SHIGURE.SemanticChanges.SetTheory.ComparisonWitness,
  SHIGURE.SemanticChanges.SetTheory.ComparisonSupported,
  SHIGURE.SemanticChanges.SetTheory.ChosenInterpretations,
  SHIGURE.SemanticChanges.SetTheory.model_context_square,
  SHIGURE.SemanticChanges.SetTheory.contextInterpretation_copying,
  SHIGURE.SemanticChanges.SetTheory.copying_context_coefficient_square,
  SHIGURE.SemanticChanges.SetTheory.ChosenInterpretations.restrict,
  SHIGURE.SemanticChanges.SetTheory.ChosenInterpretations.restrictedTheoryFunctor,
  SHIGURE.SemanticChanges.SetTheory.ChosenInterpretations.restrict_rep,
  SHIGURE.SemanticChanges.SetTheory.ChosenInterpretations.restrict_identificationIndex,
  SHIGURE.SemanticChanges.SetTheory.ChosenInterpretations.restrict_identificationSource,
  SHIGURE.SemanticChanges.SetTheory.ChosenInterpretations.restrict_identificationTarget,
  SHIGURE.SemanticChanges.SetTheory.ChosenInterpretations.restrict_identificationLeft,
  SHIGURE.SemanticChanges.SetTheory.ChosenInterpretations.restrict_identificationRight,
  SHIGURE.SemanticChanges.SetTheory.ChosenInterpretations.restrict_unit_trees,
  SHIGURE.SemanticChanges.SetTheory.ChosenInterpretations.restrict_composition_trees,
  SHIGURE.SemanticChanges.SetTheory.ChosenInterpretations.restrict_identification_trees,
  SHIGURE.SemanticChanges.SetTheory.ChosenInterpretations.contextRestriction,
  SHIGURE.SemanticChanges.SetTheory.ChosenInterpretations.contextRestriction_id,
  SHIGURE.SemanticChanges.SetTheory.ChosenInterpretations.contextRestriction_comp,
  SHIGURE.SemanticChanges.SetTheory.ChosenInterpretations.contextCoefficientFamily,
  SHIGURE.SemanticChanges.SetTheory.ChosenInterpretations.contextCoefficientFamily_interchange,
  SHIGURE.SemanticChanges.SetTheory.ChosenInterpretations.contextModelRestriction_obj,
  SHIGURE.SemanticChanges.SetTheory.ChosenInterpretations.contextModelRestriction_state,
  SHIGURE.SemanticChanges.SetTheory.ChosenInterpretations.copyingContextFamily,
  SHIGURE.SemanticChanges.SetTheory.ChosenInterpretations.copyingContextFamily_interchange,
  SHIGURE.SemanticChanges.SetTheory.ChosenInterpretations.copyingContextChange_app,
  SHIGURE.SemanticChanges.SetTheory.ChosenInterpretations.copyingContextFamilyAt_interchange,
  SHIGURE.SemanticChanges.SetTheory.ChosenInterpretations.copyingContext_coefficientUnit,
  SHIGURE.SemanticChanges.SetTheory.ChosenInterpretations.copyingContext_coefficientComposition,
  SHIGURE.SemanticChanges.SetTheory.ChosenInterpretations.copyingContextModelRestriction_obj,
  SHIGURE.SemanticChanges.SetTheory.ChosenInterpretations.copyingContextModelRestriction_state,
  SHIGURE.SemanticChanges.SetTheory.ChosenExamples.closed_detects_unit_and_composition,
  SHIGURE.SemanticChanges.SetTheory.ChosenExamples.closed_detects_declared_identification,
  SHIGURE.SemanticChanges.SetTheory.ChosenExamples.restrictedTrueModel,
  SHIGURE.SemanticChanges.TensorTheory.restrictedTheoryFunctor,
  SHIGURE.SemanticChanges.TensorTheory.chosenModels,
  SHIGURE.SemanticChanges.TensorTheory.chosenFullCoefficientFamily_fiber,
  SHIGURE.SemanticChanges.TensorTheory.chosenFullCoefficientFamily_theoryPullback,
  SHIGURE.SemanticChanges.TensorTheory.chosenFullCoefficientFamily_change,
  SHIGURE.SemanticChanges.TensorTheory.chosenFullCoefficientFamily_interchange,
  SHIGURE.SemanticChanges.TensorTheory.chosenFullCoefficientFamily_coefficientUnit,
  SHIGURE.SemanticChanges.TensorTheory.chosenFullCoefficientFamily_coefficientComposition,
  SHIGURE.SemanticChanges.TensorTheory.chosenContextChange_app,
  SHIGURE.SemanticChanges.TensorTheory.chosenContextFamily_interchange,
  SHIGURE.SemanticChanges.TensorTheory.chosenModelRestriction_obj,
  SHIGURE.SemanticChanges.TensorTheory.chosenModelRestriction_state,
  SHIGURE.SemanticChanges.TensorTheory.Specified.restrictedTheoryFunctor,
  SHIGURE.SemanticChanges.TensorTheory.Specified.chosenModels,
  SHIGURE.SemanticChanges.TensorTheory.Specified.chosenFullCoefficientFamily_fiber,
  SHIGURE.SemanticChanges.TensorTheory.Specified.chosenFullCoefficientFamily_theoryPullback,
  SHIGURE.SemanticChanges.TensorTheory.Specified.chosenFullCoefficientFamily_change,
  SHIGURE.SemanticChanges.TensorTheory.Specified.chosenFullCoefficientFamily_interchange,
  SHIGURE.SemanticChanges.TensorTheory.Specified.chosenFullCoefficientFamily_coefficientUnit,
  SHIGURE.SemanticChanges.TensorTheory.Specified.chosenFullCoefficientFamily_coefficientComposition,
  SHIGURE.SemanticChanges.TensorTheory.Specified.chosenContextChange_app,
  SHIGURE.SemanticChanges.TensorTheory.Specified.chosenContextFamily_interchange,
  SHIGURE.SemanticChanges.TensorTheory.Specified.chosenModelRestriction_obj,
  SHIGURE.SemanticChanges.TensorTheory.Specified.chosenModelRestriction_state,
  SHIGURE.SemanticChanges.TensorTheory.ChosenContextExamples.admissibility_detects_original_identification,
  SHIGURE.SemanticChanges.TensorTheory.ChosenContextExamples.totalState_designates_one,
  SHIGURE.SemanticChanges.TensorTheory.Specified.ChosenContextExamples.identification_detects_partial_name,
  SHIGURE.SemanticChanges.TensorTheory.Specified.ChosenContextExamples.retainedModel,
  SHIGURE.SemanticChanges.TensorTheory.Specified.ChosenContextExamples.original_partial_values
]

end SHIGURE.AxiomAudit.Part3ChosenDeclarationContexts

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part3ChosenDeclarationContexts
