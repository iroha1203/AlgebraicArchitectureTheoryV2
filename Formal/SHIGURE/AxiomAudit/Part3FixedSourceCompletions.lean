import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part3.QuotientsSymmetry.WalkingSplitDiagramApi
import Formal.SHIGURE.Part3.QuotientsSymmetry.FixedSourceSplittings
import Formal.SHIGURE.Part3.QuotientsSymmetry.FixedSourceSplitCompletion
import Formal.SHIGURE.Part3.QuotientsSymmetry.FixedSourceSplitCompletionExamples

/-! # Kernel audit for the fixed-source splitting completions of Chapter 9.3 -/

namespace SHIGURE.AxiomAudit.Part3FixedSourceCompletions

/-- Keep the audit namespace nonempty using a kernel-checked proposition. -/
theorem and_true_eq (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.QuotientsSymmetry.WalkingSplit.diagram_evaluateDiagram,
  SHIGURE.QuotientsSymmetry.WalkingSplit.diagramNatTrans_ext,
  SHIGURE.QuotientsSymmetry.WalkingSplit.diagramNatTrans,
  SHIGURE.QuotientsSymmetry.WalkingSplit.diagramNatTrans_app_source,
  SHIGURE.QuotientsSymmetry.WalkingSplit.diagramNatTrans_app_target,
  SHIGURE.QuotientsSymmetry.WalkingSplit.diagramNatIso,
  SHIGURE.QuotientsSymmetry.WalkingSplit.diagramNatIso_hom_app_source,
  SHIGURE.QuotientsSymmetry.WalkingSplit.diagramNatIso_hom_app_target,
  SHIGURE.QuotientsSymmetry.FixedSourceSplitting,
  SHIGURE.QuotientsSymmetry.FixedSourceSplitting.toSplitting,
  SHIGURE.QuotientsSymmetry.FixedSourceSplitting.Hom,
  SHIGURE.QuotientsSymmetry.FixedSourceSplitting.hom_map_eq,
  SHIGURE.QuotientsSymmetry.FixedSourceSplitting.composite_eq_of_hom,
  SHIGURE.QuotientsSymmetry.FixedSourceSplitting.homOfCompositeEq,
  SHIGURE.QuotientsSymmetry.FixedSourceSplitting.forget,
  SHIGURE.QuotientsSymmetry.FixedSourceIdempotent,
  SHIGURE.QuotientsSymmetry.FixedSourceSplitting.idempotent,
  SHIGURE.QuotientsSymmetry.FixedSourceSplitting.toIdempotents,
  SHIGURE.QuotientsSymmetry.FixedSourceSplitting.toIdempotentsFullyFaithful,
  SHIGURE.QuotientsSymmetry.FixedSourceSplitting.ambientIdempotent,
  SHIGURE.QuotientsSymmetry.FixedSourceSplitting.ofIdempotent,
  SHIGURE.QuotientsSymmetry.FixedSourceSplitting.ofIdempotent_idempotent,
  SHIGURE.QuotientsSymmetry.FixedSourceSplitting.toIdempotents_isEquivalence,
  SHIGURE.QuotientsSymmetry.FixedSourceSplitting.idempotentsEquivalence,
  SHIGURE.QuotientsSymmetry.WalkingSplit.fixedSourceDiagram,
  SHIGURE.QuotientsSymmetry.WalkingSplit.SourceSplitCompletion,
  SHIGURE.QuotientsSymmetry.WalkingSplit.sourceIdentification,
  SHIGURE.QuotientsSymmetry.WalkingSplit.sourceIdentification_comp,
  SHIGURE.QuotientsSymmetry.WalkingSplit.sourceComparison_eq,
  SHIGURE.QuotientsSymmetry.WalkingSplit.sourceIdentification_inv_comp,
  SHIGURE.QuotientsSymmetry.WalkingSplit.strictSourceSplitting,
  SHIGURE.QuotientsSymmetry.WalkingSplit.strictSourceComparisons,
  SHIGURE.QuotientsSymmetry.WalkingSplit.sourceCompletion_hom_ext,
  SHIGURE.QuotientsSymmetry.WalkingSplit.fixedSourceTarget,
  SHIGURE.QuotientsSymmetry.WalkingSplit.sourceComparisonIso,
  SHIGURE.QuotientsSymmetry.WalkingSplit.sourceCompletionComparison,
  SHIGURE.QuotientsSymmetry.WalkingSplit.sourceCompletionComparison_target,
  SHIGURE.QuotientsSymmetry.WalkingSplit.strictSourceComparisonsFullyFaithful,
  SHIGURE.QuotientsSymmetry.WalkingSplit.sourceCompletionOfSplitting,
  SHIGURE.QuotientsSymmetry.WalkingSplit.sourceCompletionOfSplittingComparison,
  SHIGURE.QuotientsSymmetry.WalkingSplit.strictSourceComparisons_isEquivalence,
  SHIGURE.QuotientsSymmetry.WalkingSplit.sourceSplittingsEquivalence,
  SHIGURE.QuotientsSymmetry.WalkingSplit.sourceCompletionIdempotents,
  SHIGURE.QuotientsSymmetry.WalkingSplit.sourceCompletionIdempotents_map,
  SHIGURE.QuotientsSymmetry.WalkingSplit.sourceCompletionIdempotentsEquivalence,
  SHIGURE.QuotientsSymmetry.WalkingSplit.sourceCompletionOfIdempotent,
  SHIGURE.QuotientsSymmetry.WalkingSplit.sourceCompletionOfIdempotent_readout,
  SHIGURE.QuotientsSymmetry.FixedSourceSplitExamples.system,
  SHIGURE.QuotientsSymmetry.FixedSourceSplitExamples.quotientSystem,
  SHIGURE.QuotientsSymmetry.FixedSourceSplitExamples.quotientMap,
  SHIGURE.QuotientsSymmetry.FixedSourceSplitExamples.sectionMap,
  SHIGURE.QuotientsSymmetry.FixedSourceSplitExamples.splitting,
  SHIGURE.QuotientsSymmetry.FixedSourceSplitExamples.splitting_idempotent,
  SHIGURE.QuotientsSymmetry.FixedSourceSplitExamples.flip,
  SHIGURE.QuotientsSymmetry.FixedSourceSplitExamples.flipIso,
  SHIGURE.QuotientsSymmetry.FixedSourceSplitExamples.flip_not_idempotent,
  SHIGURE.QuotientsSymmetry.FixedSourceSplitExamples.plainCompletion,
  SHIGURE.QuotientsSymmetry.FixedSourceSplitExamples.twistedCompletion,
  SHIGURE.QuotientsSymmetry.FixedSourceSplitExamples.same_underlying_diagram,
  SHIGURE.QuotientsSymmetry.FixedSourceSplitExamples.plain_idempotent_value,
  SHIGURE.QuotientsSymmetry.FixedSourceSplitExamples.twisted_idempotent_value,
  SHIGURE.QuotientsSymmetry.FixedSourceSplitExamples.no_comparison_plain_twisted,
  SHIGURE.QuotientsSymmetry.FixedSourceSplitExamples.identity_comparison,
  SHIGURE.QuotientsSymmetry.FixedSourceSplitExamples.classification
]

end SHIGURE.AxiomAudit.Part3FixedSourceCompletions

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part3FixedSourceCompletions
