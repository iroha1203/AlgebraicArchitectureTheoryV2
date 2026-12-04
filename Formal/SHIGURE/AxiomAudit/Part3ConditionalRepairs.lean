import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part3.QuotientsSymmetry.SurjectiveChangeFiber
import Formal.SHIGURE.Part3.QuotientsSymmetry.ConditionalQuotientRepairs
import Formal.SHIGURE.Part3.QuotientsSymmetry.ConditionalQuotientRepairsExamples

/-! # Kernel audit for the conditional quotient-repair comparison of Chapter 9.2 -/

namespace SHIGURE.AxiomAudit.Part3ConditionalRepairs

/-- Keep the audit namespace nonempty using a checked proposition. -/
theorem and_true_eq (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.QuotientsSymmetry.SurjectiveChangeProperty,
  SHIGURE.QuotientsSymmetry.SurjectiveChanges,
  SHIGURE.QuotientsSymmetry.surjectiveChangesForget,
  SHIGURE.QuotientsSymmetry.surjectiveSource,
  SHIGURE.QuotientsSymmetry.SurjectiveSourceFiber,
  SHIGURE.QuotientsSymmetry.SurjectiveSourceFiber.identification,
  SHIGURE.QuotientsSymmetry.SurjectiveSourceFiber.strictMap,
  SHIGURE.QuotientsSymmetry.SurjectiveSourceFiber.identification_inv_surjective,
  SHIGURE.QuotientsSymmetry.SurjectiveSourceFiber.strictMap_surjective,
  SHIGURE.QuotientsSymmetry.SurjectiveSourceFiber.comparison_source,
  SHIGURE.QuotientsSymmetry.SurjectiveSourceFiber.comparison_inverse_source,
  SHIGURE.QuotientsSymmetry.SurjectiveSourceFiber.strictMap_comparison,
  SHIGURE.QuotientsSymmetry.SurjectiveSourceFiber.Identifies,
  SHIGURE.QuotientsSymmetry.SurjectiveSourceFiber.identifies_iff,
  SHIGURE.QuotientsSymmetry.surjectiveRequirementEvaluation,
  SHIGURE.QuotientsSymmetry.surjectiveRequirementEvaluation_true_iff,
  SHIGURE.QuotientsSymmetry.ConditionalSurjectiveChanges,
  SHIGURE.QuotientsSymmetry.conditionalSurjective_identifies,
  SHIGURE.QuotientsSymmetry.conditionalSurjectiveObj,
  SHIGURE.QuotientsSymmetry.conditionalSurjectiveObj_record,
  SHIGURE.QuotientsSymmetry.conditionalRepair,
  SHIGURE.QuotientsSymmetry.conditionalRepairFunctor,
  SHIGURE.QuotientsSymmetry.conditionalRepairCoreFunctor,
  SHIGURE.QuotientsSymmetry.conditionalRepair_target,
  SHIGURE.QuotientsSymmetry.conditionalRepair_q,
  SHIGURE.QuotientsSymmetry.conditionalRepairCoreFunctor_map,
  SHIGURE.QuotientsSymmetry.surjectiveSourceFiber_hom_ext,
  SHIGURE.QuotientsSymmetry.conditionalSurjective_hom_ext,
  SHIGURE.QuotientsSymmetry.conditionalSurjectiveComparison,
  SHIGURE.QuotientsSymmetry.repairConditionalObj,
  SHIGURE.QuotientsSymmetry.repairConditionalObj_original_q,
  SHIGURE.QuotientsSymmetry.conditionalRepair_repairConditionalObj,
  SHIGURE.QuotientsSymmetry.conditionalSurjectiveStrictificationIso,
  SHIGURE.QuotientsSymmetry.conditionalSurjectiveStrictificationIso_target,
  SHIGURE.QuotientsSymmetry.conditionalRepairCoreFunctor_isEquivalence,
  SHIGURE.QuotientsSymmetry.conditionalRepairCoreEquivalence,
  SHIGURE.QuotientsSymmetry.conditionalRepairRecordRecovery,
  SHIGURE.QuotientsSymmetry.conditionalSurjectiveIntervalEquivalence,
  SHIGURE.QuotientsSymmetry.ConditionalExamples.pairSystem,
  SHIGURE.QuotientsSymmetry.ConditionalExamples.visibleSystem,
  SHIGURE.QuotientsSymmetry.ConditionalExamples.projection,
  SHIGURE.QuotientsSymmetry.ConditionalExamples.projection_surjective,
  SHIGURE.QuotientsSymmetry.ConditionalExamples.inclusion,
  SHIGURE.QuotientsSymmetry.ConditionalExamples.inclusion_not_surjective,
  SHIGURE.QuotientsSymmetry.ConditionalExamples.projection_admissible,
  SHIGURE.QuotientsSymmetry.ConditionalExamples.inclusion_not_admissible,
  SHIGURE.QuotientsSymmetry.ConditionalExamples.twist,
  SHIGURE.QuotientsSymmetry.ConditionalExamples.twistIso,
  SHIGURE.QuotientsSymmetry.ConditionalExamples.requirement,
  SHIGURE.QuotientsSymmetry.ConditionalExamples.reidentifiedProjection,
  SHIGURE.QuotientsSymmetry.ConditionalExamples.reidentifiedProjection_identification_ne_refl,
  SHIGURE.QuotientsSymmetry.ConditionalExamples.reidentifiedProjection_identifies,
  SHIGURE.QuotientsSymmetry.ConditionalExamples.identityFiber,
  SHIGURE.QuotientsSymmetry.ConditionalExamples.identity_not_identifies,
  SHIGURE.QuotientsSymmetry.ConditionalExamples.projection_evaluation_true,
  SHIGURE.QuotientsSymmetry.ConditionalExamples.identity_evaluation_ne_true,
  SHIGURE.QuotientsSymmetry.ConditionalExamples.acceptedProjection,
  SHIGURE.QuotientsSymmetry.ConditionalExamples.acceptedProjection_strict_q,
  SHIGURE.QuotientsSymmetry.ConditionalExamples.exampleIntervalEquivalence,
  SHIGURE.QuotientsSymmetry.ConditionalExamples.emptySystem,
  SHIGURE.QuotientsSymmetry.ConditionalExamples.emptyConditional_nonempty
]

end SHIGURE.AxiomAudit.Part3ConditionalRepairs

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part3ConditionalRepairs
