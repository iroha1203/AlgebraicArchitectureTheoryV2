import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part1.NameOnlyBasicExamples
import Formal.SHIGURE.Part1.NameOnlyComposition
import Formal.SHIGURE.Part1.NameOnlyFullExamples
import Formal.SHIGURE.Part1.NameOnlyInterpretations
import Formal.SHIGURE.Part1.NameOnlyModelReadout
import Formal.SHIGURE.Part1.SignatureNameComposition
import Formal.SHIGURE.Part1.TheorySortMaps

/-! # Kernel audit for general typed-name interpretations and whole actual reducts -/

namespace SHIGURE.AxiomAudit.Part1NameInterpretations

/-- A nonempty namespace checked by the standard dependency command. -/
theorem and_true_eq (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.NameOnlyBasicExamples.fixedSignature,
  SHIGURE.NameOnlyBasicExamples.ambientSignature,
  SHIGURE.NameOnlyBasicExamples.names,
  SHIGURE.NameOnlyBasicExamples.ambientStructure,
  SHIGURE.NameOnlyBasicExamples.ambientModel,
  SHIGURE.NameOnlyBasicExamples.fixedData,
  SHIGURE.NameOnlyBasicExamples.positive_pullback,
  SHIGURE.NameOnlyBasicExamples.negative_reduct,
  SHIGURE.NameOnlyBasicExamples.negative_pullback,
  SHIGURE.SignatureNames.formula_identity,
  SHIGURE.SignatureNames.formula_graph,
  SHIGURE.SignatureNames.formula_comp,
  SHIGURE.SignatureNames.theoryHom_identity,
  SHIGURE.SignatureNames.ambientHom_comp,
  SHIGURE.SignatureNames.theoryHom_comp,
  SHIGURE.SignatureNames.restrict_identity,
  SHIGURE.SignatureNames.restrict_comp,
  SHIGURE.NameOnlyFullExamples.fixedSignature,
  SHIGURE.NameOnlyFullExamples.ambientSignature,
  SHIGURE.NameOnlyFullExamples.names,
  SHIGURE.NameOnlyFullExamples.tuple,
  SHIGURE.NameOnlyFullExamples.ambientStructure,
  SHIGURE.NameOnlyFullExamples.ambientModel,
  SHIGURE.NameOnlyFullExamples.fixedData,
  SHIGURE.NameOnlyFullExamples.actualPullback,
  SHIGURE.NameOnlyFullExamples.actualPullback_obj_eq,
  SHIGURE.NameOnlyFullExamples.actualPullback_total,
  SHIGURE.NameOnlyFullExamples.actualPullback_relation,
  SHIGURE.NameOnlyFullExamples.actualPullback_partialDomain,
  SHIGURE.NameOnlyFullExamples.actualPullback_quantity,
  SHIGURE.NameOnlyFullExamples.actualPullback_partialValue,
  SHIGURE.NameOnlyFullExamples.actualPullback_partialValue_false,
  SHIGURE.NameOnlyFullExamples.emptySignature,
  SHIGURE.NameOnlyFullExamples.emptyStructure,
  SHIGURE.NameOnlyFullExamples.emptyModel,
  SHIGURE.NameOnlyFullExamples.empty_pullback,
  SHIGURE.NameOnlyFullExamples.emptyCarrierSignature,
  SHIGURE.NameOnlyFullExamples.emptyCarrierStructure,
  SHIGURE.NameOnlyFullExamples.emptyCarrierModel,
  SHIGURE.NameOnlyFullExamples.emptyCarrier_pullback,
  SHIGURE.Signature.emptyTheory,
  SHIGURE.SignatureNames.toTranslation,
  SHIGURE.SignatureNames.reindexedOperationGraph,
  SHIGURE.SignatureNames.atomicComparison,
  SHIGURE.SignatureNames.formulaComparison,
  SHIGURE.SignatureNames.reindexedTotal,
  SHIGURE.SignatureNames.reindexedQuantity,
  SHIGURE.SignatureNames.reindexedPartialDefined,
  SHIGURE.SignatureNames.reindexedDefinedPartial,
  SHIGURE.SignatureNames.toInterpretation,
  SHIGURE.SignatureNames.toTranslation_operation,
  SHIGURE.SignatureNames.toTranslation_relation,
  SHIGURE.SignatureNames.toTranslation_partialDomain,
  SHIGURE.SignatureNames.toInterpretation_onSort,
  SHIGURE.SignatureNames.toInterpretation_translation,
  SHIGURE.Structure.emptyModel,
  SHIGURE.SignatureNames.toInterpretation_pullback_obj_restrict,
  SHIGURE.SignatureNames.ambientHom,
  SHIGURE.SignatureNames.theoryHom,
  SHIGURE.SignatureNames.ambientHom_pullback_obj_restrict,
  SHIGURE.SignatureNames.ambientHom_sortMap,
  SHIGURE.SignatureNames.comp,
  SHIGURE.Theory.sortMap,
  SHIGURE.Theory.sortMap_ofInterpretation,
  SHIGURE.Theory.sortMap_id,
  SHIGURE.Theory.sortMap_comp,
  SHIGURE.Theory.modelPullback_carrier,
  SHIGURE.Theory.modelPullback_map_apply
]

end SHIGURE.AxiomAudit.Part1NameInterpretations

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part1NameInterpretations
