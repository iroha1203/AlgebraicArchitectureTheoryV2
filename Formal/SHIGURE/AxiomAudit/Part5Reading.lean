import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Transport.AtomGraph
import Formal.SHIGURE.Part5.Transport.CoefficientExamples
import Formal.SHIGURE.Part5.Transport.Observation
import Formal.SHIGURE.Part5.Transport.Presentation
import Formal.SHIGURE.Part5.Transport.Reflection
import Formal.SHIGURE.Part5.Transport.Residual
import Formal.SHIGURE.Part5.Transport.RetainedReading
import Formal.SHIGURE.Part5.Transport.ObservedValues
import Formal.SHIGURE.Part5.Transport.WitnessExamples

/-! # 第14章 §14.1　観測と係数変更の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Reading

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transport.TranslatedAtom,
  SHIGURE.Transport.translated_graph,
  SHIGURE.Transport.translated_domain_of_graph,
  SHIGURE.Transport.mapEvaluationAtom,
  SHIGURE.Transport.TranslatedAtom.declaration,
  SHIGURE.Transport.readAtom,
  SHIGURE.Transport.readAtom_declaration,
  SHIGURE.Transport.PrimitiveOccurrence,
  SHIGURE.Transport.PrimitiveOccurrence.boundValue_ne_body,
  SHIGURE.Transport.PrimitiveOccurrence.exists_graph,
  SHIGURE.LinearDomain.evenTensorEquiv,
  SHIGURE.LinearDomain.even_inclusion_not_injective,
  SHIGURE.LinearDomain.twice_kernel_change,
  SHIGURE.LinearDomain.twice_not_iso,
  SHIGURE.LinearDomain.twice_rational_iso,
  SHIGURE.LinearDomain.rationalization_not_equivalence,
  SHIGURE.Transport.LawSample,
  SHIGURE.Transport.Selection,
  SHIGURE.Transport.observation,
  SHIGURE.Transport.readingArrow,
  SHIGURE.Transport.read_after_change,
  SHIGURE.Transport.read_law,
  SHIGURE.Transport.Witness,
  SHIGURE.Transport.sendWitness,
  SHIGURE.Transport.read_exists,
  SHIGURE.Transport.presentationRelations,
  SHIGURE.Transport.presentationRelations_eq_range,
  SHIGURE.Transport.presentationEquiv,
  SHIGURE.Transport.presentationEquiv_symm_mkQ,
  SHIGURE.Transport.presentationEquiv_tmul_mkQ,
  SHIGURE.Transport.presentationEquiv_symm_single,
  SHIGURE.Transport.formula_iff,
  SHIGURE.Transport.graph_iff,
  SHIGURE.Transport.relation_iff,
  SHIGURE.Transport.domain_iff,
  SHIGURE.Transport.read_law_iff,
  SHIGURE.Transport.translateEquation,
  SHIGURE.Transport.joint_iff,
  SHIGURE.Transport.translateInput,
  SHIGURE.Transport.pullback_residual,
  SHIGURE.Transport.change_residual,
  SHIGURE.Transport.translation_closure,
  SHIGURE.Transport.Selection.retainedFacts,
  SHIGURE.Transport.Selection.retainedLaws,
  SHIGURE.Transport.Selection.retainedInputs,
  SHIGURE.Transport.Selection.map_retained_fact,
  SHIGURE.Transport.Selection.retained_law_support,
  SHIGURE.Transport.Selection.read_retained_law,
  SHIGURE.Transport.Selection.read_retained_inputs,
  SHIGURE.Transport.changeShape,
  SHIGURE.Transport.changeValues,
  SHIGURE.Transport.observed_arrow_iff,
  SHIGURE.Transport.changeValues_components,
  SHIGURE.Transport.projectObservation,
  SHIGURE.Transport.project_changeValues,
  SHIGURE.Transport.WitnessExample.complement_witness,
  SHIGURE.Transport.WitnessExample.wrong_value,
  SHIGURE.Transport.WitnessExample.no_witness
]

end SHIGURE.AxiomAudit.Part5Reading

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Reading
