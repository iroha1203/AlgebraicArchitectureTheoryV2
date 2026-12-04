import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveComparisons
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveComparisonGroupoid
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveComparisonEquivalence
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveComparisonExamples
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveEndpointFiberBase
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveEndpointFiber
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveEndpointFiberExamples

/-! # Kernel audit for the primitive comparison groupoid and specified endpoint fiber -/

namespace SHIGURE.AxiomAudit.Part3PrimitiveComparisons

/-- A nonempty audit namespace checked by the standard-axiom command. -/
theorem and_true_eq (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.SemanticChanges.PrimitiveChange,
  SHIGURE.SemanticChanges.PrimitiveChange.toComma,
  SHIGURE.SemanticChanges.PrimitiveComparison,
  SHIGURE.SemanticChanges.PrimitiveComparison.ext,
  SHIGURE.SemanticChanges.PrimitiveComparison.comm_iff,
  SHIGURE.SemanticChanges.PrimitiveComparison.toCommaIso,
  SHIGURE.SemanticChanges.PrimitiveComparison.ofCommaIso,
  SHIGURE.SemanticChanges.PrimitiveComparison.ofCommaIso_toCommaIso,
  SHIGURE.SemanticChanges.PrimitiveComparison.toCommaIso_ofCommaIso,
  SHIGURE.SemanticChanges.PrimitiveComparison.commaIsoEquiv,
  SHIGURE.SemanticChanges.PrimitiveChange.toCore,
  SHIGURE.SemanticChanges.PrimitiveComparisonGroupoid,
  SHIGURE.SemanticChanges.PrimitiveComparison.toHom,
  SHIGURE.SemanticChanges.PrimitiveComparison.ofHom,
  SHIGURE.SemanticChanges.PrimitiveComparison.ofHom_toHom,
  SHIGURE.SemanticChanges.PrimitiveComparison.toHom_ofHom,
  SHIGURE.SemanticChanges.PrimitiveComparison.homEquiv,
  SHIGURE.SemanticChanges.PrimitiveComparison.toHom_source,
  SHIGURE.SemanticChanges.PrimitiveComparison.toHom_target,
  SHIGURE.SemanticChanges.PrimitiveComparison.refl,
  SHIGURE.SemanticChanges.PrimitiveComparison.symm,
  SHIGURE.SemanticChanges.PrimitiveComparison.trans,
  SHIGURE.SemanticChanges.PrimitiveComparison.refl_sourceIso,
  SHIGURE.SemanticChanges.PrimitiveComparison.refl_targetIso,
  SHIGURE.SemanticChanges.PrimitiveComparison.symm_sourceIso,
  SHIGURE.SemanticChanges.PrimitiveComparison.symm_targetIso,
  SHIGURE.SemanticChanges.PrimitiveComparison.trans_sourceIso,
  SHIGURE.SemanticChanges.PrimitiveComparison.trans_targetIso,
  SHIGURE.SemanticChanges.primitiveEndpoints,
  SHIGURE.SemanticChanges.PrimitiveChange.ofComma,
  SHIGURE.SemanticChanges.PrimitiveChange.ofComma_toComma,
  SHIGURE.SemanticChanges.PrimitiveChange.toComma_ofComma,
  SHIGURE.SemanticChanges.PrimitiveComparison.ofActualCommaIso,
  SHIGURE.SemanticChanges.primitiveComparisonFunctor,
  SHIGURE.SemanticChanges.primitiveComparisonInverse,
  SHIGURE.SemanticChanges.primitiveComparisonInverse_obj_source,
  SHIGURE.SemanticChanges.primitiveComparisonInverse_obj_target,
  SHIGURE.SemanticChanges.primitiveComparisonInverse_map_source,
  SHIGURE.SemanticChanges.primitiveComparisonInverse_map_target,
  SHIGURE.SemanticChanges.primitiveComparisonUnitComponent,
  SHIGURE.SemanticChanges.primitiveComparisonCounitComponent,
  SHIGURE.SemanticChanges.primitiveComparisonUnitIso,
  SHIGURE.SemanticChanges.primitiveComparisonCounitIso,
  SHIGURE.SemanticChanges.primitiveComparisonEquivalence,
  SHIGURE.SemanticChanges.primitiveComparisonEquivalence_inverse_obj_functor_obj,
  SHIGURE.SemanticChanges.primitiveComparisonEquivalence_functor_obj_inverse_obj,
  SHIGURE.SemanticChanges.primitiveComparisonHom_roundtrip,
  SHIGURE.SemanticChanges.primitiveComparison_roundtrip,
  SHIGURE.SemanticChanges.primitiveComparisonCommaHom_roundtrip,
  SHIGURE.SemanticChanges.PrimitiveGroupoidExamples.fullModel,
  SHIGURE.SemanticChanges.PrimitiveGroupoidExamples.modelMap,
  SHIGURE.SemanticChanges.PrimitiveGroupoidExamples.swap,
  SHIGURE.SemanticChanges.PrimitiveGroupoidExamples.raw_preserves,
  SHIGURE.SemanticChanges.PrimitiveGroupoidExamples.change,
  SHIGURE.SemanticChanges.PrimitiveGroupoidExamples.constantComparison,
  SHIGURE.SemanticChanges.PrimitiveGroupoidExamples.constant_not_injective,
  SHIGURE.SemanticChanges.PrimitiveGroupoidExamples.source_comparison_nonidentity,
  SHIGURE.SemanticChanges.PrimitiveGroupoidExamples.identity_square_fails,
  SHIGURE.SemanticChanges.PrimitiveGroupoidExamples.targetComparison,
  SHIGURE.SemanticChanges.PrimitiveGroupoidExamples.target_comparison_readout,
  SHIGURE.SemanticChanges.PrimitiveEndpointFiber,
  SHIGURE.SemanticChanges.primitiveSourceIdentification,
  SHIGURE.SemanticChanges.primitiveTargetIdentification,
  SHIGURE.SemanticChanges.strictPrimitiveHom,
  SHIGURE.SemanticChanges.strictPrimitiveHom_apply,
  SHIGURE.SemanticChanges.primitiveFiberHom_source,
  SHIGURE.SemanticChanges.primitiveFiberHom_target,
  SHIGURE.SemanticChanges.strictPrimitiveHom_invariant,
  SHIGURE.SemanticChanges.primitiveComparisonOfStrictEq,
  SHIGURE.SemanticChanges.primitiveFiberHomOfStrictEq,
  SHIGURE.SemanticChanges.primitiveFiberHom_unique,
  SHIGURE.SemanticChanges.primitiveFiberHom_recovery,
  SHIGURE.SemanticChanges.primitiveFiberHomOfStrictEq_comparison,
  SHIGURE.SemanticChanges.primitiveFiberHomEquiv,
  SHIGURE.SemanticChanges.primitiveStrictObject,
  SHIGURE.SemanticChanges.strictPrimitiveHom_strictObject,
  SHIGURE.SemanticChanges.primitiveEndpointReadout,
  SHIGURE.SemanticChanges.primitiveEndpointStrictInverse,
  SHIGURE.SemanticChanges.primitiveEndpointUnitIso,
  SHIGURE.SemanticChanges.primitiveEndpointCounitIso,
  SHIGURE.SemanticChanges.primitiveEndpointFiberEquivalence,
  SHIGURE.SemanticChanges.primitiveEndpointFiberEquivalence_apply,
  SHIGURE.SemanticChanges.PrimitiveGroupoidExamples.plainFiber,
  SHIGURE.SemanticChanges.PrimitiveGroupoidExamples.twistedFiber,
  SHIGURE.SemanticChanges.PrimitiveGroupoidExamples.same_primitive_change,
  SHIGURE.SemanticChanges.PrimitiveGroupoidExamples.plainFiber_readout,
  SHIGURE.SemanticChanges.PrimitiveGroupoidExamples.twistedFiber_readout,
  SHIGURE.SemanticChanges.PrimitiveGroupoidExamples.no_plain_twisted_comparison,
  SHIGURE.SemanticChanges.PrimitiveGroupoidExamples.twistedNormalization,
  SHIGURE.SemanticChanges.PrimitiveGroupoidExamples.twistedNormalization_target,
  SHIGURE.SemanticChanges.PrimitiveGroupoidExamples.classified_twisted_value
]

end SHIGURE.AxiomAudit.Part3PrimitiveComparisons

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part3PrimitiveComparisons
