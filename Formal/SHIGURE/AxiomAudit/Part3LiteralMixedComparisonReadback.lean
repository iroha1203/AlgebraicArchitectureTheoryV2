import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part3.SemanticChanges.FixedModelVariableExtensionality
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedBoolComparisonMaps
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedBoolComparisonReadout
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedComparisonFaithful
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedComparisonFunctor
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedComparisonFunctorExamples
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedEndpointFixedMaps
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedEndpointFunctorExamples
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedEndpointFunctors
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedEndpointIsoReadout
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedEndpointModelMaps
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedMapExtensionality
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedMapSquare
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedSemanticSquare
import Formal.SHIGURE.Part3.SemanticChanges.NamedStructureMapRestriction

/-! # Kernel audit for actual mixed comparison readback and the faithful comparison functor -/

namespace SHIGURE.AxiomAudit.Part3LiteralMixedComparisonReadback

/-- A nonempty namespace checked by the standard dependency command. -/
theorem and_true_eq (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.FixedModel.Hom.ext_variable,
  SHIGURE.SemanticChanges.LiteralMixedBoolComparisonMaps.raw,
  SHIGURE.SemanticChanges.LiteralMixedBoolComparisonMaps.model,
  SHIGURE.SemanticChanges.LiteralMixedBoolComparisonMaps.model_obj,
  SHIGURE.SemanticChanges.LiteralMixedBoolComparisonMaps.carrierFlip,
  SHIGURE.SemanticChanges.LiteralMixedBoolComparisonMaps.carrierFlip_left,
  SHIGURE.SemanticChanges.LiteralMixedBoolComparisonMaps.carrierFlip_right,
  SHIGURE.SemanticChanges.LiteralMixedBoolComparisonMaps.carrierFlip_involutive,
  SHIGURE.SemanticChanges.LiteralMixedBoolComparisonMaps.structureFlip,
  SHIGURE.SemanticChanges.LiteralMixedBoolComparisonMaps.flipHom,
  SHIGURE.SemanticChanges.LiteralMixedBoolComparisonMaps.flipHom_apply,
  SHIGURE.SemanticChanges.LiteralMixedBoolComparisonMaps.comparisonIso,
  SHIGURE.SemanticChanges.LiteralMixedBoolComparisonMaps.read_map_constant,
  SHIGURE.SemanticChanges.LiteralMixedBoolComparisonReadout.source_map_identity,
  SHIGURE.SemanticChanges.LiteralMixedBoolComparisonReadout.target_map_negation,
  SHIGURE.SemanticChanges.LiteralMixedBoolComparisonReadout.raw_not_injective,
  SHIGURE.SemanticChanges.LiteralMixedBoolComparisonReadout.no_identity_target,
  SHIGURE.SemanticChanges.LiteralMixed.comparisonFunctor_map_injective,
  SHIGURE.SemanticChanges.LiteralMixed.comparisonFunctorFaithful,
  SHIGURE.SemanticChanges.LiteralMixed.comparisonFunctor_map_eq_iff,
  SHIGURE.SemanticChanges.LiteralMixed.comparisonCommaObject,
  SHIGURE.SemanticChanges.LiteralMixed.comparisonCommaObject_left,
  SHIGURE.SemanticChanges.LiteralMixed.comparisonCommaObject_right,
  SHIGURE.SemanticChanges.LiteralMixed.comparisonCommaObject_hom,
  SHIGURE.SemanticChanges.LiteralMixed.comparisonFunctor,
  SHIGURE.SemanticChanges.LiteralMixed.comparisonFunctor_obj,
  SHIGURE.SemanticChanges.LiteralMixed.comparisonFunctor_map_left,
  SHIGURE.SemanticChanges.LiteralMixed.comparisonFunctor_map_right,
  SHIGURE.SemanticChanges.LiteralMixedComparisonFunctorExamples.actualComparison,
  SHIGURE.SemanticChanges.LiteralMixedComparisonFunctorExamples.actualComparison_left,
  SHIGURE.SemanticChanges.LiteralMixedComparisonFunctorExamples.actualComparison_right,
  SHIGURE.SemanticChanges.LiteralMixedComparisonFunctorExamples.actualComparison_source,
  SHIGURE.SemanticChanges.LiteralMixedComparisonFunctorExamples.actualComparison_target,
  SHIGURE.SemanticChanges.LiteralMixedComparisonFunctorExamples.actualComparison_square,
  SHIGURE.SemanticChanges.LiteralMixedComparisonFunctorExamples.actualComparisonIso,
  SHIGURE.SemanticChanges.LiteralMixedComparisonFunctorExamples.actualComparisonIso_hom,
  SHIGURE.SemanticChanges.LiteralMixedComparisonFunctorExamples.actualComparison_lift_unique,
  SHIGURE.SemanticChanges.LiteralMixed.leftModelMap_fixes,
  SHIGURE.SemanticChanges.LiteralMixed.rightModelMap_fixes,
  SHIGURE.SemanticChanges.LiteralMixed.readSourceMap,
  SHIGURE.SemanticChanges.LiteralMixed.readTargetMap,
  SHIGURE.SemanticChanges.LiteralMixed.readSourceMap_modelHom,
  SHIGURE.SemanticChanges.LiteralMixed.readTargetMap_modelHom,
  SHIGURE.SemanticChanges.LiteralMixed.readSourceMap_apply,
  SHIGURE.SemanticChanges.LiteralMixed.readTargetMap_apply,
  SHIGURE.SemanticChanges.LiteralMixedEndpointFunctorExamples.source_iso_hom_identity,
  SHIGURE.SemanticChanges.LiteralMixedEndpointFunctorExamples.source_iso_inv_identity,
  SHIGURE.SemanticChanges.LiteralMixedEndpointFunctorExamples.target_iso_hom_negation,
  SHIGURE.SemanticChanges.LiteralMixedEndpointFunctorExamples.target_iso_inv_negation,
  SHIGURE.SemanticChanges.LiteralMixedEndpointFunctorExamples.target_iso_false_to_true,
  SHIGURE.SemanticChanges.LiteralMixedEndpointFunctorExamples.source_functor_comparison_roundtrip,
  SHIGURE.SemanticChanges.LiteralMixedEndpointFunctorExamples.target_functor_comparison_roundtrip,
  SHIGURE.SemanticChanges.LiteralMixedEndpointFunctorExamples.source_iso_hom_inv_id,
  SHIGURE.SemanticChanges.LiteralMixedEndpointFunctorExamples.target_iso_hom_inv_id,
  SHIGURE.SemanticChanges.LiteralMixedEndpointFunctorExamples.partial_source_functor_obj,
  SHIGURE.SemanticChanges.LiteralMixedEndpointFunctorExamples.partial_target_functor_obj,
  SHIGURE.SemanticChanges.LiteralMixedEndpointFunctorExamples.partial_source_functor_map_id,
  SHIGURE.SemanticChanges.LiteralMixedEndpointFunctorExamples.partial_target_functor_map_id,
  SHIGURE.SemanticChanges.LiteralMixed.readSourceMap_id,
  SHIGURE.SemanticChanges.LiteralMixed.readTargetMap_id,
  SHIGURE.SemanticChanges.LiteralMixed.readSourceMap_comp,
  SHIGURE.SemanticChanges.LiteralMixed.readTargetMap_comp,
  SHIGURE.SemanticChanges.LiteralMixed.readSourceFunctor,
  SHIGURE.SemanticChanges.LiteralMixed.readTargetFunctor,
  SHIGURE.SemanticChanges.LiteralMixed.readSourceFunctor_obj,
  SHIGURE.SemanticChanges.LiteralMixed.readTargetFunctor_obj,
  SHIGURE.SemanticChanges.LiteralMixed.readSourceFunctor_map,
  SHIGURE.SemanticChanges.LiteralMixed.readTargetFunctor_map,
  SHIGURE.SemanticChanges.LiteralMixed.readSourceIso,
  SHIGURE.SemanticChanges.LiteralMixed.readTargetIso,
  SHIGURE.SemanticChanges.LiteralMixed.readSourceIso_hom,
  SHIGURE.SemanticChanges.LiteralMixed.readSourceIso_inv,
  SHIGURE.SemanticChanges.LiteralMixed.readTargetIso_hom,
  SHIGURE.SemanticChanges.LiteralMixed.readTargetIso_inv,
  SHIGURE.SemanticChanges.LiteralMixed.readSourceIso_hom_apply,
  SHIGURE.SemanticChanges.LiteralMixed.readSourceIso_inv_apply,
  SHIGURE.SemanticChanges.LiteralMixed.readTargetIso_hom_apply,
  SHIGURE.SemanticChanges.LiteralMixed.readTargetIso_inv_apply,
  SHIGURE.SemanticChanges.LiteralMixed.readSourceIso_refl,
  SHIGURE.SemanticChanges.LiteralMixed.readTargetIso_refl,
  SHIGURE.SemanticChanges.LiteralMixed.readSourceIso_symm,
  SHIGURE.SemanticChanges.LiteralMixed.readTargetIso_symm,
  SHIGURE.SemanticChanges.LiteralMixed.readSourceIso_trans,
  SHIGURE.SemanticChanges.LiteralMixed.readTargetIso_trans,
  SHIGURE.SemanticChanges.LiteralMixed.leftModelMap,
  SHIGURE.SemanticChanges.LiteralMixed.rightModelMap,
  SHIGURE.SemanticChanges.LiteralMixed.leftModelMap_apply,
  SHIGURE.SemanticChanges.LiteralMixed.rightModelMap_apply,
  SHIGURE.SemanticChanges.LiteralMixed.leftModelMap_id,
  SHIGURE.SemanticChanges.LiteralMixed.rightModelMap_id,
  SHIGURE.SemanticChanges.LiteralMixed.leftModelMap_comp,
  SHIGURE.SemanticChanges.LiteralMixed.rightModelMap_comp,
  SHIGURE.SemanticChanges.LiteralMixed.mixedMap_ext,
  SHIGURE.SemanticChanges.LiteralMixed.readVariableMaps_comm,
  SHIGURE.SemanticChanges.LiteralMixed.comparisonStateHom,
  SHIGURE.SemanticChanges.LiteralMixed.comparisonStateHom_eq,
  SHIGURE.SemanticChanges.LiteralMixed.comparisonStateHom_apply,
  SHIGURE.SemanticChanges.LiteralMixed.comparisonStateHom_square,
  SHIGURE.SignatureNames.restrictStructureMap,
  SHIGURE.SignatureNames.restrictStructureMap_apply,
  SHIGURE.SignatureNames.restrictStructureMap_id,
  SHIGURE.SignatureNames.restrictStructureMap_comp
]

end SHIGURE.AxiomAudit.Part3LiteralMixedComparisonReadback

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part3LiteralMixedComparisonReadback
