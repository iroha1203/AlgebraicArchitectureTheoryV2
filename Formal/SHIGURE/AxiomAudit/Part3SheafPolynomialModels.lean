import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialQuadraticExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialHomDescent
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialPseudofunctor
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.FreeSheafLinearMatrices

/-! # Independent polynomial sheaf models, all arrows and native pullback coherence -/

namespace SHIGURE.AxiomAudit.Part3SheafPolynomialModels

/-- Kernel-checked anchor for independent polynomial models and all their arrows. -/
theorem audit_anchor (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.PolynomialRealizations.polynomialInputModule,
  SHIGURE.PolynomialRealizations.polynomialInputPointEquiv,
  SHIGURE.PolynomialRealizations.polynomialInputPointEquiv_apply,
  SHIGURE.PolynomialRealizations.polynomialInputPointEquiv_map,
  SHIGURE.PolynomialRealizations.polynomialInputPointEquiv_pullback,
  SHIGURE.PolynomialRealizations.polynomialInputPointEquiv_baseChange,
  SHIGURE.PolynomialRealizations.polynomialInputModuleMap_comp,
  SHIGURE.PolynomialRealizations.polynomialInputModule_finiteLocallyFree,
  SHIGURE.PolynomialRealizations.SheafPolynomialStructure,
  SHIGURE.PolynomialRealizations.SheafPolynomialDegreeBounds,
  SHIGURE.PolynomialRealizations.SheafPolynomialModel,
  SHIGURE.PolynomialRealizations.SheafPolynomialCarrierMaps,
  SHIGURE.PolynomialRealizations.SheafPolynomialPreserves,
  SHIGURE.PolynomialRealizations.SheafPolynomialChange,
  SHIGURE.PolynomialRealizations.SheafPolynomialHom,
  SHIGURE.PolynomialRealizations.sheafPolynomialCarrier,
  SHIGURE.PolynomialRealizations.sheafPolynomialEvaluation,
  SHIGURE.PolynomialRealizations.sheafPolynomialModelPullback,
  SHIGURE.PolynomialRealizations.sheafPolynomialModelPullbackId,
  SHIGURE.PolynomialRealizations.sheafPolynomialModelPullbackComp,
  SHIGURE.PolynomialRealizations.sheafPolynomialModelsPseudofunctor,
  SHIGURE.PolynomialRealizations.SheafPolynomialStructure.toStructure,
  SHIGURE.PolynomialRealizations.SheafPolynomialStructure.HasDegreeBounds,
  SHIGURE.PolynomialRealizations.SheafPolynomialStructure.pullback,
  SHIGURE.PolynomialRealizations.SheafPolynomialStructure.pullback_total,
  SHIGURE.PolynomialRealizations.SheafPolynomialStructure.pullback_quantity,
  SHIGURE.PolynomialRealizations.SheafPolynomialStructure.equation_holds_of_fppf,
  SHIGURE.PolynomialRealizations.SheafPolynomialStructure.equation_holds_iff_fppf,
  SHIGURE.PolynomialRealizations.SheafPolynomialModel.toModel,
  SHIGURE.PolynomialRealizations.SheafPolynomialModel.pullback,
  SHIGURE.PolynomialRealizations.SheafPolynomialModel.pullbackTestModelIso,
  SHIGURE.PolynomialRealizations.SheafPolynomialModel.pullbackIdIso,
  SHIGURE.PolynomialRealizations.SheafPolynomialModel.pullbackCompIso,
  SHIGURE.PolynomialRealizations.SheafPolynomialHom.id,
  SHIGURE.PolynomialRealizations.SheafPolynomialHom.comp,
  SHIGURE.PolynomialRealizations.SheafPolynomialHom.toNativeModelHom,
  SHIGURE.PolynomialRealizations.SheafPolynomialHom.toNativeModelHom_comp,
  SHIGURE.PolynomialRealizations.SheafPolynomialHom.identityChangeEquiv,
  SHIGURE.PolynomialRealizations.SheafPolynomialHom.pullback,
  SHIGURE.PolynomialRealizations.SheafPolynomialHom.total_naturalMap_square,
  SHIGURE.PolynomialRealizations.SheafPolynomialHom.quantity_naturalMap_square,
  SHIGURE.PolynomialRealizations.SheafPolynomialHom.ofPrimitiveSquares,
  SHIGURE.PolynomialRealizations.SheafPolynomialHom.ofPrimitiveSquares_roundtrip,
  SHIGURE.PolynomialRealizations.SheafPolynomialHom.ofFppfLocal,
  SHIGURE.PolynomialRealizations.SheafPolynomialHom.ext_of_fppf,
  SHIGURE.PolynomialRealizations.SheafPolynomialHom.existsUnique_of_fppf,
  SHIGURE.PolynomialRealizations.SheafPolynomialHom.isoOfCarrierIso,
  SHIGURE.PolynomialRealizations.SheafNaturalMap.pullback,
  SHIGURE.PolynomialRealizations.SheafNaturalMap.ofModuleHom_pullback,
  SHIGURE.PolynomialRealizations.SheafNaturalMap.comp_pullback,
  SHIGURE.PolynomialRealizations.SheafNaturalMap.pullback_id_app,
  SHIGURE.PolynomialRealizations.SheafNaturalMap.pullback_comp_app,
  SHIGURE.PolynomialRealizations.SheafNaturalMap.ext_affine_base_tests,
  SHIGURE.PolynomialRealizations.symmetricCoefficientSheafNaturalEquiv_pullback,
  SHIGURE.PolynomialRealizations.symmetricCoefficientSectionNaturalMap_precomp,
  SHIGURE.PolynomialRealizations.symmetricCoefficientSectionNaturalMap_linearTransport,
  SHIGURE.PolynomialRealizations.HasSheafDegreeLE.pullback,
  SHIGURE.PolynomialRealizations.HasSheafDegreeLE.linearTransport,
  SHIGURE.PolynomialRealizations.freeSheafLinearMapMatrixEquiv,
  SHIGURE.PolynomialRealizations.freeSheafLinearMapMatrix_left_inv,
  SHIGURE.PolynomialRealizations.freeSheafLinearMapMatrix_right_inv,
  SHIGURE.PolynomialRealizations.freeSheafLinearMapMatrix_section,
  SHIGURE.PolynomialRealizations.freeSheafLinearMapMatrix_comp,
  SHIGURE.PolynomialRealizations.freeSheafLinearMapMatrix_automorphism,
  SHIGURE.PolynomialRealizations.SheafPolynomialBasicExamples.collapseChange,
  SHIGURE.PolynomialRealizations.SheafPolynomialBasicExamples.collapseChange_not_injective,
  SHIGURE.PolynomialRealizations.SheafPolynomialBasicExamples.falseLaw_not_holds,
  SHIGURE.PolynomialRealizations.SheafPolynomialBasicExamples.rectangularChange_fixed,
  SHIGURE.PolynomialRealizations.SheafPolynomialBasicExamples.rectangularChange_not_injective,
  SHIGURE.PolynomialRealizations.SheafPolynomialQuadraticExamples.square_affine,
  SHIGURE.PolynomialRealizations.SheafPolynomialQuadraticExamples.square_generic,
  SHIGURE.PolynomialRealizations.SheafPolynomialQuadraticExamples.square_hasDegreeLE_two,
  SHIGURE.PolynomialRealizations.SheafPolynomialQuadraticExamples.square_not_hasDegreeLE_one,
  SHIGURE.PolynomialRealizations.SheafPolynomialQuadraticExamples.quadraticStructure_laws,
  SHIGURE.PolynomialRealizations.SheafPolynomialQuadraticExamples.quadraticModel,
  SHIGURE.PolynomialRealizations.SheafPolynomialQuadraticExamples.collapseChange,
  SHIGURE.PolynomialRealizations.SheafPolynomialQuadraticExamples.collapseChange_not_injective
]

end SHIGURE.AxiomAudit.Part3SheafPolynomialModels

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part3SheafPolynomialModels
