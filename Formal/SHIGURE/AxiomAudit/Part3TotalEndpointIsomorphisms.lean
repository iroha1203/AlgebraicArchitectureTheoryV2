import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part3.SemanticChanges.SetTotalIsoExamples
import Formal.SHIGURE.Part3.SemanticChanges.SetTotalIsoReadout
import Formal.SHIGURE.Part3.SemanticChanges.TotalEndpointCartesian
import Formal.SHIGURE.Part3.SemanticChanges.TotalEndpointInverse
import Formal.SHIGURE.Part3.SemanticChanges.TotalEndpointIsomorphisms
import Formal.SHIGURE.Part3.SemanticChanges.TotalEndpointRecoveredInverse
import Formal.SHIGURE.Part3.SemanticChanges.TotalEndpointRecovery
import Formal.SHIGURE.Part3.SemanticChanges.SetTotalIsoReadoutExamples

/-! # Kernel audit for all total endpoint isomorphisms and explicit inverse states -/

namespace SHIGURE.AxiomAudit.Part3TotalEndpointIsomorphisms

/-- A namespace checked by the standard dependency command. -/
theorem and_true_eq (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.SemanticChanges.SetTotalIsoExamples.booleanTheory,
  SHIGURE.SemanticChanges.SetTotalIsoExamples.booleanModel,
  SHIGURE.SemanticChanges.SetTotalIsoExamples.booleanTotal,
  SHIGURE.SemanticChanges.SetTotalIsoExamples.swapInterpretation,
  SHIGURE.SemanticChanges.SetTotalIsoExamples.theorySwap,
  SHIGURE.SemanticChanges.SetTotalIsoExamples.theorySwap_nonidentity,
  SHIGURE.SemanticChanges.SetTotalIsoExamples.rawChange,
  SHIGURE.SemanticChanges.SetTotalIsoExamples.carrierHom,
  SHIGURE.SemanticChanges.SetTotalIsoExamples.stateIso,
  SHIGURE.SemanticChanges.SetTotalIsoExamples.endpointData,
  SHIGURE.SemanticChanges.SetTotalIsoExamples.positiveIso,
  SHIGURE.SemanticChanges.SetTotalIsoExamples.positiveIso_base,
  SHIGURE.SemanticChanges.SetTotalIsoExamples.positiveIso_state,
  SHIGURE.SemanticChanges.SetTotalIsoExamples.carrierNegation,
  SHIGURE.SemanticChanges.SetTotalIsoExamples.positiveIso_not_point,
  SHIGURE.SemanticChanges.SetTotalIsoExamples.collapse,
  SHIGURE.SemanticChanges.SetTotalIsoExamples.collapse_base,
  SHIGURE.SemanticChanges.SetTotalIsoExamples.probe,
  SHIGURE.SemanticChanges.SetTotalIsoExamples.collapse_not_isIso,
  SHIGURE.SemanticChanges.totalModelEndpointIsoEquiv,
  SHIGURE.SemanticChanges.totalModelComponentDataEquiv,
  SHIGURE.SemanticChanges.totalModelComponentIsoEquiv,
  SHIGURE.SemanticChanges.totalModelComponentIsoEquiv_symm,
  SHIGURE.SemanticChanges.totalModel_isIso_iff,
  SHIGURE.SemanticChanges.SetTotalIsoReadout.emptyCarrierModel,
  SHIGURE.SemanticChanges.SetTotalIsoReadout.emptyCarrierTotal,
  SHIGURE.SemanticChanges.SetTotalIsoReadout.emptyCarrierStateIso,
  SHIGURE.SemanticChanges.SetTotalIsoReadout.emptyCarrierData,
  SHIGURE.SemanticChanges.SetTotalIsoReadout.emptyCarrierTotalIso,
  SHIGURE.SemanticChanges.SetTotalIsoReadout.emptyCarrierTotalIso_base,
  SHIGURE.SemanticChanges.SetTotalIsoReadout.emptySortTotal,
  SHIGURE.SemanticChanges.SetTotalIsoReadout.emptySortStateIso,
  SHIGURE.SemanticChanges.SetTotalIsoReadout.emptySortData,
  SHIGURE.SemanticChanges.SetTotalIsoReadout.emptySortTotalIso,
  SHIGURE.SemanticChanges.SetTotalIsoReadout.positiveIso_roundtrip,
  SHIGURE.SemanticChanges.SetTotalIsoReadout.positiveIso_component_readout,
  SHIGURE.SemanticChanges.SetTotalIsoReadout.collapse_state_not_isIso,
  SHIGURE.SemanticChanges.SetTotalIsoReadout.emptyCarrier_roundtrip,
  SHIGURE.SemanticChanges.SetTotalIsoReadout.emptySort_roundtrip,
  SHIGURE.SemanticChanges.totalCartesianIso,
  SHIGURE.SemanticChanges.totalCartesianIso_hom,
  SHIGURE.SemanticChanges.totalCartesianIso_baseIso,
  SHIGURE.SemanticChanges.totalCartesianIso_inv_base,
  SHIGURE.SemanticChanges.TotalEndpointIso.toIso,
  SHIGURE.SemanticChanges.TotalEndpointIso.toIso_hom,
  SHIGURE.SemanticChanges.TotalEndpointIso.toIso_hom_base,
  SHIGURE.SemanticChanges.TotalEndpointIso.toIso_hom_state,
  SHIGURE.SemanticChanges.TotalEndpointIso.toIso_inv,
  SHIGURE.SemanticChanges.TotalEndpointIso.toIso_baseIso,
  SHIGURE.SemanticChanges.TotalEndpointIso.toIso_inv_base,
  SHIGURE.SemanticChanges.roundTripIso,
  SHIGURE.SemanticChanges.roundTripIso_hom_app,
  SHIGURE.SemanticChanges.roundTripIso_inv_app,
  SHIGURE.SemanticChanges.totalCartesianIso_inv_eq,
  SHIGURE.SemanticChanges.totalCartesianIso_inv_state,
  SHIGURE.SemanticChanges.TotalEndpointIso.toIso_inv_eq,
  SHIGURE.SemanticChanges.TotalEndpointIso.toIso_inv_state,
  SHIGURE.SemanticChanges.TotalEndpointIso,
  SHIGURE.SemanticChanges.TotalEndpointIso.toHom,
  SHIGURE.SemanticChanges.TotalEndpointIso.toHom_base,
  SHIGURE.SemanticChanges.TotalEndpointIso.toHom_state,
  SHIGURE.SemanticChanges.TotalEndpointIso.ofIso_stateIso_inv,
  SHIGURE.SemanticChanges.total_hom_factorization,
  SHIGURE.SemanticChanges.TotalEndpointIso.ofIso,
  SHIGURE.SemanticChanges.TotalEndpointIso.ofIso_theoryIso,
  SHIGURE.SemanticChanges.TotalEndpointIso.ofIso_theoryIso_hom,
  SHIGURE.SemanticChanges.TotalEndpointIso.ofIso_theoryIso_inv,
  SHIGURE.SemanticChanges.TotalEndpointIso.ofIso_stateIso_hom,
  SHIGURE.SemanticChanges.TotalEndpointIso.toHom_injective,
  SHIGURE.SemanticChanges.TotalEndpointIso.toIso_ofIso,
  SHIGURE.SemanticChanges.TotalEndpointIso.ofIso_toIso,
  SHIGURE.SemanticChanges.totalEndpointIsoEquiv,
  SHIGURE.SemanticChanges.total_isIso_iff
]

end SHIGURE.AxiomAudit.Part3TotalEndpointIsomorphisms

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part3TotalEndpointIsomorphisms
