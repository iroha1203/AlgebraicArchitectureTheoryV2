import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainCarrierMaps
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainComparison
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainEntries
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainExamples
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainExtension
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainForwardExamples
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainInclusionNames
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainLaws
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainMaps
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainMembership
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainModelCoherence
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainModelComparison
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainModelPullback
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainModelSelection
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainModelSelectionPullback
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainOrder
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainOrderExamples
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainPullback
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainReconstruction
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainSections
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainSelection
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainSelectionPullback

/-! # Kernel audit for local reconstruction of quasi-coherent domains (Theorem 22.2a) -/

namespace SHIGURE.AxiomAudit.Part7SchemeDomains

open Reconstruction.ModuleSheaf.SchemeDomains

/-- Both admissible and rejected domain tables occur over the same scheme. -/
theorem check_entries :
    (∃ A, tests (AlgebraicGeometry.Spec (CommRingCat.of ℤ)) SHIGURE.TensorDomains.Example.sig A) ∧
    (∃ A, ¬ tests (AlgebraicGeometry.Spec (CommRingCat.of ℤ)) SHIGURE.TensorDomains.Example.sig A) :=
  ⟨⟨_, Reconstruction.ModuleSheaf.SchemeDomains.Example.section_tests.1⟩,
    ⟨_, Reconstruction.ModuleSheaf.SchemeDomains.Example.section_tests.2⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.forgetWitnesses,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.carrierFunctor,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.forwardEquiv_apply,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.forward_id,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.forward_comp,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.modelForwardEquiv,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.modelForwardEquiv_apply,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.nativeUnit,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.nativeComp,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.comparison_unit,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.comparison_comp,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.Entries,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.comparison,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.injection,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.output,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.tests,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.bijective_iff,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.injective_iff,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.tests_iff,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.tests_read,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.comparison_eq,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.injection_eq,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.output_eq,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.Example.section_tests,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.Example.zeroFrames,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.Example.frame_test,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.Example.collapse_test,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.CarrierMap,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.Preserves,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.factor_of_preserves,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.value_of_factor,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.preserves_iff,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.forward_iff,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.forwardEquiv,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.Example.zeroCarrier,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.Example.no_extension,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.Example.forward_test,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.Example.collapse_preserves,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.retained,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.arrow_retained,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.holds_retained_iff,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.conditions,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.conditions_iff,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.conditions_iff_cover,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.Models,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.Realizations,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.modelAssembly,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.modelIso,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.modelReading,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.modelReading_obj,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.modelReading_assembly,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.modelAssembly_reading,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.linear_equiv_on_sort_app,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.linear_equiv_on_domain,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.linear_equiv_on_domain_app,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.map_member,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.map_graph,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.tensor,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.witnesses,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.Member,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.Graph,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.witness_iff,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.member_iff,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.graph_iff,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.domain_iff,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.modelTransport,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.model_transport_hom,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.model_rebase_map_hom,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.model_pullback_obj,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.model_pullback_map_hom,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.model_unit_hom,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.model_comp_hom,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.model_map_unit,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.model_unit_pullback,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.model_associativity,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.realizationRebase,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.realization_rebase_map_hom,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.model_assembly_rebase,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.realizationUnit,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.realization_unit_hom,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.realizationComp,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.realization_comp_hom,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.model_comparison_unit,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.model_comparison_comp,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.laws_pullback,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.realizationPullback,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.conditions_pullback,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.modelPullback,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.modelComparison,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.modelRebase,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.modelUnit,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.modelComp,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.laws_restrict,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.realizationSelect,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.modelSelect,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.modelSelect_squares,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.modelSelect_obj,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.modelSelect_map,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.modelFullyFaithful,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.realizationSelectPullback,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.modelSelectThenPullAssembly,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.modelPullThenSelectAssembly,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.modelSelectPullback,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.modelSelectPullback_assembly,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.AtMember,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.TestsInclusion,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.atMember_iff,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.testsInclusion_iff,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.Example.localModel,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.Example.inclusion_test,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.Example.graph_test,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.Example.oneLaw,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.Example.conditions_test,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.tests_pullback,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.pullback,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.pullback_obj,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.pullback_map,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.pullComparison,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.pullComparison_onSort,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.unit,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.composite,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.transport,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.unit_hom,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.composite_hom,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.transport_hom,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.map_unit,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.unit_pullback,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.associativity,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.Tables,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.assembly,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.fullyFaithful,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.categoryIso,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.reading,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.reading_obj,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.reading_assembly,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.assembly_reading,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.linearEquiv,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.linearEquiv_onSort,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.section_naturality,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.pullSectionInput,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.pullSectionDomain,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.section_input,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.section_domain,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.section_inclusion,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.section_value,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.section_member,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.section_graph,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.restriction,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.restriction_obj,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.restriction_map,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.select,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.select_squares,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.select_assemble,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.select_entries,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.select_obj,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.select_map,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.select_map_on_sort,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.testsInclusion_select_iff,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.restrictionPullback,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.restrictionPullback_hom,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.restrictionPullback_on_sort,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.selectThenPullAssembly,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.pullThenSelectAssembly,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.selectPullback,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.assembly_preimage,
  SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.selectPullback_assembly
]

end SHIGURE.AxiomAudit.Part7SchemeDomains

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part7SchemeDomains
