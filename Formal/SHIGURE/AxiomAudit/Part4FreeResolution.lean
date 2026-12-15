import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.HomologicalFoundations.FreeExamples
import Formal.SHIGURE.Part4.HomologicalFoundations.FreeResolution
import Formal.SHIGURE.Part4.HomologicalFoundations.LiftDifference
import Formal.SHIGURE.Part4.HomologicalFoundations.TorComparison
import Formal.SHIGURE.Part4.HomologicalFoundations.TorModel

/-! # Kernel audit for Appendix C.3 free resolutions and Tor comparison -/

namespace SHIGURE.AxiomAudit.Part4FreeResolution

/-- The C.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.DerivedTensor.generator_zero_relation,
  SHIGURE.DerivedTensor.cover_not_injective,
  SHIGURE.DerivedTensor.generator_zero_boundary,
  SHIGURE.DerivedTensor.cover,
  SHIGURE.DerivedTensor.cover_generator,
  SHIGURE.DerivedTensor.cover_epi,
  SHIGURE.DerivedTensor.next,
  SHIGURE.DerivedTensor.next_comp,
  SHIGURE.DerivedTensor.exact_next,
  SHIGURE.DerivedTensor.freeChain,
  SHIGURE.DerivedTensor.freeChain_d,
  SHIGURE.DerivedTensor.freeChain_exact,
  SHIGURE.DerivedTensor.freeChain_free,
  SHIGURE.DerivedTensor.resolution,
  SHIGURE.DerivedTensor.SplitResolution.free_resolution,
  SHIGURE.DerivedTensor.SplitResolution.comparison_lifts,
  SHIGURE.DerivedTensor.SplitResolution.difference_not_mem_range,
  SHIGURE.DerivedTensor.SplitResolution.comparison_homotopy,
  SHIGURE.DerivedTensor.lift_independent,
  SHIGURE.DerivedTensor.comparison,
  SHIGURE.DerivedTensor.modelEquiv,
  SHIGURE.DerivedTensor.modelEquiv_torIso,
  SHIGURE.DerivedTensor.freeModelEquiv,
  SHIGURE.DerivedTensor.tensor,
  SHIGURE.DerivedTensor.model,
  SHIGURE.DerivedTensor.modelMap,
  SHIGURE.DerivedTensor.tor,
  SHIGURE.DerivedTensor.torIso,
  SHIGURE.DerivedTensor.torIso_natural,
  SHIGURE.DerivedTensor.modelMap_f,
  SHIGURE.DerivedTensor.modelMap_comp,
  SHIGURE.DerivedTensor.modelMap_zero,
  SHIGURE.DerivedTensor.torIso_first
]

end SHIGURE.AxiomAudit.Part4FreeResolution

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4FreeResolution
