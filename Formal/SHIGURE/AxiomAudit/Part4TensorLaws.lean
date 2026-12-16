import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.TensorLawsBundles
import Formal.SHIGURE.Part4.DoubleDescent.TensorLawsEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.TensorLawsExample
import Formal.SHIGURE.Part4.DoubleDescent.TensorLawsModels
import Formal.SHIGURE.Part4.DoubleDescent.TensorLawsRank
import Formal.SHIGURE.Part4.DoubleDescent.TensorLawsRestriction

/-! # Kernel audit for tensor Laws and rank in Theorem 10.3 -/

namespace SHIGURE.AxiomAudit.Part4TensorLaws

/-- The Theorem 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.TensorLaws.bundles,
  SHIGURE.TensorLaws.localBundles,
  SHIGURE.TensorLaws.bundles_iff,
  SHIGURE.TensorLaws.bundleComparison,
  SHIGURE.TensorLaws.bundleComparison_isEquivalence,
  SHIGURE.TensorLaws.bundleZariski,
  SHIGURE.TensorLaws.localLaws_of_iso,
  SHIGURE.TensorLaws.global_iff,
  SHIGURE.TensorLaws.comparison_isEquivalence,
  SHIGURE.TensorLaws.comparison_map,
  SHIGURE.TensorLaws.zariski_isEquivalence,
  SHIGURE.TensorLaws.zariski_map,
  SHIGURE.TensorLaws.Example.sectionModel,
  SHIGURE.TensorLaws.Example.contrast,
  SHIGURE.TensorLaws.Example.local_contrast,
  SHIGURE.TensorLaws.Example.bundle_contrast,
  SHIGURE.TensorLaws.Example.local_bundle_contrast,
  SHIGURE.TensorLaws.laws,
  SHIGURE.TensorLaws.localLaws,
  SHIGURE.TensorLaws.laws_iff,
  SHIGURE.TensorLaws.comparison,
  SHIGURE.TensorLaws.carrierIsoOfIso,
  SHIGURE.TensorLaws.finiteLocallyFree_iff,
  SHIGURE.TensorLaws.rank_iff,
  SHIGURE.TensorLaws.global_finiteLocallyFree_iff,
  SHIGURE.TensorLaws.global_rank_iff,
  SHIGURE.TensorLaws.restrict,
  SHIGURE.TensorLaws.restrict_map,
  SHIGURE.TensorLaws.restrict_isEquivalence
]

end SHIGURE.AxiomAudit.Part4TensorLaws

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4TensorLaws
