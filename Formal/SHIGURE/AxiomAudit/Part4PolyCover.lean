import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.PolyCoverArithmetic
import Formal.SHIGURE.Part4.DoubleDescent.PolyCoverArithmeticExample
import Formal.SHIGURE.Part4.DoubleDescent.PolyCoverChartLaws
import Formal.SHIGURE.Part4.DoubleDescent.PolyCoverComparison
import Formal.SHIGURE.Part4.DoubleDescent.PolyCoverExample
import Formal.SHIGURE.Part4.DoubleDescent.PolyCoverGluing
import Formal.SHIGURE.Part4.DoubleDescent.PolyCoverInverses
import Formal.SHIGURE.Part4.DoubleDescent.PolyCoverPrimitives
import Formal.SHIGURE.Part4.DoubleDescent.PolyCoverRecoveryExample
import Formal.SHIGURE.Part4.DoubleDescent.PolyCoverZariski

/-! # Kernel audit for bounded polynomial descent in Theorem 10.3 -/

namespace SHIGURE.AxiomAudit.Part4PolyCover

/-- The Theorem 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.PolyCover.localLaws,
  SHIGURE.PolyCover.arithmetic_iff,
  SHIGURE.PolyCover.global_iff,
  SHIGURE.PolyCover.arithmetic,
  SHIGURE.PolyCover.arithmeticIsEquivalence,
  SHIGURE.PolyCover.Example.local_contrast,
  SHIGURE.PolyCover.Example.recovered_iff,
  SHIGURE.PolyCover.patch,
  SHIGURE.PolyCover.global_iff_coeff_zero,
  SHIGURE.PolyCover.models,
  SHIGURE.PolyCover.Data,
  SHIGURE.PolyCover.comparison,
  SHIGURE.PolyCover.comparisonIsEquivalence,
  SHIGURE.PolyCover.zariski_isEquivalence,
  SHIGURE.PolyCover.comparison_app,
  SHIGURE.PolyCover.homEquiv,
  SHIGURE.PolyCover.preimage_app,
  SHIGURE.PolyCover.Example.framedPair,
  SHIGURE.PolyCover.Example.collapse,
  SHIGURE.PolyCover.Example.collapse_readout,
  SHIGURE.PolyCover.Example.contrast,
  SHIGURE.PolyCover.Example.solution,
  SHIGURE.PolyCover.global,
  SHIGURE.PolyCover.effective,
  SHIGURE.PolyCover.effective_onSort,
  SHIGURE.PolyCover.globalMap,
  SHIGURE.PolyCover.globalMap_square,
  SHIGURE.PolyCover.globalMap_app,
  SHIGURE.PolyCover.globalMap_isIso_iff,
  SHIGURE.PolyCover.inverse_square,
  SHIGURE.PolyCover.global_rank,
  SHIGURE.PolyCover.global_total,
  SHIGURE.PolyCover.global_quantity,
  SHIGURE.PolyCover.chartIso,
  SHIGURE.PolyCover.effective_total,
  SHIGURE.PolyCover.effective_quantity,
  SHIGURE.PolyCover.pulledFrame,
  SHIGURE.PolyCover.frameIso,
  SHIGURE.PolyCover.frameIso_onSort,
  SHIGURE.PolyCover.frameIso_recovers,
  SHIGURE.PolyCover.Example.recoveredCollapse_readout,
  SHIGURE.PolyCover.Example.recoveredCollapse_not_isIso,
  SHIGURE.PolyCover.Example.no_one_sided_collapse,
  SHIGURE.PolyCover.zariski_iff,
  SHIGURE.PolyCover.zariskiEquivalence,
  SHIGURE.PolyCover.zariski_map
]

end SHIGURE.AxiomAudit.Part4PolyCover

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4PolyCover
