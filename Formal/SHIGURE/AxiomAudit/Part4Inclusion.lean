import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.InclusionBound
import Formal.SHIGURE.Part4.DoubleDescent.InclusionData
import Formal.SHIGURE.Part4.DoubleDescent.InclusionExample
import Formal.SHIGURE.Part4.DoubleDescent.InclusionIntersections
import Formal.SHIGURE.Part4.DoubleDescent.InclusionIso
import Formal.SHIGURE.Part4.DoubleDescent.InclusionMathlib
import Formal.SHIGURE.Part4.DoubleDescent.InclusionNative
import Formal.SHIGURE.Part4.DoubleDescent.InclusionPairs
import Formal.SHIGURE.Part4.DoubleDescent.InclusionPull
import Formal.SHIGURE.Part4.DoubleDescent.InclusionRead
import Formal.SHIGURE.Part4.DoubleDescent.InclusionRecovery
import Formal.SHIGURE.Part4.DoubleDescent.InclusionRestriction

/-! # Kernel audit for descent on inclusion covers in Definition 10.2 -/

namespace SHIGURE.AxiomAudit.Part4Inclusion

/-- The Definition 10.2 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Inclusion.Meets.isGLB,
  SHIGURE.Inclusion.Data,
  SHIGURE.Inclusion.Data.Hom,
  SHIGURE.Inclusion.Data.identity,
  SHIGURE.Inclusion.Data.compose,
  SHIGURE.Inclusion.Data.ext,
  SHIGURE.Inclusion.Data.category,
  SHIGURE.Inclusion.Data.project,
  SHIGURE.Inclusion.Example.restrictGlobal,
  SHIGURE.Inclusion.Example.contrast,
  SHIGURE.Inclusion.Native.meets,
  SHIGURE.Inclusion.Native.originalPairs,
  SHIGURE.Inclusion.Data.isoMk,
  SHIGURE.Inclusion.Data.isIso_iff_isIso_app,
  SHIGURE.Inclusion.Standard,
  SHIGURE.Inclusion.standardData,
  SHIGURE.Inclusion.toMathlibDescentData,
  SHIGURE.Inclusion.toMathlibDescentData_hom,
  SHIGURE.Inclusion.toMathlibDescentData_map,
  SHIGURE.Inclusion.Native.comparison,
  SHIGURE.Inclusion.Native.comparison_project,
  SHIGURE.Inclusion.Native.comparison_carrier,
  SHIGURE.Inclusion.Native.comparison_map_app,
  SHIGURE.Inclusion.Native.comparisonFaithful,
  SHIGURE.Inclusion.Meets,
  SHIGURE.Inclusion.triple,
  SHIGURE.Inclusion.Pairs,
  SHIGURE.Inclusion.Pairs.extend,
  SHIGURE.Inclusion.Data.pairs,
  SHIGURE.Inclusion.pull_id,
  SHIGURE.Inclusion.pull_comp,
  SHIGURE.Inclusion.pull_pull,
  SHIGURE.Inclusion.pull_self,
  SHIGURE.Inclusion.read,
  SHIGURE.Inclusion.comparison,
  SHIGURE.Inclusion.Pairs.extend_pairs,
  SHIGURE.Inclusion.Data.pairs_extend,
  SHIGURE.Inclusion.pairEquiv,
  SHIGURE.Inclusion.pull_map,
  SHIGURE.Inclusion.Data.ofSquares,
  SHIGURE.Inclusion.Fiber,
  SHIGURE.Inclusion.res,
  SHIGURE.Inclusion.res_comp,
  SHIGURE.Inclusion.successive,
  SHIGURE.Inclusion.pull
]

end SHIGURE.AxiomAudit.Part4Inclusion

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Inclusion
