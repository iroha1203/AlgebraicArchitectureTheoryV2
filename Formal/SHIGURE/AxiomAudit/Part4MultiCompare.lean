import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCompareClasses
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCompareQuotient
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCompareSet
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCompareTest
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiDirectionCorrections
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiDirectionPair
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiDirectionPoint
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiDirectionTriple
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiDual

/-! # Kernel audit for the presentation comparisons of Theorem 12.16 -/

namespace SHIGURE.AxiomAudit.Part4MultiCompare

/-- The Theorem 12.16 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Mixed.Based.same,
  SHIGURE.Mixed.compare_mixed,
  SHIGURE.Mixed.compare_residual,
  SHIGURE.Mixed.compareQuotient,
  SHIGURE.Mixed.compare_final,
  SHIGURE.Mixed.compare_set,
  SHIGURE.Mixed.compare_ambiguity,
  SHIGURE.Mixed.Test.PairPoint.redundant,
  SHIGURE.Mixed.Test.PairPoint.still_nonzero,
  SHIGURE.Mixed.match_lower,
  SHIGURE.Mixed.matchCorrections,
  SHIGURE.Mixed.match_point,
  SHIGURE.Mixed.binary_at,
  SHIGURE.Mixed.binary_same,
  SHIGURE.Mixed.direction,
  SHIGURE.Mixed.direction_apply,
  SHIGURE.Mixed.direction_eval,
  SHIGURE.Mixed.direction_base,
  SHIGURE.Mixed.direction_unique,
  SHIGURE.Mixed.lower_at,
  SHIGURE.Mixed.lower_fiber,
  SHIGURE.Mixed.firstAxis,
  SHIGURE.Mixed.dualAt,
  SHIGURE.Mixed.dual_eval,
  SHIGURE.Mixed.dual_iff
]

end SHIGURE.AxiomAudit.Part4MultiCompare

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4MultiCompare
