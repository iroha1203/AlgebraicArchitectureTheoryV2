import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.FiniteCopyCarrier
import Formal.SHIGURE.Part4.DoubleDescent.FiniteCopyCommon
import Formal.SHIGURE.Part4.DoubleDescent.FiniteCopyComparison
import Formal.SHIGURE.Part4.DoubleDescent.FiniteCopyExample
import Formal.SHIGURE.Part4.DoubleDescent.FiniteCopyFrames
import Formal.SHIGURE.Part4.DoubleDescent.FiniteCopyRestriction
import Formal.SHIGURE.Part4.DoubleDescent.FiniteCopySimultaneous
import Formal.SHIGURE.Part4.DoubleDescent.FiniteCopySplit
import Formal.SHIGURE.Part4.DoubleDescent.FiniteCopyTable

/-! # Kernel audit for simultaneously splitting finite copies in Section 10.1 -/

namespace SHIGURE.AxiomAudit.Part4FiniteCopy

/-- The Section 10.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.FiniteCopy.modelAt_finite,
  SHIGURE.FiniteCopy.common,
  SHIGURE.FiniteCopy.chart,
  SHIGURE.FiniteCopy.comparison_iff,
  SHIGURE.FiniteCopy.comparison,
  SHIGURE.FiniteCopy.comparison_map,
  SHIGURE.FiniteCopy.isEquivalence,
  SHIGURE.FiniteCopy.Example.free,
  SHIGURE.FiniteCopy.Example.model,
  SHIGURE.FiniteCopy.Example.contrast,
  SHIGURE.FiniteCopy.subcover,
  SHIGURE.FiniteCopy.frames,
  SHIGURE.FiniteCopy.frames_finite,
  SHIGURE.FiniteCopy.restrict,
  SHIGURE.FiniteCopy.of_iso,
  SHIGURE.FiniteCopy.bind,
  SHIGURE.FiniteCopy.of_frames,
  SHIGURE.FiniteCopy.simultaneous,
  SHIGURE.FiniteCopy.split_iff,
  SHIGURE.FiniteCopy.copying_of_pieces,
  SHIGURE.FiniteCopy.split,
  SHIGURE.FiniteCopy.copying,
  SHIGURE.FiniteCopy.constant,
  SHIGURE.FiniteCopy.finite_at,
  SHIGURE.FiniteCopy.fixed_cover
]

end SHIGURE.AxiomAudit.Part4FiniteCopy

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4FiniteCopy
