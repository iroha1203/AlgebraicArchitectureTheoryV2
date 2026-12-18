import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCharTwo
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCubic
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCubicObstruction
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCubicPairs
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCubicRing
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCubicSolution
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCubicTangent
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCubicTriple
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiDiscrete

/-! # Kernel audit for the comparisons of Example 12.17 -/

namespace SHIGURE.AxiomAudit.Part4MultiCubic

/-- The Example 12.17 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Mixed.CharTwo.pair,
  SHIGURE.Mixed.CharTwo.vanishing,
  SHIGURE.Mixed.CharTwo.contrast,
  SHIGURE.Mixed.Cubic.law,
  SHIGURE.Mixed.Cubic.origin,
  SHIGURE.Mixed.Cubic.axes,
  SHIGURE.Mixed.Cubic.discrete,
  SHIGURE.Mixed.Cubic.simultaneous,
  SHIGURE.Mixed.Cubic.pairs_zero,
  SHIGURE.Mixed.Cubic.contrast,
  SHIGURE.Mixed.Cubic.pair,
  SHIGURE.Mixed.Cubic.pair_solution,
  SHIGURE.Mixed.Cubic.equation,
  SHIGURE.Mixed.Cubic.Coordinate,
  SHIGURE.Mixed.Cubic.presentation,
  SHIGURE.Mixed.Cubic.eval_law,
  SHIGURE.Mixed.Cubic.point,
  SHIGURE.Mixed.Cubic.point_apply,
  SHIGURE.Mixed.Cubic.solution,
  SHIGURE.Mixed.Cubic.impossible,
  SHIGURE.Mixed.Cubic.originAlgebra,
  SHIGURE.Mixed.Cubic.originTower,
  SHIGURE.Mixed.Cubic.at_zero,
  SHIGURE.Mixed.Cubic.tangent,
  SHIGURE.Mixed.Cubic.vector,
  SHIGURE.Mixed.Cubic.adjusted,
  SHIGURE.Mixed.Cubic.fourth,
  SHIGURE.Mixed.Cubic.product,
  SHIGURE.Mixed.Cubic.failure,
  SHIGURE.Mixed.Cubic.law_discrete,
  SHIGURE.Mixed.Cubic.law_simultaneous_iff,
  SHIGURE.Mixed.Cubic.exists_simultaneous_iff,
  SHIGURE.Mixed.Cubic.not_exists_simultaneous_int,
  SHIGURE.Mixed.Cubic.not_exists_simultaneous_real,
  SHIGURE.Mixed.Cubic.not_exists_simultaneous_zmod_three,
  SHIGURE.Mixed.Cubic.exists_simultaneous_complex
]

end SHIGURE.AxiomAudit.Part4MultiCubic

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4MultiCubic
