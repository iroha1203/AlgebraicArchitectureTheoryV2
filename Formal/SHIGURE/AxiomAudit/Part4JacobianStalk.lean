import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.JacobianStalkAxes
import Formal.SHIGURE.Part4.DeformationsObstructions.JacobianStalkCriterion
import Formal.SHIGURE.Part4.DeformationsObstructions.JacobianStalkDimension
import Formal.SHIGURE.Part4.DeformationsObstructions.JacobianStalkHypersurface
import Formal.SHIGURE.Part4.DeformationsObstructions.JacobianStalkJet
import Formal.SHIGURE.Part4.DeformationsObstructions.JacobianStalkLinear
import Formal.SHIGURE.Part4.DeformationsObstructions.JacobianStalkLocalization
import Formal.SHIGURE.Part4.DeformationsObstructions.JacobianStalkMap
import Formal.SHIGURE.Part4.DeformationsObstructions.JacobianStalkPowers
import Formal.SHIGURE.Part4.DeformationsObstructions.JacobianStalkRelations
import Formal.SHIGURE.Part4.DeformationsObstructions.JacobianStalkResidual
import Formal.SHIGURE.Part4.DeformationsObstructions.JacobianStalkSurjection

/-! # Kernel audit for the Jacobian criterion and equation comparison of Theorem 12.4 -/

namespace SHIGURE.AxiomAudit.Part4JacobianStalk

/-- The Theorem 12.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.FirstOrder.Axes.rank_one,
  SHIGURE.FirstOrder.Axes.rank_zero,
  SHIGURE.FirstOrder.Axes.criterion,
  SHIGURE.FirstOrder.Axes.contrast,
  SHIGURE.FirstOrder.Chart,
  SHIGURE.FirstOrder.chart_nontrivial,
  SHIGURE.FirstOrder.smooth_iff,
  SHIGURE.FirstOrder.cotangent_dimension,
  SHIGURE.FirstOrder.singleton_regular,
  SHIGURE.FirstOrder.singleton_ideal,
  SHIGURE.FirstOrder.hypersurface_dimension,
  SHIGURE.FirstOrder.hypersurface_smooth,
  SHIGURE.FirstOrder.Powers.polynomial_X,
  SHIGURE.FirstOrder.Powers.jetEquiv,
  SHIGURE.FirstOrder.Powers.jetEquiv_X,
  SHIGURE.FirstOrder.Powers.jetEquiv_origin,
  SHIGURE.FirstOrder.linearPart,
  SHIGURE.FirstOrder.linearPart_mem,
  SHIGURE.FirstOrder.linearPart_single,
  SHIGURE.FirstOrder.row_linearPart,
  SHIGURE.FirstOrder.centered_mem,
  SHIGURE.FirstOrder.remainder_mem,
  SHIGURE.FirstOrder.point_prime_quotient,
  SHIGURE.FirstOrder.denominators,
  SHIGURE.FirstOrder.chart_localization,
  SHIGURE.FirstOrder.chartEquiv,
  SHIGURE.FirstOrder.smooth_at_iff,
  SHIGURE.FirstOrder.Ambient,
  SHIGURE.FirstOrder.map_point,
  SHIGURE.FirstOrder.toFiber,
  SHIGURE.FirstOrder.ker_toFiber,
  SHIGURE.FirstOrder.Powers.law,
  SHIGURE.FirstOrder.Powers.equations,
  SHIGURE.FirstOrder.Powers.at_origin,
  SHIGURE.FirstOrder.Powers.rank_zero,
  SHIGURE.FirstOrder.Powers.tangent_dimension,
  SHIGURE.FirstOrder.Powers.local_dimension,
  SHIGURE.FirstOrder.Powers.singular,
  SHIGURE.FirstOrder.Powers.square_and_cube,
  SHIGURE.FirstOrder.square_le_rowIdeal,
  SHIGURE.FirstOrder.linearPart_mem_sup,
  SHIGURE.FirstOrder.linearPart_local_iff,
  SHIGURE.FirstOrder.equationValues,
  SHIGURE.FirstOrder.equationValues_injective,
  SHIGURE.FirstOrder.equationEquiv,
  SHIGURE.FirstOrder.equationEquiv_dual,
  SHIGURE.FirstOrder.EquationObstruction,
  SHIGURE.FirstOrder.equationComparison,
  SHIGURE.FirstOrder.equationComparison_obstruction,
  SHIGURE.FirstOrder.changeEquations,
  SHIGURE.FirstOrder.toExtOne_changeEquations,
  SHIGURE.FirstOrder.equationEquiv_residual,
  SHIGURE.FirstOrder.equationComparison_specifiedExt,
  SHIGURE.FirstOrder.changeEquations_residual,
  SHIGURE.FirstOrder.clear_denominator,
  SHIGURE.FirstOrder.linear_representative,
  SHIGURE.FirstOrder.surjective_toFiber
]

end SHIGURE.AxiomAudit.Part4JacobianStalk

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4JacobianStalk
