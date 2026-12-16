import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.FirstOrderAxes
import Formal.SHIGURE.Part4.DeformationsObstructions.FirstOrderEquations
import Formal.SHIGURE.Part4.DeformationsObstructions.FirstOrderFiber
import Formal.SHIGURE.Part4.DeformationsObstructions.FirstOrderLocal
import Formal.SHIGURE.Part4.DeformationsObstructions.FirstOrderRealization
import Formal.SHIGURE.Part4.DeformationsObstructions.FirstOrderRedundant
import Formal.SHIGURE.Part4.DeformationsObstructions.FirstOrderRow
import Formal.SHIGURE.Part4.DeformationsObstructions.FirstOrderScale
import Formal.SHIGURE.Part4.DeformationsObstructions.FirstOrderSemantic
import Formal.SHIGURE.Part4.DeformationsObstructions.FirstOrderTaylor

/-! # Kernel audit for the first-order correspondence of Theorem 12.4 -/

namespace SHIGURE.AxiomAudit.Part4FirstOrder

/-- The Theorem 12.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.FirstOrder.Axes.law,
  SHIGURE.FirstOrder.Axes.equations,
  SHIGURE.FirstOrder.Axes.on_axis,
  SHIGURE.FirstOrder.Axes.jacobian_row,
  SHIGURE.FirstOrder.Axes.direction,
  SHIGURE.FirstOrder.Axes.vertical,
  SHIGURE.FirstOrder.Axes.deformations,
  SHIGURE.FirstOrder.annihilator,
  SHIGURE.FirstOrder.jet_kernel,
  SHIGURE.FirstOrder.equation_zero,
  SHIGURE.FirstOrder.direction_iff,
  SHIGURE.FirstOrder.point,
  SHIGURE.FirstOrder.Deformations,
  SHIGURE.FirstOrder.Directions,
  SHIGURE.FirstOrder.realize,
  SHIGURE.FirstOrder.realize_X,
  SHIGURE.FirstOrder.coordinates,
  SHIGURE.FirstOrder.tangent,
  SHIGURE.FirstOrder.rowIdeal,
  SHIGURE.FirstOrder.rowIdeal_cancel,
  SHIGURE.FirstOrder.localIdeal,
  SHIGURE.FirstOrder.local_le,
  SHIGURE.FirstOrder.rows,
  SHIGURE.FirstOrder.span_le,
  SHIGURE.FirstOrder.rows_le,
  SHIGURE.FirstOrder.rows_eq,
  SHIGURE.FirstOrder.marked,
  SHIGURE.FirstOrder.marked_coordinate,
  SHIGURE.FirstOrder.marked_smul,
  SHIGURE.FirstOrder.row_sum_mul,
  SHIGURE.FirstOrder.rows_redundant,
  SHIGURE.FirstOrder.mem_directions_iff,
  SHIGURE.FirstOrder.rank_add_finrank_directions,
  SHIGURE.FirstOrder.directions_eq,
  SHIGURE.FirstOrder.rank_eq,
  SHIGURE.FirstOrder.row,
  SHIGURE.FirstOrder.jacobian,
  SHIGURE.FirstOrder.jacobian_apply,
  SHIGURE.FirstOrder.row_C,
  SHIGURE.FirstOrder.row_X,
  SHIGURE.FirstOrder.row_add,
  SHIGURE.FirstOrder.row_mul,
  SHIGURE.FirstOrder.row_multiple,
  SHIGURE.FirstOrder.scale,
  SHIGURE.FirstOrder.scale_jet,
  SHIGURE.FirstOrder.scale_exhaustive,
  SHIGURE.FirstOrder.realize_smul,
  SHIGURE.FirstOrder.semantic_smul,
  SHIGURE.FirstOrder.semantic,
  SHIGURE.FirstOrder.semantic_coordinate,
  SHIGURE.FirstOrder.jet,
  SHIGURE.FirstOrder.constant,
  SHIGURE.FirstOrder.jet_injective,
  SHIGURE.FirstOrder.exists_jet,
  SHIGURE.FirstOrder.jet_zero,
  SHIGURE.FirstOrder.jet_mul,
  SHIGURE.FirstOrder.taylor
]

end SHIGURE.AxiomAudit.Part4FirstOrder

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4FirstOrder
