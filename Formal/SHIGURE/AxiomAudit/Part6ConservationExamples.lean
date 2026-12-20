import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Coordinates
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Edges
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Examples
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Four
import Formal.SHIGURE.Part6.RepairObservation.Conservation.FourClasses
import Formal.SHIGURE.Part6.RepairObservation.Conservation.FourCochains
import Formal.SHIGURE.Part6.RepairObservation.Conservation.FourDecision
import Formal.SHIGURE.Part6.RepairObservation.Conservation.FourInput
import Formal.SHIGURE.Part6.RepairObservation.Conservation.FourOrders
import Formal.SHIGURE.Part6.RepairObservation.Conservation.FourTest
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Generators
import Formal.SHIGURE.Part6.RepairObservation.Conservation.PathLabels
import Formal.SHIGURE.Part6.RepairObservation.Conservation.PathOrders
import Formal.SHIGURE.Part6.RepairObservation.Conservation.ShearFixed
import Formal.SHIGURE.Part6.RepairObservation.Conservation.ShearOrders

/-! # Kernel audit for conservation on the three finite networks -/

namespace SHIGURE.AxiomAudit.Part6ConservationExamples

open Ariadne.Network
open scoped SHIGURE.Ariadne.AffineTower

/-- Example 21.18. One free linear query suffices and is necessary in empty scope. -/
theorem check_reflection (x y : F) :
    Ariadne.Conservation.decisionCount design ∅ F
      (Ariadne.AffineTower.scalar (ops true x y) (ops true x y)) = 1 :=
  Ariadne.Conservation.Four.empty_cost x y

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Conservation.coordinate,
  SHIGURE.Ariadne.Conservation.coordinate_cover,
  SHIGURE.Ariadne.Conservation.coordinate_count,
  SHIGURE.Ariadne.Conservation.Four.coordinate_optimum,
  SHIGURE.Ariadne.Conservation.Four.difference_suffices,
  SHIGURE.Ariadne.Conservation.Four.prices,
  SHIGURE.Ariadne.Conservation.two_frozen,
  SHIGURE.Ariadne.Conservation.one_frozen,
  SHIGURE.Ariadne.Conservation.none_frozen,
  SHIGURE.Ariadne.Conservation.finite_edges,
  SHIGURE.Ariadne.Conservation.affine_values,
  SHIGURE.Ariadne.Conservation.four_values,
  SHIGURE.Ariadne.Conservation.row,
  SHIGURE.Ariadne.Conservation.withCount,
  SHIGURE.Ariadne.Conservation.row_eq,
  SHIGURE.Ariadne.Conservation.rows,
  SHIGURE.Ariadne.Conservation.Four.cost_table,
  SHIGURE.Ariadne.Conservation.Four.empty_cost,
  SHIGURE.Ariadne.Conservation.Path.cost_table,
  SHIGURE.Ariadne.Conservation.Shear.cost_table,
  SHIGURE.Ariadne.Conservation.Four.fixed_vertex,
  SHIGURE.Ariadne.Conservation.Four.class_injective,
  SHIGURE.Ariadne.Conservation.Four.cycleRead,
  SHIGURE.Ariadne.Conservation.Four.cycleRead_bijective,
  SHIGURE.Ariadne.Conservation.Four.class_card,
  SHIGURE.Ariadne.Conservation.Four.Cochains,
  SHIGURE.Ariadne.Conservation.Four.labels,
  SHIGURE.Ariadne.Conservation.Four.read,
  SHIGURE.Ariadne.Conservation.Four.restore,
  SHIGURE.Ariadne.Conservation.Four.support,
  SHIGURE.Ariadne.Conservation.Four.read_injective,
  SHIGURE.Ariadne.Conservation.Four.read_lift,
  SHIGURE.Ariadne.Conservation.Four.full,
  SHIGURE.Ariadne.Conservation.Four.full_apply,
  SHIGURE.Ariadne.Conservation.Four.repair_iff,
  SHIGURE.Ariadne.Conservation.Four.empty_test,
  SHIGURE.Ariadne.Conservation.Four.difference_test,
  SHIGURE.Ariadne.Conservation.Four.diagonal_test,
  SHIGURE.Ariadne.Conservation.Four.actual_test,
  SHIGURE.Ariadne.Conservation.Four.Input,
  SHIGURE.Ariadne.Conservation.Four.realize_pair,
  SHIGURE.Ariadne.Conservation.Four.full_image,
  SHIGURE.Ariadne.Conservation.Four.inputs,
  SHIGURE.Ariadne.Conservation.Four.inputs_apply,
  SHIGURE.Ariadne.Conservation.Four.actual,
  SHIGURE.Ariadne.Conservation.Four.inputs_actual,
  SHIGURE.Ariadne.Conservation.Four.classes,
  SHIGURE.Ariadne.Conservation.Four.order_table,
  SHIGURE.Ariadne.Conservation.Four.dimension_table,
  SHIGURE.Ariadne.Conservation.Four.full_dimension,
  SHIGURE.Ariadne.Conservation.Four.full_classes,
  SHIGURE.Ariadne.Conservation.Four.pair,
  SHIGURE.Ariadne.Conservation.Four.Faces,
  SHIGURE.Ariadne.Conservation.Four.faceMap,
  SHIGURE.Ariadne.Conservation.Four.faceMap_injective,
  SHIGURE.Ariadne.Conservation.Four.matrix,
  SHIGURE.Ariadne.Conservation.Four.differential,
  SHIGURE.Ariadne.Conservation.Four.closed_iff,
  SHIGURE.Ariadne.Conservation.Four.pass_zero_iff,
  SHIGURE.Ariadne.Conservation.fixed_orders,
  SHIGURE.Ariadne.Conservation.no_faces_orders,
  SHIGURE.Ariadne.Conservation.Path.pair,
  SHIGURE.Ariadne.Conservation.Path.all_edges,
  SHIGURE.Ariadne.Conservation.Path.edgeChart,
  SHIGURE.Ariadne.Conservation.Path.atMiddle,
  SHIGURE.Ariadne.Conservation.Path.vertices,
  SHIGURE.Ariadne.Conservation.Path.vertexChart,
  SHIGURE.Ariadne.Conservation.Path.differential,
  SHIGURE.Ariadne.Conservation.Path.no_faces,
  SHIGURE.Ariadne.Conservation.Path.classes,
  SHIGURE.Ariadne.Conservation.Path.order_table,
  SHIGURE.Ariadne.Conservation.Path.dimension_table,
  SHIGURE.Ariadne.Conservation.Path.full_classes,
  SHIGURE.Ariadne.Conservation.Shear.all_vertices,
  SHIGURE.Ariadne.Conservation.Shear.vertexChart,
  SHIGURE.Ariadne.Conservation.Shear.vertex_dimension,
  SHIGURE.Ariadne.Conservation.Shear.reference,
  SHIGURE.Ariadne.Conservation.Shear.additive,
  SHIGURE.Ariadne.Conservation.Shear.fullFixed,
  SHIGURE.Ariadne.Conservation.Shear.fixed,
  SHIGURE.Ariadne.Conservation.Shear.fixed_apply,
  SHIGURE.Ariadne.Conservation.Shear.fixed_dimension,
  SHIGURE.Ariadne.Conservation.Shear.classes,
  SHIGURE.Ariadne.Conservation.Shear.order_table,
  SHIGURE.Ariadne.Conservation.Shear.dimension_table,
  SHIGURE.Ariadne.Conservation.Shear.full_classes
]

end SHIGURE.AxiomAudit.Part6ConservationExamples

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part6ConservationExamples
