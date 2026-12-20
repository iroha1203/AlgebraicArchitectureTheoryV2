import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Cohomology
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Comparison
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Complex
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Conservation
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Defect
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Dimension
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Dual
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Equation
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Field
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Filtration
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Finite
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Frozen
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Group
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Image
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Order
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Subquotients
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Table
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Vertices

/-! # Kernel audit for the three subquotients of frozen corrections -/

namespace SHIGURE.AxiomAudit.Part6FrozenConservation

open Ariadne.Conservation

/-- Theorem 21.17. The three dimensions add up in the frozen space. -/
theorem check_layers {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (U G Z : Submodule k V) (h : G ≤ Z) :
    Module.finrank k (layer U G) + Module.finrank k (middle U G Z) +
      Module.finrank k (Ariadne.Conservation.last U Z) = Module.finrank k (V ⧸ U) :=
  filtration_dimension U G Z h

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Conservation.class_mem,
  SHIGURE.Ariadne.Conservation.classEquiv,
  SHIGURE.Ariadne.Conservation.classEquiv_apply,
  SHIGURE.Ariadne.Conservation.GroupMiddle,
  SHIGURE.Ariadne.Conservation.groupClass,
  SHIGURE.Ariadne.Conservation.groupClass_apply,
  SHIGURE.Ariadne.Conservation.FieldMiddle,
  SHIGURE.Ariadne.Conservation.fieldClass,
  SHIGURE.Ariadne.Conservation.fieldClass_apply,
  SHIGURE.Ariadne.Conservation.inverse_image,
  SHIGURE.Ariadne.Conservation.groupParameters,
  SHIGURE.Ariadne.Conservation.automorphism_zero,
  SHIGURE.Ariadne.Conservation.Parameters,
  SHIGURE.Ariadne.Conservation.fieldParameters,
  SHIGURE.Ariadne.Conservation.unchangedH0,
  SHIGURE.Ariadne.Conservation.unchangedH0_apply,
  SHIGURE.Ariadne.Conservation.unrestricted,
  SHIGURE.Ariadne.Conservation.unrestricted_eq,
  SHIGURE.Ariadne.Conservation.decisionCount,
  SHIGURE.Ariadne.Conservation.decision_rank,
  SHIGURE.Ariadne.Conservation.decision_count,
  SHIGURE.Ariadne.Conservation.conservation,
  SHIGURE.Ariadne.Conservation.permittedImage,
  SHIGURE.Ariadne.Conservation.residual,
  SHIGURE.Ariadne.Conservation.quotientTest,
  SHIGURE.Ariadne.Conservation.quotientTest_onto,
  SHIGURE.Ariadne.Conservation.quotientTest_zero,
  SHIGURE.Ariadne.Conservation.defect_onto,
  SHIGURE.Ariadne.Conservation.defect_zero,
  SHIGURE.Ariadne.Conservation.defectEquiv,
  SHIGURE.Ariadne.Conservation.defectEquiv_apply,
  SHIGURE.Ariadne.Conservation.filtration_dimension,
  SHIGURE.Ariadne.Conservation.quotient_dimension,
  SHIGURE.Ariadne.Conservation.sum,
  SHIGURE.Ariadne.Conservation.groupDual,
  SHIGURE.Ariadne.Conservation.groupDual_apply,
  SHIGURE.Ariadne.Conservation.fieldDual,
  SHIGURE.Ariadne.Conservation.fieldDual_apply,
  SHIGURE.Ariadne.Conservation.compareRanges,
  SHIGURE.Ariadne.Conservation.compareRanges_apply,
  SHIGURE.Ariadne.Conservation.equation,
  SHIGURE.Ariadne.Conservation.equation_rhs,
  SHIGURE.Ariadne.Conservation.equation_solvable_iff,
  SHIGURE.Ariadne.Conservation.equation_solvable_zero,
  SHIGURE.Ariadne.Conservation.direction_zero_iff,
  SHIGURE.Ariadne.Conservation.equation_direction,
  SHIGURE.Ariadne.Conservation.finite_classes,
  SHIGURE.Ariadne.Conservation.field_conservation,
  SHIGURE.Ariadne.Conservation.finite_coordinate,
  SHIGURE.Ariadne.Conservation.dimension,
  SHIGURE.Ariadne.Conservation.layer,
  SHIGURE.Ariadne.Conservation.mem_layer,
  SHIGURE.Ariadne.Conservation.filtration,
  SHIGURE.Ariadne.Conservation.firstInSecond,
  SHIGURE.Ariadne.Conservation.middle,
  SHIGURE.Ariadne.Conservation.last,
  SHIGURE.Ariadne.Conservation.toLayer,
  SHIGURE.Ariadne.Conservation.toLayer_val,
  SHIGURE.Ariadne.Conservation.toLayer_onto,
  SHIGURE.Ariadne.Conservation.toMiddle,
  SHIGURE.Ariadne.Conservation.toMiddle_onto,
  SHIGURE.Ariadne.Conservation.toMiddle_zero,
  SHIGURE.Ariadne.Conservation.toLast,
  SHIGURE.Ariadne.Conservation.toLast_onto,
  SHIGURE.Ariadne.Conservation.toLast_zero,
  SHIGURE.Ariadne.Conservation.Figures,
  SHIGURE.Ariadne.Conservation.orders,
  SHIGURE.Ariadne.Conservation.multiply,
  SHIGURE.Ariadne.Conservation.powers,
  SHIGURE.Ariadne.Conservation.dimension_of_order,
  SHIGURE.Ariadne.Conservation.dimensions,
  SHIGURE.Ariadne.Conservation.class_order,
  SHIGURE.Ariadne.Conservation.dimensions_of_orders,
  SHIGURE.Ariadne.Conservation.Frozen,
  SHIGURE.Ariadne.Conservation.Values,
  SHIGURE.Ariadne.Conservation.restrictFrozen,
  SHIGURE.Ariadne.Conservation.restrictFrozen_apply,
  SHIGURE.Ariadne.Conservation.restrictFrozen_onto,
  SHIGURE.Ariadne.Conservation.restrictFrozen_zero,
  SHIGURE.Ariadne.Conservation.frozenGroup,
  SHIGURE.Ariadne.Conservation.permission,
  SHIGURE.Ariadne.Conservation.restrictLinear,
  SHIGURE.Ariadne.Conservation.frozenField,
  SHIGURE.Ariadne.Conservation.frozenField_apply,
  SHIGURE.Ariadne.Conservation.smallerImage,
  SHIGURE.Ariadne.Conservation.mem_smallerImage,
  SHIGURE.Ariadne.Conservation.groupDefect,
  SHIGURE.Ariadne.Conservation.finite_H1,
  SHIGURE.Ariadne.Conservation.group_conservation,
  SHIGURE.Ariadne.Conservation.order,
  SHIGURE.Ariadne.Conservation.Obstruction,
  SHIGURE.Ariadne.Conservation.decision,
  SHIGURE.Ariadne.Conservation.decision_surjective,
  SHIGURE.Ariadne.Conservation.decision_range,
  SHIGURE.Ariadne.Conservation.permission_image,
  SHIGURE.Ariadne.Conservation.decision_zero_iff,
  SHIGURE.Ariadne.Conservation.decision_repair_iff,
  SHIGURE.Ariadne.Conservation.decision_zero,
  SHIGURE.Ariadne.Conservation.filtration_order,
  SHIGURE.Ariadne.Conservation.quotient_order,
  SHIGURE.Ariadne.Conservation.product,
  SHIGURE.Ariadne.Conservation.compare,
  SHIGURE.Ariadne.Conservation.compare_apply,
  SHIGURE.Ariadne.Conservation.layerEquiv,
  SHIGURE.Ariadne.Conservation.layerEquiv_apply,
  SHIGURE.Ariadne.Conservation.killedCycles,
  SHIGURE.Ariadne.Conservation.mem_killedCycles,
  SHIGURE.Ariadne.Conservation.cycleEquiv,
  SHIGURE.Ariadne.Conservation.cycleEquiv_apply,
  SHIGURE.Ariadne.Conservation.four,
  SHIGURE.Ariadne.Conservation.from_components,
  SHIGURE.Ariadne.Conservation.four_classes,
  SHIGURE.Ariadne.Conservation.singleton_quotient,
  SHIGURE.Ariadne.Conservation.fixed_row,
  SHIGURE.Ariadne.Conservation.no_faces_row,
  SHIGURE.Ariadne.Conservation.four_dimensions,
  SHIGURE.Ariadne.Conservation.parameterMap,
  SHIGURE.Ariadne.Conservation.parameterMap_val,
  SHIGURE.Ariadne.Conservation.parameterMap_onto,
  SHIGURE.Ariadne.Conservation.parameterMap_zero,
  SHIGURE.Ariadne.Conservation.parameterEquiv,
  SHIGURE.Ariadne.Conservation.parameterEquiv_apply
]

end SHIGURE.AxiomAudit.Part6FrozenConservation

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part6FrozenConservation
